#!/bin/bash
set -euo pipefail

proof_root=$PWD
result_dir=$1
mode=${2:-proof}
t0=$(date +%s)
log_timing() { echo "[timing] $1 ($(( $(date +%s) - t0 ))s elapsed)"; }

export ELAN_HOME=/opt/unsorry/elan
toolchain=$(cat lean/lean-toolchain)

ensure_swap() {
  # Loading the compiled proof alongside the pinned Mathlib environment can exceed
  # a standard private-repository runner's RAM. Keep the runner process outside
  # the verifier's memory budget and use the ephemeral disk for the overflow.
  swap_mib=$(awk '/^SwapTotal:/{print int($2/1024)}' /proc/meminfo)
  if (( swap_mib < 12288 )); then
    swap_disk() { df -m --output=avail,target / /mnt | tail -n +2 | sort -nr | head -1; }
    read -r available mountpoint < <(swap_disk)
    if (( available - 2048 < 12288 - swap_mib )) && [[ "${RUNNER_ENVIRONMENT:-}" == github-hosted ]]; then
      # Free space quickly on the disposable GitHub-hosted VM only when needed.
      sudo rm -rf -- /usr/share/dotnet /opt/ghc /usr/local/.ghcup /usr/share/swift
      read -r available mountpoint < <(swap_disk)
    fi
    extra=$((available - 2048))
    (( extra <= 12288 - swap_mib )) || extra=$((12288 - swap_mib))
    if (( extra > 0 )); then
      swapfile="${mountpoint%/}/unsorry-verifier.swap"
      sudo install -m 0600 /dev/null "$swapfile"
      sudo fallocate -l "${extra}M" "$swapfile"
      sudo mkswap -q "$swapfile"
      sudo swapon "$swapfile"
    fi
  fi
}

# Prepare swap in the background while Lean toolchain/prebuild checks run.
swap_pid=""
if [[ "$mode" != prebuild ]]; then
  ensure_swap &
  swap_pid=$!
fi

cached_prebuild=false
if [[ ! -x "$ELAN_HOME/bin/elan" ]] || ! "$ELAN_HOME/bin/elan" which lake >/dev/null 2>&1; then
  .github/scripts/install-elan.sh v4.4.0 \
    0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2 "$ELAN_HOME" "$toolchain"
  log_timing "elan installed"
else
  log_timing "elan restored from cache"
fi

cd lean
PNP_TC_BIN=$(dirname "$("$ELAN_HOME/bin/elan" which lake)")
export PNP_TC_BIN
export PATH="$PNP_TC_BIN:$PATH" LAKE_ARTIFACT_CACHE=false
if [[ "$mode" != prebuild && -x ".lake/build/bin/checklemma" && -f ".lake/build/lib/lean/Problems/Defs.olean" && -d ".lake/packages/mathlib/.lake/build" ]]; then
  cached_prebuild=true
  log_timing "trusted prebuild restored from cache"
else
  if [[ ! -d ".lake/packages/mathlib/.lake/build" ]]; then
    lake exe cache get
    log_timing "mathlib cache fetched"
  else
    log_timing "mathlib cache restored"
  fi
  lake build checklemma +Mathlib +Problems.Defs
  log_timing "trusted prebuild ready"
fi
cd "$proof_root"

if [[ "$mode" == prebuild ]]; then
  chmod -R a+rX,go-w "$proof_root/lean/.lake" "$ELAN_HOME"
  log_timing "prebuild permissions baked"
  exit 0
fi

problem_id=$(node -p 'require(process.argv[1]).problem_id' "$result_dir/result.json")
if [[ -n "$swap_pid" ]]; then
  wait "$swap_pid"
  log_timing "swap ready"
fi
mem_kib=$(awk '/^MemTotal:/{print $2}' /proc/meminfo)
memory_limit="$((mem_kib - 1572864))K"
echo "verifier memory limit: $memory_limit; $(free -m | tail -1)"
id -u outsider >/dev/null 2>&1 || sudo useradd --system --create-home --shell /usr/sbin/nologin outsider
if [[ "$cached_prebuild" == true ]]; then
  chmod a+rX,go-w "$proof_root" "$proof_root/lean" "$proof_root/lean/.lake" "$ELAN_HOME"
  chmod -R a+rX,go-w "$proof_root/tools" "$proof_root/.github" "$proof_root/lean/Problems" \
    "$proof_root/lean/CheckLemma.lean" "$proof_root/lean/Problems.lean" \
    "$proof_root/lean/lakefile.toml" "$proof_root/lean/lean-toolchain" "$proof_root/lean/lake-manifest.json"
else
  chmod -R a+rX,go-w "$proof_root" "$ELAN_HOME"
fi
log_timing "permissions hardened"
lib="$proof_root/lean/.lake/build/lib/lean/Problems/Outside/P$problem_id"
ir="$proof_root/lean/.lake/build/ir/Problems/Outside/P$problem_id"
mkdir -p "$lib" "$ir"
sudo chown outsider:outsider "$lib" "$ir"
export PNP_RW_DIRS="$lib:$ir"
export PNP_STATEMENT_DIR="$result_dir"
export PNP_GITCONFIG="$result_dir/gitconfig"
printf '[safe]\n\tdirectory = %s\n' "$(git rev-parse --show-toplevel)" > "$PNP_GITCONFIG"
# Lake checks the revisions of the runner-owned dependency clones as outsider.
# Only these prebuilt, read-only checkouts belong to the trusted environment.
for checkout in "$proof_root"/lean/.lake/packages/*; do
  if [[ -d "$checkout/.git" ]]; then
    git config --file "$PNP_GITCONFIG" --add safe.directory "$checkout"
  fi
done
chmod 644 "$PNP_GITCONFIG"

# The namespace inherits device nodes, whose modes also control writes.
sudo find /dev -xdev \( -type c -o -type b \) -perm -0002 \
  ! -regex '/dev/\(null\|zero\|full\|random\|urandom\|tty\|ptmx\)' -exec chmod 0600 {} +
export PEQUALNP_REAL_LAKE="$proof_root/.github/scripts/lake-locked.sh"
"$PEQUALNP_REAL_LAKE" probe
if [[ "$mode" == statement ]]; then
  cd lean
  code=0
  "$PEQUALNP_REAL_LAKE" env "$proof_root/lean/.lake/build/bin/checklemma" statement "$result_dir/statement.txt" > "$result_dir/checker.log" 2>&1 || code=$?
  node "$proof_root/.github/scripts/report-proof.mjs" "$result_dir/result.json" "$code" "$result_dir/checker.log"
  exit
fi
install -m 0644 "$result_dir/proof.lean" "lean/Problems/Outside/P$problem_id/Proof.lean"

# Keep proof build output out of the GitHub workflow-command stream.
code=0
sudo systemd-run --quiet --scope --property="MemoryMax=$memory_limit" \
  sudo -u "$USER" -- env HOME="$HOME" PATH="$PATH" ELAN_HOME="$ELAN_HOME" \
    PNP_TC_BIN="$PNP_TC_BIN" PNP_GITCONFIG="$PNP_GITCONFIG" PNP_RW_DIRS="$PNP_RW_DIRS" \
    PNP_STATEMENT_DIR="$PNP_STATEMENT_DIR" PEQUALNP_REAL_LAKE="$PEQUALNP_REAL_LAKE" \
    node tools/verify.mjs "$problem_id" > "$result_dir/checker.log" 2>&1 || code=$?
node .github/scripts/report-proof.mjs "$result_dir/result.json" "$code"
