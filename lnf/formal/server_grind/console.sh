#!/usr/bin/env bash
# A CLI exit returns to a recovery shell in this same pane.
set -u
lnf_job=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)
cd -- "$lnf_job/repo" || exit 1
export LNF_RECOVERY_SHELL=1
export PATH="/home/morse/.local/bin:$PATH"
tmux set-window-option -t "${TMUX_PANE}" remain-on-exit on
lnf_state=$(systemctl --user is-active lnf-grind-20261006.scope 2>/dev/null || true)
case "$lnf_state" in
  active|activating|deactivating)
    printf '\nThe LNF scope is already running. Use lnf status to inspect it.\n'
    ;;
  *)
    systemctl --user reset-failed lnf-grind-20261006.scope >/dev/null 2>&1 || true
    systemd-run --user --scope --unit=lnf-grind-20261006 \
      -p MemoryMax=7500000000 -p MemorySwapMax=0 -p TasksMax=64 \
      /usr/bin/python3 "$lnf_job/control/launcher.py" --job "$lnf_job"
    lnf_exit=$?
    printf '\nCodex exited (status %s). Your LNF files and session are saved.\n' "$lnf_exit"
    ;;
esac
printf 'Recovery shell: lnf = reopen; lnf update = bounded CLI update.\n'
printf 'To detach: Ctrl+B, release, then d.\n\n'
exec /bin/bash -l
