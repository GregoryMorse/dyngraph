#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."

moment_pid="${1:?usage: run_serial_frontiers.sh MOMENT_PID}"
limit_kib="${2:-118000000}"
while kill -0 "$moment_pid" 2>/dev/null; do
    rss_kib="$(awk '/^VmRSS:/ {print $2}' "/proc/$moment_pid/status" 2>/dev/null || echo 0)"
    if (( rss_kib > limit_kib )); then
        printf 'R3_RSS_GUARD pid=%s rss_kib=%s limit_kib=%s\n' \
            "$moment_pid" "$rss_kib" "$limit_kib"
        kill "$moment_pid"
        while kill -0 "$moment_pid" 2>/dev/null; do sleep 1; done
        break
    fi
    sleep 30
done

/usr/bin/time -v python3 -u -B rfg_enum/probes/selfcore_frontier.py \
    --n 15 > selfcore_n15.log 2>&1

rfg_enum/probes/run_vhd11_remaining.sh 4 5 6
