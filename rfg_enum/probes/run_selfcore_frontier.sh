#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/../.."

orders=("$@")
if (( ${#orders[@]} == 0 )); then
    orders=(10 11 12)
fi

for n in "${orders[@]}"; do
    /usr/bin/time -v python3 -u -B rfg_enum/probes/selfcore_frontier.py \
        --n "$n" > "selfcore_n${n}.log" 2>&1
done
