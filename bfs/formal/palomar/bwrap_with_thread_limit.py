#!/usr/bin/python3
"""Serialize Lean 4.35.0-rc3 Comparator sandbox builds under the 8 GB cap."""

import os
import sys


def main():
    arguments = sys.argv[1:]
    try:
        command_start = arguments.index("--")
    except ValueError:
        raise SystemExit("Expected Comparator's bubblewrap command separator") from None

    options = arguments[:command_start]
    if options.count("--clearenv") != 1:
        raise SystemExit("Expected Comparator's sandbox to clear the child environment")

    executable = "/usr/bin/bwrap"
    os.execv(executable, [
        executable, *options, "--setenv", "LEAN_NUM_THREADS", "1",
        *arguments[command_start:],
    ])


if __name__ == "__main__":
    main()
