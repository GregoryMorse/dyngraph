"""Disabled legacy entry point: local checkpoint retrieval is manual only."""


def main():
    raise SystemExit(
        "Automatic checkpoint retrieval is disabled by the user. "
        "Run bounded pull.py or sync.py only on an explicit retrieval request."
    )


if __name__ == "__main__":
    main()
