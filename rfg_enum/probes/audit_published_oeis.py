"""Read-only, live comparison of assigned catalogue entries with OEIS.

This optional audit needs Internet access. It does not submit OEIS edits and
does not recompute expensive sequence terms.
"""

from __future__ import annotations

import json
from urllib.request import Request, urlopen

from rfg_enum.core import OEIS_PROPOSALS, _oeis_cached_families, _proposal_refs


def _get_text(url: str) -> str:
  request = Request(url, headers={
    "User-Agent": "Mozilla/5.0 (compatible; dyngraph-oeis-audit/1.0; research)",
  })
  with urlopen(request, timeout=25) as response:
    return response.read().decode("utf-8-sig")


def _published_record(oeis_id: str) -> dict:
  query = "https://oeis.org/search?q=id%3A" + oeis_id + "&fmt=json"
  records = json.loads(_get_text(query))
  if len(records) != 1 or records[0]["number"] != int(oeis_id[1:]):
    raise ValueError("unexpected OEIS search result for " + oeis_id)
  return records[0]


def _published_bfile(oeis_id: str) -> list[tuple[int, int]]:
  url = "https://oeis.org/" + oeis_id + "/b" + oeis_id[1:] + ".txt"
  return [tuple(map(int, line.split())) for line in _get_text(url).splitlines()
          if line.strip() and not line.startswith("#")]


def main() -> int:
  catalogue = _oeis_cached_families()
  checked = failures = 0
  for p in OEIS_PROPOSALS:
    aid = p.get("oeis_id")
    if not aid or p.get("oeis_status") != "approved":
      continue
    checked += 1
    key = p["key"]
    try:
      public = _published_record(aid)
      bfile = _published_bfile(aid)
      stored = catalogue[key]
      terms = [int(value) for value in stored["terms"]]
      public_terms = [int(value) for value in public["data"].split(",")]
      offset = int(str(public["offset"]).split(",", 1)[0])
      expected_offset = p.get("oeis_published_offset", p["offset"])
      if expected_offset != p["offset"]:
        print("KNOWN_OFFSET_CONFLICT", aid, key,
              "published=%d local=%d" % (expected_offset, p["offset"]))
      refs, links = _proposal_refs(p)
      checks = {
        "DATA": len(public_terms) <= len(terms)
                and terms[:len(public_terms)] == public_terms,
        "b-file": len(bfile) <= len(terms)
                  and all((n, value) == (offset + i, terms[i])
                          for i, (n, value) in enumerate(bfile)),
        "OFFSET": offset == expected_offset,
        "NAME": p["name"] == public["name"],
        "COMMENT": p["comments"] == public.get("comment", []),
        "FORMULA": p["formula"] == public.get("formula", []),
        "PROGRAM": p.get("prog", []) == public.get("program", []),
        "XREF": p["xrefs"] == "\n".join(public.get("xref", [])),
        "REFERENCE": refs == public.get("reference", []),
        "LINK": links == public.get("link", []),
      }
      bad = [field for field, matches in checks.items() if not matches]
      if bad:
        failures += 1
        print("DIFF", aid, key, ", ".join(bad))
      else:
        print("MATCH", aid, key)
    except Exception as exc:
      failures += 1
      print("ERROR", aid, key, type(exc).__name__, str(exc))
  print("SUMMARY assigned=%d failures=%d" % (checked, failures))
  return 1 if failures else 0


if __name__ == "__main__":
  raise SystemExit(main())
