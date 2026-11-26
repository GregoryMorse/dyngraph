n=2: 16 labeled digraphs (all on fixed V, incl. multi-source and the empty graph), 46 replays oracle-checked per-op, 0 failures
PASS I4: counts vs types                    -> rejected: I4: loopcounts inconsistent with looptypes
PASS I4: records on non-IRREDUCIBLE header  -> rejected: I4: entries on non-IRREDUCIBLE header
PASS I4: IRREDUCIBLE without records        -> rejected: I4: IRREDUCIBLE without entries
PASS I3: empty entry dict retained          -> rejected: I3: empty entry dict retained
PASS I3: empty entry pred set retained      -> rejected: I3: empty entry pred set retained
PASS I3b: entry not a descendant            -> rejected: I3b: entry node not a descendant of header
PASS I3: internal entry predecessor         -> rejected: I3: internal entry pred
PASS I2a: header not an ancestor            -> rejected: I4: body node under non-loop header
PASS I1: header reassigned (oracle catch)   -> oracle comparison diverges
PASS I3 exactness: dropped record pred (oracle catch) -> oracle comparison diverges
negative checks: all corruptions detected
