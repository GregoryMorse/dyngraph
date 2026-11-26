# Remaining interface to the collision expectation

The registered bank and migration observations compare `Site.kind` and `Site.key`.
Their `Event.work` fields are actual, hash-dependent call charges. Neither
equality of selected keys nor the constant bound on event count makes those
charges constant or establishes an expectation.

The next controller composition must derive the following from actual execution:

1. Which bank and hash epoch each event queries, including its capacity, lane,
   and request/creation position. Epoch identity must be comparable across runs
   without equating their hash functions.
2. The live candidate keys for each traversal. An unlink after the first unlink
   in compacting erase uses the intermediate hole state; its shape and candidate
   set must be derived, or bounded by a proved seed-independent superset. Merely
   reusing the final map is insufficient.
3. The selected key and the candidate keys are independent of the seed being
   averaged, under the chosen fixed input/update model. Matching supplied
   request metadata remains a hypothesis of the dictionary histories until
   the graph-generated request stream is instantiated.
4. The measured call charge is bounded by a constant plus a collision sum on
   that bank/epoch's actual key and candidates. Existing query/put and
   one-/two-unlink work theorems provide local bounds, but do not by themselves
   discharge the composed candidate-set or probability obligations.
5. A concrete hash distribution satisfies the collision bound in the stated
   representation and computation model. The full sum then needs its own
   expectation theorem and a link to the manuscript's update parameters.

The current work bounds charge existing word calls and fixed control/load work.
They do not lower arbitrary Lean hash functions to constant-word computations,
or prove allocation, simultaneous physical peak space, or Python refinement.
These obligations remain in the full paper goal and may not be supplied as
assumed properties of already-valid output traces.
