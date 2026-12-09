# Independent review of the cap-audit enumeration optimization

## Disposition

**The exact optimized source is accepted for a fresh strict audit retry.**
Its declaration domain and every existing acceptance check are preserved.
This is a bounded source-equivalence verdict, not acceptance of an executed
audit or of the complete contribution. The earlier timed-out attempt supplies
no successful audit result.

Reviewed file: `JainFirst/Pairwise/NativeContinuationEndpointActualAudit.lean`.

* Baseline publication: `de49ce83b8e98885d71a6f970c374d999309bbf1`.
* Baseline file SHA256:
  `55ced76be261c449967b6ab6ce9321f561fa8c708817ca63a48d14f04ed940b6`.
* Accepted optimized file SHA256:
  `f0834bd4047a68b2913e2ae216d66db881621bd4ad988c03a7da0f13c98df87c`.

The earlier proposed `7aab66...` version is superseded by this reviewed hash.
The final change puts the progress messages under the distinct
`ENDPOINT_CAPS_AUDIT_PROGRESS` prefix.

## Exact source comparison

I independently read the published baseline through Git and the current
working file, verified the final SHA256, and compared the whole texts.
Removing exactly the four added `IO.eprintln` progress statements and
substituting the old enumeration block for the new block reproduces the
baseline **byte for byte**. Thus every owner/public-head inventory, guard,
recursive-axiom check, emitted proof-evidence row, and final summary outside
that enumeration block is unchanged.

All **11 implementation source files** also match their bytes in publication
`de49ce83...` exactly. Their individual SHA256 values and the comparison
result are retained in `audit-enumeration-equivalence.json`.

## Equality of the enumerated domain

For each fixed owner `o` from the unchanged owners array, the old code scanned
`fullEnv.constants` and retained precisely the names whose actual originating
module, obtained through `fullEnv.getModuleIdxFor?` and
`fullEnv.header.moduleNames`, equals `o`.

The new code scans the **same `fullEnv.constants`** once. It retains
`(actualOwner, name)` exactly when `actualOwner` belongs to the owners array.
For each owner `o`, it then selects the pairs with first component `o` and
projects their names. Since `o` already belongs to that array, the resulting
name membership condition is exactly the old condition. No visibility,
private-name, declaration-kind, required-head, or axiom filter is added.

Both paths exclude a name precisely when its actual module index is absent
or its actual owner is outside the chosen origin. Both finish each owner’s
name array with the same `qsort Name.quickLt`. The preexisting duplicate-owner
and duplicate-declaration checks remain unchanged. The optimization therefore
preserves each owner’s complete name inventory and its canonical order.

## Preserved checks

The unchanged code still:

* obtains `fullEnv` with exporting disabled and `publicEnv` with exporting
  enabled, and requires every owner to be present as both a direct public
  import and a direct import-all;
* rejects duplicate/unknown owners and duplicate/missing required heads;
* checks each required head’s exact actual owner, export status, nonprivate
  status, declaration kind, and closed elaborated type;
* rejects an empty owner inventory and duplicate actual-origin declarations;
* runs `collectAxioms` for **every** actual-origin name, including private and
  generated declarations, and allows only `propext`, `Classical.choice`, and
  `Quot.sound`;
* emits the same public-head, per-declaration, per-origin, and total evidence
  rows with the same counts, kinds, fingerprints, and axiom fields.

The four progress statements only report arrival after imports, completion of
the required public-head checks, completion of full enumeration, and each
owner’s completed checks. They do not change the Lean environment, return
early, catch failures, or substitute a success condition. Their prefix lies
outside the audited `ACTUAL_CONTINUATION_ENDPOINT_CAPS_*` marker family, so
the independent strict transcript parser remains unchanged.

## Remaining executable gate

The optimized audit still needs a successful native strict run, actual output
bytes, exact final committed-source binding, and independent verification of
its complete real transcript. No successful output or transcript is inferred
from this source review or from the earlier resource-limited attempt.
