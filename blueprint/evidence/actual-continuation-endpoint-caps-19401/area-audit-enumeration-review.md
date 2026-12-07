# Independent review of the area-audit enumeration optimization

## Disposition

**The exact optimized area-audit source is accepted for a fresh strict run.**
Its declaration domain and every existing acceptance check are preserved.
This is a bounded source-equivalence verdict. Successful audit execution,
actual output bytes, final committed-source binding, and the complete real
transcript remain required for contribution acceptance.

Reviewed file: `JainFirst/Pairwise/NativeContinuationEndpointActualAreaAudit.lean`.

* Baseline publication: `de49ce83b8e98885d71a6f970c374d999309bbf1`.
* Baseline file SHA256:
  `b716ba9999605803bfcd94de53dcd182e9934c7d6bc5f252a95c121bfaf99df3`.
* Accepted optimized file SHA256:
  `ad9a2cb7f7b06cbc16d8504ee601dbedcf4329e5615de591290f8e3a3d03d46a`.

The earlier cap-audit report and equivalence record remain separate and
unchanged.

## Exact source comparison

I independently read the published baseline through Git and the current
working file, then verified the requested SHA256. Removing exactly the four
added `IO.eprintln` progress statements and substituting the original
enumeration block reproduces the baseline **byte for byte**. Every owner
inventory, public-head inventory, guard, recursive-axiom check, evidence row,
and final summary outside that block is therefore unchanged.

The required inventory still contains exactly **16 distinct public heads**
owned by the same **four implementation origins**. All **11 implementation
source files** matched publication `de49ce83...` byte for byte at this check;
their individual SHA256 values are retained in
`area-audit-enumeration-equivalence.json`.

## Equality of the enumerated domain

For a fixed owner `o` from the unchanged owners array, the old code scanned
`fullEnv.constants` and retained a name exactly when its actual module index
resolved to `o`.

The new code scans the **same full private environment** once and retains
`(actualOwner, name)` whenever `actualOwner` is in the owners array. Filtering
those pairs by first component `o` and projecting the names therefore gives
exactly the old membership condition. Every name accepted by the old scan
appears in that filtered group, and every name in the new group satisfies the
old predicate. A missing actual module index is excluded in both versions.

Neither version filters by visibility, private-name status, declaration kind,
required-head membership, or axiom usage. Both versions use the identical
`qsort Name.quickLt` for each owner. Existing duplicate-owner and
duplicate-declaration guards are unchanged. The optimization thus preserves
the complete private/generated/public domain and its canonical order.

## Unchanged acceptance conditions

The audit still requires the exact owner modules as direct public imports and
direct import-all imports; checks required heads for exact origin, exported
and nonprivate status, declaration kind, and closed elaborated type; and
rejects duplicate or missing heads, duplicate owners, empty owner inventories,
and duplicate actual-origin declarations.

Every actual-origin declaration still undergoes `collectAxioms`. The allowed
set remains exactly `propext`, `Classical.choice`, and `Quot.sound`. The public,
per-declaration, per-origin, and total evidence rows retain their original
fields, counts, kinds, fingerprints, and axiom lists. No check is skipped,
caught, replaced, or conditionalized by the optimization.

The four progress statements only report arrival after imports, completed
public-head checks, completed enumeration, and each completed owner. Their
distinct `ENDPOINT_AREA_AUDIT_PROGRESS` prefix is outside the audited
`ACTUAL_CONTINUATION_ENDPOINT_AREA_*` marker family. They do not change the
Lean environment or success conditions, and the existing independent strict
transcript parser requires no change.

## Executable gate

This review authorizes treating the frozen source as an equivalent audit
implementation for the next native strict run. It supplies no successful
audit execution or compiled artifact by itself. Final acceptance must inspect
the actual successful receipt, six output parts, and every real transcript
row against the final committed source.
