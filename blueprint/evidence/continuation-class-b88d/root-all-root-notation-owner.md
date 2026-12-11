# OriginalAllRootExteriorJunction: notation projection repair

Status: source-only compiler repair, executable acceptance pending.

Executed source: 618c218ec91a8e33c0d6df26c9eb6335520bc3e5.
Replacement: ce98229ca114852b9e623e24f43083287182cc1f.
Diagnostic packet: 773a04ee933a4a8c101da777b452595cfe3e5514.
Exact head: ca001b0f72c5bdae877c48a149ba10f3f12da088; run 48688069587; job 149655980362; attempt 1.
Complete raw SHA256: f84f4cc3c46dc2ca28ae7e8bf92c1e19e5fa7d623fe62e27e664d3bfc25c95c1.

## Observed failure

The complete owner block reports unknown notation projections beginning at line 104: P.packing.subsequence, P.size, Forest.parent, P.payload.root and further fields/methods. The two later declaration/guard failures and Bool inference failures occur after these unresolved heads. The previously repaired CommonRoot owner compiled in this run; no fresh phase or root-batch acceptance is claimed.

## Exact replacement

Parenthesize all 43 occurrences of the local P notation before a projection (P.field becomes (P).field), and all 7 occurrences of the local Forest notation before a projection. No other byte changes. The two aliases remain exactly P := X.chosen and Forest := X.trees.forest.

The reverse textual transformation recovers the entire original file exactly. Both guards and all imports, options, theorem names, quantifiers, expressions and proof operations are otherwise unchanged. Raw public header bytes necessarily change at these parser sites; after this parenthesization normalization the complete headers are identical. The intended two propositions are unchanged: the same initial strict clock, all original sites, all root cuts and later probes, full original values and exact filled-level target.

## Scope

No branch, inventory, controls, source assumptions, selectors, forest fields, paths or payloads were changed. This is a syntax repair only and still requires the same hosted compiler/audit gate.
