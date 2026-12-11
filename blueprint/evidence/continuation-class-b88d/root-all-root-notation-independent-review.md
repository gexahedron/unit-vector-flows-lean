# Independent root exterior notation repair review

Result: PASS for the exact source delta; executable acceptance remains pending.

- OriginalAllRootExteriorJunction source before: `618c218ec91a8e33c0d6df26c9eb6335520bc3e5`.
- Replacement: `ce98229ca114852b9e623e24f43083287182cc1f`.
- Complete diagnostic: `773a04ee933a4a8c101da777b452595cfe3e5514`.
- Executed head/run/job: `ca001b0f72c5bdae877c48a149ba10f3f12da088`, 48688069587 /149655980362, attempt1.
- Owner note: `c60fdf2732c119ce65f9f6394c9fe54ef7bfd644`.

I independently fetched both complete source blobs and read the full source-bound primary error block. The failures begin at qualified uses of the local notation P and Forest, including the public proposition, then cascade through omitted declarations and guards.

The complete replacement is exactly:
1. all43 `P.` projections become `(P).`;
2. all7 `Forest.` projections become `(Forest).`.

Reversing precisely these two transformations recovers every byte of the original file. The definitions of the aliases remain P := X.chosen and Forest := X.trees.forest. No import, option, declaration name, guard, quantifier, selector, map, forest identity, root family, or mathematical expression changes beyond explicit parser grouping. Both public propositions retain the same intended original full-root exterior and later strict-clock contract.

This review does not treat the absence of later error rows as a compile pass. The same full source/actual-origin/closed-type/Std3 gates remain required. No branch or active-control mutation was performed.
