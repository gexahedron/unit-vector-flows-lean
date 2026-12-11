# Held compact readback: explicit finite-set membership conversion

**Preventive source readiness only.** Candidate `13a1cb9c98dd7141aaef9fa794bea090f86e052f` replaces `1613d892827f82327967acb92c0c25269307fb57` in `CompactOriginalCompleteLevelReadback.lean`. No compact compiler failure, activation or acceptance is claimed.

The currently held checkpoint is `17b6d71a630f1fbb2d45c6e1e5737fe50dd796d3`, effective inventory SHA256 `889d93f1de608ad594663614167b53b38ad9979640f331de1d3c3c9f741ed061`. This receipt does not mutate that inventory or any ref.

## Concrete observed analogue

The complete actual moving I11 diagnostic `b0b97c1f64a2e7b08eff580d9afb6545530bd502` reports a finite-set versus coerced-set membership mismatch at `OriginalCompleteLevelReadback.lean:262`. Its source repair is `c48b30f593f2b73ec918fc69576fb67ef2b86990`, with owner `f151b636d4d1fd7130139875e92fd026c25fde7d` and machine `d3fac65e74c03a2094ed6adc7b08b63f82eafc2f`.

In the compact source, lines 208–221 contain the literal same coercion boundary: `hCF` excludes the stored point from `(W.punctures j : Set R2)`, while `(A.payload.root k).2.property` proves membership in the finite set `W.punctures` at the stored level. The exact existing `hLevel` identifies that level with `j`.

The root-site primaries are unchanged: `CompactBubbleForest.lean` (`c39ebff5e2afb25a838c9a797dc053c58e13e3f0`) defines `Site` using `CompactOrderedRootSite W.punctures`; `CompactBubbleRootPackingOrdered.lean` (`3ba0982c8f6c9e15348dd26f495a45080ba3787b`) defines this as `Σ i, (Z i : Type)`. The compact puncture family is already the literal `W.punctures`. No moving-specific puncture unfolding is added.

## Exact one-expression repair

At line 221, replace:

```lean
simpa only [hLevel] using (A.payload.root k).2.property
```

with:

```lean
simpa only [Finset.mem_coe,hLevel] using (A.payload.root k).2.property
```

The exact pinned mathlib source `Mathlib/Data/Finset/Defs.lean`, blob `16601904a99a915459996af31abc19b3280dcf6b` at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, declares `Finset.mem_coe` at lines 124–126 as the equivalence between membership in `(s : Set α)` and in `s : Finset α`, proved by `Iff.rfl`. This is an explicit representation conversion on the same finite set.

## Preservation and limit

The unique forward replacement and complete inverse are exact. All six complete public headers and their source positions, all four full private theorem declarations, every import, option and print/guard control, all original hypotheses and all maps/forest/clock/test-set data remain unchanged. This module has no material definition. Source lines remain 304. UTF-8 bytes increase from 15,065 to 15,080; the new source SHA256 is `2bd96b28b71ad527b46194c8c1a66f77fdb3163624883bd4d830da4730d28f18`. The candidate was fetched back exactly.

The topology scope remains 15 owners, 45 public declarations, seven material bodies, fourteen authored private types and sixteen fresh roots. A later bounded inventory update and actual compilation are separate tasks; neither is asserted here.
