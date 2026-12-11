# Actual I11 CompleteLevel membership repair

Candidate `c48b30f593f2b73ec918fc69576fb67ef2b86990` replaces executed `80a6e6b7a975dc4c933af91fe697c3095fdfefd6` in `JainFirst/Unconditional/ContinuationLevelClass/OriginalCompleteLevelReadback.lean`. This is an uncompiled source candidate for the sole actual I11 failed owner; no branch or inventory is changed.

The full terminal owner block in packet `b0b97c1f64a2e7b08eff580d9afb6545530bd502`, raw lines 2454–2484, reports one primary mismatch at source line 262. After the already-present puncture and level rewrites, the stored root property supplies membership in a finite set, whereas the goal is membership in that same finite set coerced to a set. The source is `c3b18275192e2a1abb6f74d8faf7275634c4ab9c`, run `48836459000`, job `150164446413`; complete raw SHA256 is `7808c6cc6651aeaa960f04fe2c471a768a7ca60b1d96c3bbfb1853da2c62c22f`. Canonical manifest `1e676d7caff2b1f96486713f3770731b230a33dd` is maintained by the builder. No strict driver or audit was reached.

## Exact change

The only replacement is:

```lean
simpa only [CylindricalBubbleAllSiteLevelReadback.punctures,hLevel] using
```

to:

```lean
simpa only [Finset.mem_coe,CylindricalBubbleAllSiteLevelReadback.punctures,hLevel] using
```

The existing stored-root property on the following line is unchanged. No new assumption, set, root, selector, map or cut schedule is introduced.

## Pinned primary

The actual source's `lake-manifest.json`, blob `91cb985e775b02a98ea5f72c4c696893702c6e03`, pins mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. At that exact pin, `Mathlib/Data/Finset/Defs.lean`, blob `16601904a99a915459996af31abc19b3280dcf6b`, lines 124–126 declares:

```lean
theorem mem_coe {a : α} {s : Finset α} : a ∈ (s : Set α) ↔ a ∈ (s : Finset α) :=
  Iff.rfl
```

The explicit simp item therefore normalizes the target to the precise finite-set membership already furnished by the original root property. The previously necessary puncture/level readback remains intact.

## Exact preservation

The old and new complete sources were read. The single forward replacement and its unique inverse reproduce the complete files byte for byte. All six complete public headers and their positions are identical; all four full private theorem regions, all imports, options and print/guard controls, and the section-variable prefix are identical. This module contains no material definition. Source lines remain 347; UTF-8 bytes increase from 17,990 to 18,005. The new source SHA256 is `a7011e1e73d3f001328725484f029b8273c6f1844fea238e193bbb8f12512e01`, and the immutable blob was fetched back exactly.

The earlier center and norm proof changes are untouched. The compact analogue, if propagated, is a separate preventive candidate, not an emitted compact diagnostic. Compilation and exhaustive fresh acceptance remain pending.
