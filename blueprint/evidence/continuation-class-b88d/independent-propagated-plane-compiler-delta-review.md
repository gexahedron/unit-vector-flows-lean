# Independent propagated plane compiler-delta review

These two isolated source changes propagate exact compiler failures already observed in the currently running frozen15 scope. They do not change frozen15 itself.

1. `OriginalNativeInteriorNeckWholeMark.lean`: `be0228c7c4b9f8060d94b9aea587c1dd5a45c179` → `d73bd8d14439be254e2d7eff8a83bc3a7b9c429f`. The sole addition is `change ψ.symm (ψ (u z)) ∈ Vmark at h` before the existing inverse rewrite. This is the exact chart/partial-equivalence coercion normalization used in the independently reviewed boundary repair 8c8a770. The existing actual source-membership certificate and left inverse theorem are unchanged.

2. `OriginalPackedPlaneJunctionProbe.lean`: `247a8e2659cd4abc1e8b36f0b2a72346425e3c25` → `1a10eb6e0a26ea8f43b4e6f1f20f94091f6f93aa`. The sole addition is `Function.comp_def` to the inverse-radius limit simp, matching the independently reviewed growing-cut repair cc535621. The radius sequence, limit and clock remain identical.

I independently fetched both replacements. Mechanically deleting the single added line in the first file and the single added simp entry in the second reproduces the old files byte for byte. All five public propositions and all guards are unchanged. The prior mathematical reviews therefore continue to apply: 709921927a2a8b24f660bc9e160b4b2d16cc7c7d for the native helper, and f25dbad1baec1dc287ca6e0c8ce7ab1fb619be29 for the plane junction consumer.

Result: both source deltas pass. These are preventive repairs grounded in observed analogous failures, not compiler results for the isolated sources. The actual cylindrical plane-parent source 36795409e18b028df1a5f72b576f5b98842d4683 is unchanged.
