# Exact source/interface corrections before future formalization

1. In `WeightedBoundaryDraft.lean`, replace the first plain

```lean
noncomputable section
```

by the project's explicit exported-definition pattern:

```lean
@[expose] public noncomputable section
```

Alternatively export the intended public heads individually and keep helpers private. The actual resulting export/kind inventory must be enforced by the future fresh audit. This is not permission to assume the other proof bodies elaborate.

2. Add a native identity-collar readback, not a new geometric premise: for the SAME continuous identity recovery `γ:[0,r)→Native ends`, the composition `w∘γ` is locally constant on a preconnected interval. Hence `w(γ t)=w(γ 0)` for every parameter, and `extension_native` gives the corresponding total-space values.

3. The final native consumer must prove a full carrier equivalence `e:B≃boundary X` and `∀b, nativeBoundaryWeight b=W(e b)` from the existing actual collars and their readbacks. Merely adding this equality as an unexplained hypothesis would leave the native target unpaid. Do not replace B with an image set or remove the native τ=0 identity points from I.
