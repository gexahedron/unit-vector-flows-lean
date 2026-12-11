# Prescribed transport geometry: selected first compiler diagnostics

These are bounded exact timestamp-stripped excerpts from original job149893780131, run48759007595 attempt1. The complete original job and incremental record remain internal. Repeated full local contexts, build commands, dependency output and final wrapper output are intentionally omitted. The excerpts below retain all five actual errors and all six warnings in the sole failed owner.

Source: `JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean` at `a297c7e01b829da7e8dd852ad5779bed25a5e444`, 13593 bytes / SHA256 `998559ce3da7745f27c219c707cb0915a90b0d563d56b1755d9bd69115f6bc80`.

## Proposition-local instance style warning

Original lines 941–946; 303 bytes; SHA256 `b9fb2e48f4a76e1d38bd38033327034dccd6bdb7a689b29b8b4466055c329537`.

```text
warning: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:123:2: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.
```

## First injectivity membership mismatch

Original lines 949–954; 290 bytes; SHA256 `01b2e56d946f4b7e9fd7f71de785a5bc89f629d09f362745a73693004c956795`.

```text
error: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:132:4: Type mismatch: After simplification, term
  CobordismFixedBoundaryAmbientFrame.matrix_injective F q
 has type
  Injective ⇑(F.matrix q)
but is expected to have type
  (F.matrix q, v) ∈ {p | Injective ⇑p.1}
```

## Second injectivity membership mismatch

Original lines 955–960; 290 bytes; SHA256 `e60fc64fff0f9c0f85f6ca87d80acfbbe202e41797d44e97233060f594101031`.

```text
error: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:135:4: Type mismatch: After simplification, term
  CobordismFixedBoundaryAmbientFrame.matrix_injective G q
 has type
  Injective ⇑(G.matrix q)
but is expected to have type
  (G.matrix q, v) ∈ {p | Injective ⇑p.1}
```

## Frame-change regularity target mismatch

Original lines 961–976; 884 bytes; SHA256 `3a2185209954e16f201fcc3977be5a85587a9be54349a97425f7a30c6883beab`.

```text
error: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:159:2: Type mismatch: After simplification, term
  h
 has type
  And
    (ContDiffOn ℝ ∞ (fun z => cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix z) ∘SL stripMap F.matrix z)
      closedStrip)
    (MemLp (fun z => cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix z) ∘SL stripMap F.matrix z) ∞
        (volume.restrict openStrip) ∧
      MemLp
        (stripFibreJetField fun z =>
          cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix z) ∘SL stripMap F.matrix z)
        ∞ (volume.restrict openStrip))
but is expected to have type
  And (ContDiffOn ℝ ∞ (ambientFrameChange F G) closedStrip)
    (MemLp (ambientFrameChange F G) ∞ (volume.restrict openStrip) ∧
      MemLp (stripFibreJetField (ambientFrameChange F G)) ∞ (volume.restrict openStrip))
```

## Initial boundary error header

Original lines 977–978; 104 bytes; SHA256 `f23d53cf324042ffbf642759528e92dd579067dda8a30dfb9498614b1e1717e0`.

```text
error: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:185:2: unsolved goals
case false
```

## Initial boundary retained frame goal

Original lines 1009–1017; 462 bytes; SHA256 `7fcfa4aa2c3660432992fb9626193b30a1e50af0a5fdf75a5989c8522a58eee6`.

```text
F G : CobordismFixedBoundaryAmbientFrame i u
s : ℝ
v : E
hStart : chordParameter 0 = chordStart
hFinish : chordParameter 1 = chordFinish
⊢ (G.frame (stripParameter s, chordStart))
        ((G.frame (stripParameter s, chordParameter 0)).symm ((F.frame (stripParameter s, chordParameter 0)) v)) ∈
      (↑(mfderiv% ⇑j₀ (Exists.choose ⋯))).range ↔
    (F.frame (stripParameter s, chordStart)) v ∈ (↑(mfderiv% ⇑j₀ (Exists.choose ⋯))).range
```

## Final boundary error header

Original lines 1018–1019; 103 bytes; SHA256 `eb8157f00142d05a8298d44778f4ce318937b53937d0158610de907775899de3`.

```text
error: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:191:2: unsolved goals
case true
```

## Final boundary retained frame goal

Original lines 1050–1058; 464 bytes; SHA256 `8bf6300d74afe25c67f365db0853777212d163ef1c5d82fc8db39f78b978640c`.

```text
F G : CobordismFixedBoundaryAmbientFrame i u
s : ℝ
v : E
hStart : chordParameter 0 = chordStart
hFinish : chordParameter 1 = chordFinish
⊢ (G.frame (stripParameter s, chordFinish))
        ((G.frame (stripParameter s, chordParameter 1)).symm ((F.frame (stripParameter s, chordParameter 1)) v)) ∈
      (↑(mfderiv% ⇑j₁ (Exists.choose ⋯))).range ↔
    (F.frame (stripParameter s, chordFinish)) v ∈ (↑(mfderiv% ⇑j₁ (Exists.choose ⋯))).range
```

## Unused initial endpoint simplification

Original lines 1059–1063; 225 bytes; SHA256 `15aa6e2c442750a8ca15ed7a18f7a7df9cb19eb631e7c983ac1f5c37957bb693`.

```text
warning: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:190:15: This simp argument is unused:
  hStart

Hint: Omit it from the simp argument list.
  [apply] simp only [ContinuousLinearEquiv.apply_symm_apply]
```

## Unused initial inverse simplification

Original lines 1066–1070; 225 bytes; SHA256 `231443296bef5154554a30d13d701c491f0db481660ed5ad92d234c83d48a8e9`.

```text
warning: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:190:23: This simp argument is unused:
  ContinuousLinearEquiv.apply_symm_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [hStart]
```

## Unused final endpoint simplification

Original lines 1073–1077; 226 bytes; SHA256 `28602323b535fa2e80d76491a15165356818c30fdf87cf3bd9654f8dad505f13`.

```text
warning: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:196:15: This simp argument is unused:
  hFinish

Hint: Omit it from the simp argument list.
  [apply] simp only [ContinuousLinearEquiv.apply_symm_apply]
```

## Unused final inverse simplification

Original lines 1080–1084; 226 bytes; SHA256 `0f8d37da06d1cc113a5ff167fd1bff5dbbd8e076cbf9db1e4a444b13ba670dad`.

```text
warning: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:196:24: This simp argument is unused:
  ContinuousLinearEquiv.apply_symm_apply

Hint: Omit it from the simp argument list.
  [apply] simp only [hFinish]
```

## Second proposition-local instance style warning

Original lines 1087–1092; 303 bytes; SHA256 `e39f4dc3fecc7d10ce26a97957397d8e33d9f0cfdcc3c8c3d0b7e74fbf349b29`.

```text
warning: JainFirst/Pairwise/CobordismFixedBoundaryAmbientFrameGauge.lean:246:2: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.
```

This failed build establishes no fresh audit or receipt acceptance. Root owns the minimal source repair; all original parameters and boundary-frame witnesses remain subject to exact source and compiler review.
