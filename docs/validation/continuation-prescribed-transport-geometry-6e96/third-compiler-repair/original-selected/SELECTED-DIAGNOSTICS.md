# Geometry repair2 — selected original compiler diagnostics

Producer run 48778158680, attempt 1, job 149959332631. Proof source `3f8ba3471fcc62360ad218da46f3f54ad71aac51`; controller `31ed171c0b9e5bc346d0f0550217c31329e541d3`.

The actual failed step is **14 — Incremental build and scoped fresh checks**. Readable collection and upload succeeded separately. This is a failed compiler run, with 20 source errors and 2 source warnings; no receipt verifier was invoked and no proof acceptance is claimed.

All 22 source diagnostic blocks are selected without the original build commands, archive/index, package inventory or whole job. Warnings remain fatal under the unchanged --wfail gate.

## Selected context 1

Original decoded-job lines 956–964; incremental lines 4–12. Only the original timestamp prefix was removed.

```text
warning: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:205:0: automatically included section variable(s) unused in theorem `JainFirst.Unconditional.ContinuationBreakingFrames.retainedPhysicalGeometry_matrix_firstJetBound`:
  [I₀.Boundaryless]
  [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀]
  [IsManifold I₁ ∞ N₁]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
```

## Selected context 2

Original decoded-job lines 967–972; incremental lines 15–20. Only the original timestamp prefix was removed.

```text
warning: JainFirst/Pairwise/NativePrescribedTransportHamiltonianGauge.lean:108:8: automatically included section variable(s) unused in theorem `_private.JainFirst.Pairwise.NativePrescribedTransportHamiltonianGauge.0.JainFirst.Unconditional.ContinuationBreakingFrames.ambientFrameChange_eq_zeroTubeFrames`:
  [IsManifold I ∞ M]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [IsManifold I ∞ M] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
```

## Selected context 3

Original decoded-job lines 973–983; incremental lines 21–31. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportHamiltonianGauge.lean:220:26: Application type mismatch: The argument
  C.tube.radius_pos
has type
  0 < C.tube.radius
but is expected to have type
  ‖0‖ < C.tube.radius
in the application
  mem_ball_zero_iff.mpr C.tube.radius_pos

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLT ↦ 2
```

## Selected context 4

Original decoded-job lines 984–994; incremental lines 32–42. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportHamiltonianGauge.lean:222:26: Application type mismatch: The argument
  S.radius_pos
has type
  0 < S.radius
but is expected to have type
  ‖0‖ < S.radius
in the application
  mem_ball_zero_iff.mpr S.radius_pos

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLT ↦ 2
```

## Selected context 5

Original decoded-job lines 997–1016; incremental lines 45–64. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:205:63: unsolved goals
case e_6
D : Type
inst✝² : Fintype D
form : SmoothTwoForm (sphereProductModel D) (D → ↑UnitSphere)
P : StripData form
L₀ L₁ : Set (D → ↑UnitSphere)
γ : C(ChordInterval, D → ↑UnitSphere)
V : Type
inst✝¹ : NormedAddCommGroup V
inst✝ : NormedSpace ℝ V
coordinates : ChordFlowCoordinates P L₀ L₁ γ V
flow : ChordRotationFlow coordinates
m : C(ChordInterval × ChordInterval, D → ↑UnitSphere)
Tu : (d : D) → SphereStripTransport (stripSphereCoordinate (coordinates.straightC m) d)
z : ℝ × ℝ
d : D
hz : z.2 ∈ Icc 0 1
⊢ flow.rot d z.2 * (Tu d).matrix (stripParameter z.1, chordParameter z.2) * (flow.rot d ↑mid)ᵀ =
    flow.rot d z.2 * stripMap (Tu d).matrix z * (flow.rot d ↑mid)ᵀ
```

## Selected context 6

Original decoded-job lines 1017–1019; incremental lines 65–67. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:262:52: Unknown identifier `𝓝`

Note: It is not possible to treat `𝓝` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
```

## Selected context 7

Original decoded-job lines 1020–1022; incremental lines 68–70. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:267:63: Unknown identifier `𝓝`

Note: It is not possible to treat `𝓝` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
```

## Selected context 8

Original decoded-job lines 1023–1023; incremental lines 71–71. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:286:31: Unknown identifier `«mid».property`
```

## Selected context 9

Original decoded-job lines 1024–1024; incremental lines 72–72. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:289:10: Unknown identifier `«mid».property`
```

## Selected context 10

Original decoded-job lines 1025–1037; incremental lines 73–85. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:337:6: Application type mismatch: The argument
  (T.spliced.Tu d).orthogonal (stripParameter ?m.2634, chordParameter ?m.2635)
has type
  (T.spliced.Tu d).matrix (stripParameter ?m.2634, chordParameter ?m.2635) ∈ SO₃
but is expected to have type
  stripMap (T.spliced.Tu d).matrix (anchor + (R, 0)) ∈ SO₃
in the application
  Submonoid.mul_mem SO₃ (T.flow.mem d anchor.2)
    ((T.spliced.Tu d).orthogonal (stripParameter ?m.2634, chordParameter ?m.2635))

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instMul ↦ 2
  Real.instAdd ↦ 70545
```

## Selected context 11

Original decoded-job lines 1038–1043; incremental lines 86–91. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:359:4: 'change' tactic failed, pattern
  ((T.spliced.field R ⋯).matrix d) (stripParameter z.1, chordParameter z.2) =
    T.flow.rot d z.2 * (T.spliced.Tu d).matrix (stripParameter (z.1 + R), chordParameter z.2) *
      T.spliced.leftAlign R ⋯ d
is not definitionally equal to target
  RG.matrixMap (stripParameter z.1, chordParameter z.2) d = M z d * L d
```

## Selected context 12

Original decoded-job lines 1044–1044; incremental lines 92–92. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:398:31: Unknown identifier `𝓝`
```

## Selected context 13

Original decoded-job lines 1045–1055; incremental lines 93–103. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:399:57: Application type mismatch: The argument
  hzR
has type
  z.1 < -(R / 2) - 1
but is expected to have type
  ?m.4063 ∈ {b | b.1 < ?m.4060}
in the application
  IsOpen.mem_nhds (isOpen_lt continuous_fst continuous_const) hzR

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLT ↦ 3
```

## Selected context 14

Original decoded-job lines 1056–1058; incremental lines 104–106. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:443:52: Unknown identifier `𝓝`

Note: It is not possible to treat `𝓝` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
```

## Selected context 15

Original decoded-job lines 1059–1061; incremental lines 107–109. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:448:64: Unknown identifier `𝓝`

Note: It is not possible to treat `𝓝` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
```

## Selected context 16

Original decoded-job lines 1062–1062; incremental lines 110–110. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:467:31: Unknown identifier `«mid».property`
```

## Selected context 17

Original decoded-job lines 1063–1063; incremental lines 111–111. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:470:10: Unknown identifier `«mid».property`
```

## Selected context 18

Original decoded-job lines 1064–1073; incremental lines 112–121. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:477:4: Type mismatch: After simplification, term
  h
 has type
  (positiveBreakingPreglue coordinates w u R) (stripParameter R, mid) =
    u.map (stripParameter (R + (-(R, 0)).1), chordParameter (1 / 2 + (-(R, 0)).2))
but is expected to have type
  (positiveBreakingPreglue coordinates w u R) (stripParameter R, mid) = u.map (mid, mid)

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instAdd ↦ 1
```

## Selected context 19

Original decoded-job lines 1074–1086; incremental lines 122–134. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:518:6: Application type mismatch: The argument
  (T.spliced.Tu d).orthogonal (stripParameter ?m.2638, chordParameter ?m.2639)
has type
  (T.spliced.Tu d).matrix (stripParameter ?m.2638, chordParameter ?m.2639) ∈ SO₃
but is expected to have type
  stripMap (T.spliced.Tu d).matrix (anchor + (-R, 0)) ∈ SO₃
in the application
  Submonoid.mul_mem SO₃ (T.flow.mem d anchor.2)
    ((T.spliced.Tu d).orthogonal (stripParameter ?m.2638, chordParameter ?m.2639))

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instMul ↦ 2
  Real.instAdd ↦ 70545
```

## Selected context 20

Original decoded-job lines 1087–1092; incremental lines 135–140. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:540:4: 'change' tactic failed, pattern
  ((T.spliced.field R ⋯).matrix d) (stripParameter z.1, chordParameter z.2) =
    T.flow.rot d z.2 * (T.spliced.Tu d).matrix (stripParameter (z.1 + -R), chordParameter z.2) *
      T.spliced.rightAlign R ⋯ d
is not definitionally equal to target
  RG.matrixMap (stripParameter z.1, chordParameter z.2) d = M z d * L d
```

## Selected context 21

Original decoded-job lines 1093–1093; incremental lines 141–141. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:579:31: Unknown identifier `𝓝`
```

## Selected context 22

Original decoded-job lines 1094–1104; incremental lines 142–152. Only the original timestamp prefix was removed.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:580:57: Application type mismatch: The argument
  hzR
has type
  R / 2 + 1 < z.1
but is expected to have type
  ?m.4083 ∈ {b | ?m.4076 < b.1}
in the application
  IsOpen.mem_nhds (isOpen_lt continuous_const continuous_fst) hzR

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLT ↦ 3
```

The complete original job, incremental, index, archives and all unselected records remain internal. The accompanying binding records their exact size and hash, the original terminal identities and immutable source pins. Action #213 remains Open.
