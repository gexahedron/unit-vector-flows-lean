# Geometry3: selected original failed-build contexts

These are bounded literal excerpts from the completed original run48785938400/1, job149986195994, producerd8fb8f014cb0ff1f9346303d657e79b272146848, proofccb3845654dec7d5825731309cc894670155189b. Only the original timestamp prefixes are removed. The full original job, incremental record, index and archives remain internal.

The original incremental record is29,149 bytes / SHA256169e6a9b0d1752168cf0a8a87d8e598afac7be0c9955402d7a3be0b6770d227e, recovered exactly from original lines962–1364. All26 error headers and the one warning header are represented below. Both full remaining neck goals are retained with their immediate local alignment context; earlier repeated global telescopes, process command lines and repetitive instance-tracing hints are deliberately omitted. No omitted region is described as verified by the excerpts alone.

Actual build/fresh-check step14 failed; collection15–16 and progress preservation/package/upload17–19 succeeded. Two separate owners built incrementally; this grants no package or fresh audit acceptance. No receipt checker was invoked.

## 1. Unused automatic section instances in FrameGauge

Original lines965–971; 586 bytes / SHA25613e6ad78628ce55c01909c7c98f4b268ba845f48bd0dfb0fabe23732abcea0e0 after timestamp removal.

```text
warning: JainFirst/Pairwise/NativePrescribedTransportFrameGauge.lean:241:0: automatically included section variable(s) unused in theorem `JainFirst.Unconditional.ContinuationBreakingFrames.exists_retained_to_prescribedTransport_completedEquivalences`:
  [I₀.Boundaryless]
  [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀]
  [IsManifold I₁ ∞ N₁]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in theorem ...
```

## 2. Negative neck orthogonality tactic and expected value

Original lines977–983; 471 bytes / SHA25642696ac8885d5447dba7042ba4fef550be0e0ca7724382a8e85758d7f84779cf after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:340:12: unknown tactic
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:338:10: Type mismatch: After simplification, term
  (T.spliced.Tu d).orthogonal
 has type
  ∀ (q : ChordInterval × ChordInterval), (T.spliced.Tu d).matrix q ∈ SO₃
but is expected to have type
  (T.spliced.Tu d).matrix (stripParameter (anchor + (R, 0)).1, chordParameter (anchor + (R, 0)).2) ∈ SO₃
```

## 3. Negative remaining-goal header

Original lines984–984; 93 bytes / SHA256d6191067612a14f5539206490f51e1a774adbf329bb9ce2329d2e20a0a950957 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:271:82: unsolved goals
```

## 4. Negative local alignment data and complete remaining goal; earlier repeated global telescope omitted

Original lines1056–1109; 3209 bytes / SHA256cd2b7176993f31c8c303765a020f09a6aa174cec273c59ba881d2c551fa790cf after timestamp removal.

```text
hToEnd : ‖toEndpoint‖ ≤ BU * BW
hToPreglue : ‖toPreglue‖ ≤ BU * BW
A₀ : D → M₃ := fun d => (T.flow.rot d ↑mid)ᵀ
L : D → M₃ := T.spliced.leftAlign R ⋯
M : ℝ × ℝ → D → M₃ := fun z d => T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix (z + (R, 0))
M₀ : D → M₃ := M anchor
hM₀ : ∀ (d : D), M₀ d ∈ SO₃
⊢ let G := (T.spliced.field R ⋯).ambientFrame;
  let anchor := (-R, ↑mid);
  ∃ toEndpoint toPreglue,
    toEndpoint =
        cobordismFixedBoundary_smoothLeftInverse
            ((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix (mid, mid)) ∘SL
          stripMap G.matrix anchor ∧
      toPreglue =
          cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix anchor) ∘SL
            (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix (mid, mid) ∧
        (∀ (v : D → EuclideanSpace ℝ (Fin 2)), toPreglue (toEndpoint v) = v) ∧
          (∀ (v : D → EuclideanSpace ℝ (Fin 2)), toEndpoint (toPreglue v) = v) ∧
            ‖toEndpoint‖ ≤ BU * BW ∧
              ‖toPreglue‖ ≤ BU * BW ∧
                (∀ z ∈ Floer.closedStrip,
                    z.1 ≤ -(R / 2) - 1 →
                      stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                              (z + (R, 0)) ∘SL
                            toEndpoint =
                          stripMap G.matrix z ∧
                        stripMap G.matrix z ∘SL toPreglue =
                          stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                            (z + (R, 0))) ∧
                  ∀ z ∈ openStrip,
                    z.1 < -(R / 2) - 1 →
                      ((fun q => stripMap G.matrix q) =ᶠ[𝓝 z] fun q =>
                          stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                              (q + (R, 0)) ∘SL
                            toEndpoint) ∧
                        fderiv ℝ (fun q => stripMap G.matrix q) z =
                            fderiv ℝ
                              (fun q =>
                                stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                                    (q + (R, 0)) ∘SL
                                  toEndpoint)
                              z ∧
                          ((fun q =>
                                stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                                  (q + (R, 0))) =ᶠ[𝓝 z]
                              fun q => stripMap G.matrix q ∘SL toPreglue) ∧
                            fderiv ℝ
                                (fun q =>
                                  stripMap
                                    (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                                    (q + (R, 0)))
                                z =
                              fderiv ℝ (fun q => stripMap G.matrix q ∘SL toPreglue) z
```

## 5. Positive neck orthogonality tactic and expected value

Original lines1110–1116; 473 bytes / SHA256e3da5043a7bdd08c68c7709fdc770a153bde5374a1eb52537c4b7439b61ea827 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:520:12: unknown tactic
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:518:10: Type mismatch: After simplification, term
  (T.spliced.Tu d).orthogonal
 has type
  ∀ (q : ChordInterval × ChordInterval), (T.spliced.Tu d).matrix q ∈ SO₃
but is expected to have type
  (T.spliced.Tu d).matrix (stripParameter (anchor + (-R, 0)).1, chordParameter (anchor + (-R, 0)).2) ∈ SO₃
```

## 6. Positive remaining-goal header

Original lines1117–1117; 93 bytes / SHA256a51794287264a7423271574cedc8f19db26160c2376f6dac0f5057ebbf354b23 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportNeckAlignment.lean:451:82: unsolved goals
```

## 7. Positive local alignment data and complete remaining goal; earlier repeated global telescope omitted

Original lines1189–1242; 3210 bytes / SHA25610b7a257b24436d157f437da93c2d95b133b209d30d224899a2f74836dcd660b after timestamp removal.

```text
hToEnd : ‖toEndpoint‖ ≤ BU * BW
hToPreglue : ‖toPreglue‖ ≤ BU * BW
A₀ : D → M₃ := fun d => (T.flow.rot d ↑mid)ᵀ
L : D → M₃ := T.spliced.rightAlign R ⋯
M : ℝ × ℝ → D → M₃ := fun z d => T.flow.rot d z.2 * stripMap (T.spliced.Tu d).matrix (z + (-R, 0))
M₀ : D → M₃ := M anchor
hM₀ : ∀ (d : D), M₀ d ∈ SO₃
⊢ let G := (T.spliced.field R ⋯).ambientFrame;
  let anchor := (R, ↑mid);
  ∃ toEndpoint toPreglue,
    toEndpoint =
        cobordismFixedBoundary_smoothLeftInverse
            ((T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix (mid, mid)) ∘SL
          stripMap G.matrix anchor ∧
      toPreglue =
          cobordismFixedBoundary_smoothLeftInverse (stripMap G.matrix anchor) ∘SL
            (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix (mid, mid) ∧
        (∀ (v : D → EuclideanSpace ℝ (Fin 2)), toPreglue (toEndpoint v) = v) ∧
          (∀ (v : D → EuclideanSpace ℝ (Fin 2)), toEndpoint (toPreglue v) = v) ∧
            ‖toEndpoint‖ ≤ BU * BW ∧
              ‖toPreglue‖ ≤ BU * BW ∧
                (∀ z ∈ Floer.closedStrip,
                    R / 2 + 1 ≤ z.1 →
                      stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                              (z + (-R, 0)) ∘SL
                            toEndpoint =
                          stripMap G.matrix z ∧
                        stripMap G.matrix z ∘SL toPreglue =
                          stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                            (z + (-R, 0))) ∧
                  ∀ z ∈ openStrip,
                    R / 2 + 1 < z.1 →
                      ((fun q => stripMap G.matrix q) =ᶠ[𝓝 z] fun q =>
                          stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                              (q + (-R, 0)) ∘SL
                            toEndpoint) ∧
                        fderiv ℝ (fun q => stripMap G.matrix q) z =
                            fderiv ℝ
                              (fun q =>
                                stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                                    (q + (-R, 0)) ∘SL
                                  toEndpoint)
                              z ∧
                          ((fun q =>
                                stripMap (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                                  (q + (-R, 0))) =ᶠ[𝓝 z]
                              fun q => stripMap G.matrix q ∘SL toPreglue) ∧
                            fderiv ℝ
                                (fun q =>
                                  stripMap
                                    (T.flow.prescribedPhysicalRotationField u.map T.spliced.Tu).ambientFrame.matrix
                                    (q + (-R, 0)))
                                z =
                              fderiv ℝ (fun q => stripMap G.matrix q ∘SL toPreglue) z
```

## 8. CompletedOperator omission, first Fact failure and two domain/norm mismatches

Original lines1245–1276; 1581 bytes / SHA2569864f45ab52dad8e47cfd00dc148db623730c460629792f6f9a95a0e625d8942 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:95:0: cannot omit referenced section variable `inst✝`
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:171:6: failed to synthesize instance of type class
  Fact (1 ≤ 4)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:197:28: Application type mismatch: The argument
  P.reference.background_mem
has type
  P.reference.background ∈ boundedCompositionDomain P.reference.backgroundDomain
but is expected to have type
  closure[PseudoMetricSpace.toUniformSpace.toTopologicalSpace] (range ⇑?m.1452) ⊆ P.reference.backgroundDomain
in the application
  exists_spatialCoefficientFirstJet_lp ?m.1452 P.reference.backgroundDomain ?m.1585 P.reference.tube.radius
    P.reference.background_mem

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instMax ↦ 2
  Real.instMul ↦ 4
  Real.instOne ↦ 4
  Real.instAdd ↦ 28
  Real.instZero ↦ 56
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:203:26: Application type mismatch: The argument
  P.reference.tube.radius_pos
has type
  0 < P.reference.tube.radius
but is expected to have type
  ‖0‖ < P.reference.tube.radius
in the application
  mem_ball_zero_iff.mpr P.reference.tube.radius_pos

Note: The following definitions were not unfolded because their definition is not exposed:
  Real.instLT ↦ 2
```

## 9. CompletedOperator exact missing-instance type at original line1277

Original lines1277–1278; 143 bytes / SHA256dee71de9fab9f4ecd40bfc37c37f2bc5433573e1e4fd2aab3948962f89720107 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:264:11: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 10. CompletedOperator exact missing-instance type at original line1281

Original lines1281–1282; 143 bytes / SHA256475feb62a271c102bd882e2da7d34f4b1b36cda98dd66b10ca76c4015c082eba after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:264:49: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 11. CompletedOperator exact missing-instance type at original line1285

Original lines1285–1286; 160 bytes / SHA256ed795254a59a2ac3fa8bbf5b97a844d8b2e45aaee87241ceee9f4aafb09c44b1 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:265:11: failed to synthesize instance of type class
  TopologicalSpace ↥(StripLp 4)
```

## 12. CompletedOperator exact missing-instance type at original line1289

Original lines1289–1290; 142 bytes / SHA256e6daa4f3f736410cda7d31ec8a47dd08e5cc39158468b6a28412f207ae3dd53b after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:267:6: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 13. CompletedOperator exact missing-instance type at original line1293

Original lines1293–1294; 143 bytes / SHA25642bc4f3e7f6ede811fa8516c438af39613755638c609b78d8329c1b6758289e5 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:282:32: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 14. CompletedOperator exact missing-instance type at original line1297

Original lines1297–1298; 143 bytes / SHA256b052bcbad7d28051c8f9f90e2415b527cfae4060f38a54ad2fb828636d6b08f8 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:283:37: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 15. CompletedOperator exact missing-instance type at original line1301

Original lines1301–1302; 143 bytes / SHA2562ea02009943da5fa90b6179f3601dbd537f06d20f1bd9a14f980e4dcd69bead4 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:284:32: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 16. CompletedOperator exact missing-instance type at original line1305

Original lines1305–1306; 143 bytes / SHA2566f457c4951c5b4ff1248b725b2b9b818ec984f9d18569d1f151ae49acef56af6 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:285:37: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 17. CompletedOperator exact missing-instance type at original line1309

Original lines1309–1310; 142 bytes / SHA2563aec95166e7bf8fd6150a23d45f511c6dd03a2745d833b4c8a03c102e98eb42a after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:290:6: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 18. CompletedOperator exact missing-instance type at original line1313

Original lines1313–1314; 182 bytes / SHA256cb68e115733a35fb8111599a57560bb858d8879e8592e3f03088a70174620d42 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:293:7: failed to synthesize instance of type class
  TopologicalSpace ↥(StripW1p δ P.reference.planes 4)
```

## 19. CompletedOperator exact missing-instance type at original line1317

Original lines1317–1318; 183 bytes / SHA25611ee3de86870610b5c5116704196ddd0b31bad8fe9b68a770459f250d0f052c0 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:295:45: failed to synthesize instance of type class
  TopologicalSpace ↥(StripW1p δ P.reference.planes 4)
```

## 20. CompletedOperator exact missing-instance type at original line1321

Original lines1321–1322; 143 bytes / SHA256aede156f1db6dea897753f079ee3d1910b262ee9cc78fc7b86eb5717404981b7 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:296:19: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 21. CompletedOperator exact missing-instance type at original line1325

Original lines1325–1326; 142 bytes / SHA2565ee702f1c201eed3081aea15c8177896616408e9c625cff07b9013d54b08bddb after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:294:9: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 22. CompletedOperator exact missing-instance type at original line1329

Original lines1329–1330; 143 bytes / SHA256e52476763478abc0fd9e1ea16d4d9977c8e581d9836201d2e1ad0b205df754bc after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:295:11: failed to synthesize instance of type class
  Fact (1 ≤ 4)
```

## 23. CompletedOperator transported-symbol equality mismatch

Original lines1333–1347; 799 bytes / SHA25683709f21e4b539abf96f32a13522ccfd8d8c1abb47699cb6d3e3a9c56f848db8 after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:347:4: Type mismatch: After simplification, term
  stripJetOperator_transportedSymbol δ P.reference.planes Q 4 forward reverse M
 has type
  stripJetOperator δ Q 4 (forward.transportedSymbol reverse M) =
    forward.targetMap 4 ∘SL stripJetOperator δ P.reference.planes 4 M ∘SL reverse.sourceMap δ 4
but is expected to have type
  stripJetOperator δ Q 4 (forward.transportedSymbol reverse M) =
    forward.targetMap 4 ∘SL P.linearization ∘SL reverse.sourceMap δ 4

Note: The following definitions were not unfolded because their definition is not exposed:
  StripFibreMap.targetMap ↦ 32
  Real.instAdd ↦ 7
  BoundedContinuousFunction.toLpTop ↦ 10
  Lp.operatorMultiplication ↦ 170
  Real.instZero ↦ 2
```

## 24. CompletedOperator surjectivity equivalence mismatch

Original lines1348–1359; 564 bytes / SHA2565c84e095b9f198f7ad07aef8c7ba831e4a2e1d1e79748cbcfd1aec36d43070df after timestamp removal.

```text
error: JainFirst/Pairwise/NativePrescribedTransportCompletedOperator.lean:364:4: Type mismatch: After simplification, term
  h
 has type
  Surjective ⇑(stripJetOperator δ Q 4 N) ↔ Surjective ⇑(stripJetOperator δ P.reference.planes 4 M)
but is expected to have type
  Surjective ⇑(stripJetOperator δ Q 4 N) ↔ Surjective ⇑P.linearization

Note: The following definitions were not unfolded because their definition is not exposed:
  BoundedContinuousFunction.toLpTop ↦ 5
  Real.instAdd ↦ 7
  Lp.operatorMultiplication ↦ 126
  Real.instZero ↦ 2
```
