# Complete readable audit view: PUBLIC

Checked integration commit: `28ee962b4a0c28c12904d72dd20276d4ec85a9a6`.

Authenticated input ZIP SHA-256: `9a9127393b8e9742b67e7d78801c2e38a41ec9042d4ca1c565e131bae91bada2`.

This view preserves the complete emitted readable expressions for this inventory. The original ZIP retains the full raw expressions. Original-contract acceptance requires a separate mathematical review.

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.instFactLeENNRealOfNat_jainFirst

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
Fact (1 ≤ 4)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.inverse_centre_eq_of_known_zero

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {E : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E), D ∘SL Q = ContinuousLinearMap.id ℝ Y → ∀ {x : E}, x ∈ (↑Q).range → f x = 0 → Q (f 0) = -x - Q (JainFirst.StripGluing.remainder f D x)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.eq_of_zeros_mem_range_of_quadratic

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {E : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E), D ∘SL Q = ContinuousLinearMap.id ℝ Y → ∀ {A C ρ r : ℝ}, 0 ≤ A → 0 ≤ C → ‖Q‖ ≤ A → r ≤ ρ → 2 * A * C * r < 1 → (∀ u ∈ Metric.closedBall 0 ρ, ∀ v ∈ Metric.closedBall 0 ρ, ‖JainFirst.StripGluing.remainder f D u - JainFirst.StripGluing.remainder f D v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖) → ∀ {x y : E}, ‖x‖ ≤ r → ‖y‖ ≤ r → x ∈ (↑Q).range → y ∈ (↑Q).range → f x = 0 → f y = 0 → x = y
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.inverse_apply_derivative_of_mem_range

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {E : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E), D ∘SL Q = ContinuousLinearMap.id ℝ Y → ∀ {x : E}, x ∈ (↑Q).range → Q (D x) = x
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.exists_fixed_value_absorption

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {X H M Amb : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] {F : Type} [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} (A : JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients incl F) {inverseBound : ℝ}, 0 < inverseBound → ∃ ν > 0, ∀ (centre : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (S : JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) (Q : ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ S.planes 4)), fderiv ℝ S.sectionMap 0 ∘SL Q = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4) → ‖Q‖ ≤ inverseBound → ∀ y ∈ S.tube.region, y ∈ (↑Q).range → S.sectionMap y = 0 → ‖S.tube.fullBoundedValue y‖ ≤ ν → ‖y‖ ≤ 2 * ‖Q (S.sectionMap 0)‖
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.framed_section_remainder_le_value

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {X H M Amb : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] {F : Type} [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {A : JainFirst.Unconditional.ContinuationBreakingFrames.FixedCoefficients incl F} {centre : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} (S : JainFirst.Unconditional.ContinuationBreakingFrames.FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre) {r L : ℝ}, 0 ≤ L → (∀ q ∈ A.backgroundSet, ∀ x ∈ Metric.ball 0 r, ∀ y ∈ Metric.ball 0 r, ‖A.principal (q, x) - A.principal (q, y)‖ ≤ L * ‖x - y‖ ∧ ‖JainFirst.Analysis.fiberHadamardFactor A.zeroth (q, x) - JainFirst.Analysis.fiberHadamardFactor A.zeroth (q, y)‖ ≤ L * ‖x - y‖) → ∀ x ∈ S.tube.region, ‖S.tube.fullBoundedValue x‖ < r → ‖JainFirst.StripGluing.remainder S.sectionMap (fderiv ℝ S.sectionMap 0) x‖ ≤ 2 * L * ‖S.tube.fullBoundedValue x‖ * ‖x‖
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_le_two_inverse_centre_of_value_remainder

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {E : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E), D ∘SL Q = ContinuousLinearMap.id ℝ Y → ∀ {A κ ν : ℝ}, 0 ≤ A → ‖Q‖ ≤ A → ∀ {y : E}, y ∈ (↑Q).range → f y = 0 → ‖JainFirst.StripGluing.remainder f D y‖ ≤ κ * ν * ‖y‖ → 2 * A * κ * ν ≤ 1 → ‖y‖ ≤ 2 * ‖Q (f 0)‖
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_spatial_offset_remainder_le_value

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {X H M Z : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : NormedAddCommGroup Z] [inst_4 : NormedSpace ℝ Z] [inst_5 : ProperSpace Z] [inst_6 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_7 : MetricSpace M] [inst_8 : ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X} (T : JainFirst.NativeInterface.V2.SpatialStripTube I δ planes) (background : BoundedContinuousFunction (ℝ × ℝ) Z) (U : Set Z) (hU : IsOpen U) (G : Z × X → X →L[ℝ] X) (F : Z × X → X) (hG : ContDiffOn ℝ (↑⊤) G (U ×ˢ Metric.ball 0 T.radius)) (hF : ContDiffOn ℝ (↑⊤) F (U ×ˢ Metric.ball 0 T.radius)), background ∈ JainFirst.Analysis.boundedCompositionDomain U → ∀ (offset : ↥(JainFirst.NativeInterface.V2.StripLp 4)) {r L : ℝ}, 0 ≤ L → (∀ z ∈ JainFirst.Floer.openStrip, ∀ u ∈ Metric.ball 0 r, ∀ v ∈ Metric.ball 0 r, ‖G (background z, u) - G (background z, v)‖ ≤ L * ‖u - v‖ ∧ ‖JainFirst.Analysis.fiberHadamardFactor F (background z, u) - JainFirst.Analysis.fiberHadamardFactor F (background z, v)‖ ≤ L * ‖u - v‖) → ∀ x ∈ T.region, ‖T.fullBoundedValue x‖ < r → ‖JainFirst.StripGluing.remainder (T.spatialOffsetSection background U hU G F hG hF offset) (fderiv ℝ (T.spatialOffsetSection background U hU G F hG hF offset) 0) x‖ ≤ 2 * L * ‖T.fullBoundedValue x‖ * ‖x‖
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_inverse_centre_le_of_quadratic

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {E : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E), D ∘SL Q = ContinuousLinearMap.id ℝ Y → ∀ {A C ρ : ℝ}, 0 ≤ A → ‖Q‖ ≤ A → 0 ≤ ρ → (∀ u ∈ Metric.closedBall 0 ρ, ∀ v ∈ Metric.closedBall 0 ρ, ‖JainFirst.StripGluing.remainder f D u - JainFirst.StripGluing.remainder f D v‖ ≤ C * (‖u‖ + ‖v‖) * ‖u - v‖) → ∀ {x : E}, x ∈ Metric.closedBall 0 ρ → x ∈ (↑Q).range → f x = 0 → ‖Q (f 0)‖ ≤ ‖x‖ + A * C * ‖x‖ ^ 2
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_spatial_remainder_le_value

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {X H M Z : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : NormedAddCommGroup Z] [inst_4 : NormedSpace ℝ Z] [inst_5 : ProperSpace Z] [inst_6 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_7 : MetricSpace M] [inst_8 : ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X} (T : JainFirst.NativeInterface.V2.SpatialStripTube I δ planes) (background : BoundedContinuousFunction (ℝ × ℝ) Z) (U : Set Z) (hU : IsOpen U) (G : Z × X → X →L[ℝ] X) (F : Z × X → X) (hG : ContDiffOn ℝ (↑⊤) G (U ×ˢ Metric.ball 0 T.radius)) (hF : ContDiffOn ℝ (↑⊤) F (U ×ˢ Metric.ball 0 T.radius)), background ∈ JainFirst.Analysis.boundedCompositionDomain U → ∀ {r L : ℝ}, 0 ≤ L → (∀ z ∈ JainFirst.Floer.openStrip, ∀ u ∈ Metric.ball 0 r, ∀ v ∈ Metric.ball 0 r, ‖G (background z, u) - G (background z, v)‖ ≤ L * ‖u - v‖ ∧ ‖JainFirst.Analysis.fiberHadamardFactor F (background z, u) - JainFirst.Analysis.fiberHadamardFactor F (background z, v)‖ ≤ L * ‖u - v‖) → ∀ x ∈ T.region, ‖T.fullBoundedValue x‖ < r → ‖JainFirst.StripGluing.remainder (T.spatialSection background U hU G F hG hF) (T.spatialLinearization background U hU G F hG hF) x‖ ≤ 2 * L * ‖T.fullBoundedValue x‖ * ‖x‖
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.norm_inverse_centre_le_of_known_zero

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core. Kind: theorem.

````lean
∀ {E : Type u_1} {Y : Type u_2} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : NormedAddCommGroup Y] [inst_3 : NormedSpace ℝ Y] (f : E → Y) (D : E →L[ℝ] Y) (Q : Y →L[ℝ] E), D ∘SL Q = ContinuousLinearMap.id ℝ Y → ∀ {A : ℝ}, ‖Q‖ ≤ A → ∀ {x : E}, x ∈ (↑Q).range → f x = 0 → ‖Q (f 0)‖ ≤ ‖x‖ + A * ‖JainFirst.StripGluing.remainder f D x‖
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverse

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) → (R : ℝ) → (hR : self.threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans self.start_le hR)).planes 4)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.phase

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) → (R : ℝ) → (hR : self.threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans self.start_le hR)).planes 4) →L[ℝ] ℝ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.familyValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue), 0 ≤ δ → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.FamilyValueUniqueness T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.recOn

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → {motive : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → Sort u} → (t : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) → ((threshold : ℝ) → (start_le : T.start ≤ threshold) → (inverseBound : ℝ) → (inverseBound_pos : 0 < inverseBound) → (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) → (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) → (norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) → (inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) → (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) → (correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) → (normBound : ℝ → ℝ) → (normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)) → (correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R) → motive { threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le }) → motive t
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.derivative_comp_inverse

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ) (hR : self.threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans self.start_le hR)).sectionMap 0 ∘SL self.inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.exists_value_uniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T), 0 ≤ δ → ∃ ν > 0, ∃ N ≥ S.threshold, JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter S ν N
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections._sizeOf_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → {inst : NormedAddCommGroup X} → {inst_1 : NormedSpace ℝ X} → {inst_2 : ProperSpace X} → {inst_3 : TopologicalSpace H} → {I : ModelWithCorners ℝ X H} → {inst_4 : MetricSpace M} → {inst_5 : ChartedSpace H M} → {inst_6 : IsManifold I (↑⊤) M} → {inst_7 : NormedAddCommGroup Amb} → {inst_8 : NormedSpace ℝ Amb} → {inst_9 : NormedAddCommGroup F} → {inst_10 : NormedSpace ℝ F} → {inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))} → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → [SizeOf X] → [SizeOf H] → [SizeOf M] → [SizeOf Amb] → [SizeOf F] → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → ℕ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk.inj

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} {inst : NormedAddCommGroup X} {inst_1 : NormedSpace ℝ X} {inst_2 : ProperSpace X} {inst_3 : TopologicalSpace H} {I : ModelWithCorners ℝ X H} {inst_4 : MetricSpace M} {inst_5 : ChartedSpace H M} {inst_6 : IsManifold I (↑⊤) M} {inst_7 : NormedAddCommGroup Amb} {inst_8 : NormedSpace ℝ Amb} {inst_9 : NormedAddCommGroup F} {inst_10 : NormedSpace ℝ F} {inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))} {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} {threshold : ℝ} {start_le : T.start ≤ threshold} {inverseBound : ℝ} {inverseBound_pos : 0 < inverseBound} {phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ} {inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)} {derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)} {norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound} {inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker} {correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)} {correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range} {correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0} {normBound : ℝ → ℝ} {normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)} {correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R} {threshold_1 : ℝ} {start_le_1 : T.start ≤ threshold_1} {inverseBound_1 : ℝ} {inverseBound_pos_1 : 0 < inverseBound_1} {phase_1 : (R : ℝ) → (hR : threshold_1 ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le_1 hR)).planes 4) →L[ℝ] ℝ} {inverse_1 : (R : ℝ) → (hR : threshold_1 ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le_1 hR)).planes 4)} {derivative_comp_inverse_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le_1 hR)).sectionMap 0 ∘SL inverse_1 R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)} {norm_inverse_le_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), ‖inverse_1 R hR‖ ≤ inverseBound_1} {inverse_range_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), (↑(inverse_1 R hR)).range = (↑(phase_1 R hR)).ker} {correction_1 : (R : ℝ) → (hR : threshold_1 ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le_1 hR)).planes 4)} {correction_range_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), correction_1 R hR ∈ (↑(inverse_1 R hR)).range} {correction_zero_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), (T.frames R (LE.le.trans start_le_1 hR)).sectionMap (correction_1 R hR) = 0} {normBound_1 : ℝ → ℝ} {normBound_tendsto_1 : Filter.Tendsto normBound_1 Filter.atTop (nhds 0)} {correction_norm_le_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), ‖correction_1 R hR‖ ≤ normBound_1 R}, { threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le } = { threshold := threshold_1, start_le := start_le_1, inverseBound := inverseBound_1, inverseBound_pos := inverseBound_pos_1, phase := phase_1, inverse := inverse_1, derivative_comp_inverse := derivative_comp_inverse_1, norm_inverse_le := norm_inverse_le_1, inverse_range := inverse_range_1, correction := correction_1, correction_range := correction_range_1, correction_zero := correction_zero_1, normBound := normBound_1, normBound_tendsto := normBound_tendsto_1, correction_norm_le := correction_norm_le_1 } → threshold = threshold_1 ∧ inverseBound = inverseBound_1 ∧ phase ≍ phase_1 ∧ inverse ≍ inverse_1 ∧ correction ≍ correction_1 ∧ normBound = normBound_1
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_9

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], IsTopologicalAddGroup X
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_5

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], IsTopologicalAddGroup (X × X × X)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.normBound

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → ℝ → ℝ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_11

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], ContinuousAdd X
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.instFactLeENNRealOfNat_jainFirst_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
Fact (1 ≤ 4)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk._flat_ctor

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → (threshold : ℝ) → (start_le : T.start ≤ threshold) → (inverseBound : ℝ) → 0 < inverseBound → (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) → (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) → (∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) → (∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) → (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) → (∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) → (normBound : ℝ → ℝ) → Filter.Tendsto normBound Filter.atTop (nhds 0) → (∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R) → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk.sizeOf_spec

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} [inst_12 : SizeOf X] [inst_13 : SizeOf H] [inst_14 : SizeOf M] [inst_15 : SizeOf Amb] [inst_16 : SizeOf F] (threshold : ℝ) (start_le : T.start ≤ threshold) (inverseBound : ℝ) (inverseBound_pos : 0 < inverseBound) (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) (derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) (norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) (inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) (correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) (correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) (normBound : ℝ → ℝ) (normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)) (correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R), sizeOf { threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le } = 1 + sizeOf threshold + sizeOf start_le + sizeOf inverseBound + sizeOf inverseBound_pos
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.noConfusion

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{P : Sort u} → {X H M Amb F : Type} → {inst : NormedAddCommGroup X} → {inst_1 : NormedSpace ℝ X} → {inst_2 : ProperSpace X} → {inst_3 : TopologicalSpace H} → {I : ModelWithCorners ℝ X H} → {inst_4 : MetricSpace M} → {inst_5 : ChartedSpace H M} → {inst_6 : IsManifold I (↑⊤) M} → {inst_7 : NormedAddCommGroup Amb} → {inst_8 : NormedSpace ℝ Amb} → {inst_9 : NormedAddCommGroup F} → {inst_10 : NormedSpace ℝ F} → {inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))} → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → {t : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T} → {X' H' M' Amb' F' : Type} → {inst' : NormedAddCommGroup X'} → {inst'_1 : NormedSpace ℝ X'} → {inst'_2 : ProperSpace X'} → {inst'_3 : TopologicalSpace H'} → {I' : ModelWithCorners ℝ X' H'} → {inst'_4 : MetricSpace M'} → {inst'_5 : ChartedSpace H' M'} → {inst'_6 : IsManifold I' (↑⊤) M'} → {inst'_7 : NormedAddCommGroup Amb'} → {inst'_8 : NormedSpace ℝ Amb'} → {inst'_9 : NormedAddCommGroup F'} → {inst'_10 : NormedSpace ℝ F'} → {inst'_11 : ProperSpace (F' × (ℝ × ℝ →L[ℝ] F'))} → {incl' : TauCeti.SmoothEmbedding I' (modelWithCornersSelf ℝ Amb') (↑⊤) M' Amb'} → {form' : TauCeti.SmoothTwoForm I' M'} → {K' : JainFirst.Floer.ContinuationData form'} → {δ' : ℝ} → {lower' upper' : JainFirst.Floer.ChordInterval → Set M'} → {lowerBrane' upperBrane' : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I' M'} → {input' output' : C(JainFirst.Floer.ChordInterval, M')} → {preglue' : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M')} → {T' : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl' F' K' δ' lower' upper' lowerBrane' upperBrane' input' output' preglue'} → {t' : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T'} → X = X' → H = H' → M = M' → Amb = Amb' → F = F' → inst ≍ inst' → inst_1 ≍ inst'_1 → inst_2 ≍ inst'_2 → inst_3 ≍ inst'_3 → I ≍ I' → inst_4 ≍ inst'_4 → inst_5 ≍ inst'_5 → inst_6 ≍ inst'_6 → inst_7 ≍ inst'_7 → inst_8 ≍ inst'_8 → inst_9 ≍ inst'_9 → inst_10 ≍ inst'_10 → inst_11 ≍ inst'_11 → incl ≍ incl' → form ≍ form' → K ≍ K' → δ = δ' → lower ≍ lower' → upper ≍ upper' → lowerBrane ≍ lowerBrane' → upperBrane ≍ upperBrane' → input ≍ input' → output ≍ output' → preglue ≍ preglue' → T ≍ T' → t ≍ t' → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.noConfusionType P t t'
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.noConfusionType

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
Sort u → {X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → {X' H' M' Amb' F' : Type} → [inst' : NormedAddCommGroup X'] → [inst'_1 : NormedSpace ℝ X'] → [inst'_2 : ProperSpace X'] → [inst'_3 : TopologicalSpace H'] → {I' : ModelWithCorners ℝ X' H'} → [inst'_4 : MetricSpace M'] → [inst'_5 : ChartedSpace H' M'] → [inst'_6 : IsManifold I' (↑⊤) M'] → [inst'_7 : NormedAddCommGroup Amb'] → [inst'_8 : NormedSpace ℝ Amb'] → [inst'_9 : NormedAddCommGroup F'] → [inst'_10 : NormedSpace ℝ F'] → [inst'_11 : ProperSpace (F' × (ℝ × ℝ →L[ℝ] F'))] → {incl' : TauCeti.SmoothEmbedding I' (modelWithCornersSelf ℝ Amb') (↑⊤) M' Amb'} → {form' : TauCeti.SmoothTwoForm I' M'} → {K' : JainFirst.Floer.ContinuationData form'} → {δ' : ℝ} → {lower' upper' : JainFirst.Floer.ChordInterval → Set M'} → {lowerBrane' upperBrane' : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I' M'} → {input' output' : C(JainFirst.Floer.ChordInterval, M')} → {preglue' : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M')} → {T' : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl' F' K' δ' lower' upper' lowerBrane' upperBrane' input' output' preglue'} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T' → Sort u
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → ℝ → ℝ → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_range

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ) (hR : self.threshold ≤ R), self.correction R hR ∈ (↑(self.inverse R hR)).range
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverse_range

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ) (hR : self.threshold ≤ R), (↑(self.inverse R hR)).range = (↑(self.phase R hR)).ker
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_8

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ), S.threshold ≤ R → T.start ≤ R
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) → (R : ℝ) → (hR : self.threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans self.start_le hR)).planes 4)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.casesOn

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → {motive : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → Sort u} → (t : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) → ((threshold : ℝ) → (start_le : T.start ≤ threshold) → (inverseBound : ℝ) → (inverseBound_pos : 0 < inverseBound) → (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) → (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) → (norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) → (inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) → (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) → (correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) → (normBound : ℝ → ℝ) → (normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)) → (correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R) → motive { threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le }) → motive t
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_zero

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ) (hR : self.threshold ≤ R), (T.frames R (LE.le.trans self.start_le hR)).sectionMap (self.correction R hR) = 0
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverseBound_pos

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T), 0 < self.inverseBound
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.ctorIdx

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → {inst : NormedAddCommGroup X} → {inst_1 : NormedSpace ℝ X} → {inst_2 : ProperSpace X} → {inst_3 : TopologicalSpace H} → {I : ModelWithCorners ℝ X H} → {inst_4 : MetricSpace M} → {inst_5 : ChartedSpace H M} → {inst_6 : IsManifold I (↑⊤) M} → {inst_7 : NormedAddCommGroup Amb} → {inst_8 : NormedSpace ℝ Amb} → {inst_9 : NormedAddCommGroup F} → {inst_10 : NormedSpace ℝ F} → {inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))} → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → ℕ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.FamilyValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.normBound_tendsto

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T), Filter.Tendsto self.normBound Filter.atTop (nhds 0)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.start_le

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T), T.start ≤ self.threshold
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.rec

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: recursor.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → {motive : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → Sort u} → ((threshold : ℝ) → (start_le : T.start ≤ threshold) → (inverseBound : ℝ) → (inverseBound_pos : 0 < inverseBound) → (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) → (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) → (norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) → (inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) → (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) → (correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) → (normBound : ℝ → ℝ) → (normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)) → (correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R) → motive { threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le }) → (t : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) → motive t
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_12

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X], IsBoundedSMul ℝ X
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_norm_le

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ) (hR : self.threshold ≤ R), ‖self.correction R hR‖ ≤ self.normBound R
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections._sizeOf_inst

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → {inst : NormedAddCommGroup X} → {inst_1 : NormedSpace ℝ X} → {inst_2 : ProperSpace X} → {inst_3 : TopologicalSpace H} → {I : ModelWithCorners ℝ X H} → {inst_4 : MetricSpace M} → {inst_5 : ChartedSpace H M} → {inst_6 : IsManifold I (↑⊤) M} → {inst_7 : NormedAddCommGroup Amb} → {inst_8 : NormedSpace ℝ Amb} → {inst_9 : NormedAddCommGroup F} → {inst_10 : NormedSpace ℝ F} → {inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))} → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) → [SizeOf X] → [SizeOf H] → [SizeOf M] → [SizeOf Amb] → [SizeOf F] → SizeOf (JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_3

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
(3 + 1).AtLeastTwo
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_6

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], AddSubmonoidClass (AddSubgroup (ℝ × ℝ →ₘ[MeasureTheory.volume.restrict JainFirst.Floer.openStrip] X × X × X)) (ℝ × ℝ →ₘ[MeasureTheory.volume.restrict JainFirst.Floer.openStrip] X × X × X)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_4

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], ContinuousAdd (X × X × X)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
RingHomIsometric (RingHom.id ℝ)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_7

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X], IsBoundedSMul ℝ (X × X × X)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter.mono

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} {S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T} {ν N ν' N' : ℝ}, JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter S ν N → ν' ≤ ν → N ≤ N' → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter S ν' N'
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: constructor.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → (threshold : ℝ) → (start_le : T.start ≤ threshold) → (inverseBound : ℝ) → 0 < inverseBound → (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) → (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) → (∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) → (∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) → (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) → (∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) → (∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) → (normBound : ℝ → ℝ) → Filter.Tendsto normBound Filter.atTop (nhds 0) → (∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R) → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.norm_inverse_le

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) (R : ℝ) (hR : self.threshold ≤ R), ‖self.inverse R hR‖ ≤ self.inverseBound
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_10

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], BoundedAdd X
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk.noConfusion

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → {inst : NormedAddCommGroup X} → {inst_1 : NormedSpace ℝ X} → {inst_2 : ProperSpace X} → {inst_3 : TopologicalSpace H} → {I : ModelWithCorners ℝ X H} → {inst_4 : MetricSpace M} → {inst_5 : ChartedSpace H M} → {inst_6 : IsManifold I (↑⊤) M} → {inst_7 : NormedAddCommGroup Amb} → {inst_8 : NormedSpace ℝ Amb} → {inst_9 : NormedAddCommGroup F} → {inst_10 : NormedSpace ℝ F} → {inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))} → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → {P : Sort u} → {threshold : ℝ} → {start_le : T.start ≤ threshold} → {inverseBound : ℝ} → {inverseBound_pos : 0 < inverseBound} → {phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ} → {inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)} → {derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)} → {norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound} → {inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker} → {correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)} → {correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range} → {correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0} → {normBound : ℝ → ℝ} → {normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)} → {correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R} → {threshold' : ℝ} → {start_le' : T.start ≤ threshold'} → {inverseBound' : ℝ} → {inverseBound_pos' : 0 < inverseBound'} → {phase' : (R : ℝ) → (hR : threshold' ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le' hR)).planes 4) →L[ℝ] ℝ} → {inverse' : (R : ℝ) → (hR : threshold' ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le' hR)).planes 4)} → {derivative_comp_inverse' : ∀ (R : ℝ) (hR : threshold' ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le' hR)).sectionMap 0 ∘SL inverse' R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)} → {norm_inverse_le' : ∀ (R : ℝ) (hR : threshold' ≤ R), ‖inverse' R hR‖ ≤ inverseBound'} → {inverse_range' : ∀ (R : ℝ) (hR : threshold' ≤ R), (↑(inverse' R hR)).range = (↑(phase' R hR)).ker} → {correction' : (R : ℝ) → (hR : threshold' ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le' hR)).planes 4)} → {correction_range' : ∀ (R : ℝ) (hR : threshold' ≤ R), correction' R hR ∈ (↑(inverse' R hR)).range} → {correction_zero' : ∀ (R : ℝ) (hR : threshold' ≤ R), (T.frames R (LE.le.trans start_le' hR)).sectionMap (correction' R hR) = 0} → {normBound' : ℝ → ℝ} → {normBound_tendsto' : Filter.Tendsto normBound' Filter.atTop (nhds 0)} → {correction_norm_le' : ∀ (R : ℝ) (hR : threshold' ≤ R), ‖correction' R hR‖ ≤ normBound' R} → { threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le } = { threshold := threshold', start_le := start_le', inverseBound := inverseBound', inverseBound_pos := inverseBound_pos', phase := phase', inverse := inverse', derivative_comp_inverse := derivative_comp_inverse', norm_inverse_le := norm_inverse_le', inverse_range := inverse_range', correction := correction', correction_range := correction_range', correction_zero := correction_zero', normBound := normBound', normBound_tendsto := normBound_tendsto', correction_norm_le := correction_norm_le' } → (threshold = threshold' → inverseBound = inverseBound' → phase ≍ phase' → inverse ≍ inverse' → correction ≍ correction' → normBound = normBound' → P) → P
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: inductive.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue → Type
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.ValueUniqueAfter._proof_2

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X : Type} [inst : NormedAddCommGroup X], IsTopologicalAddGroup (X × X × X)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverseBound

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → ℝ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.threshold

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: definition.

````lean
{X H M Amb F : Type} → [inst : NormedAddCommGroup X] → [inst_1 : NormedSpace ℝ X] → [inst_2 : ProperSpace X] → [inst_3 : TopologicalSpace H] → {I : ModelWithCorners ℝ X H} → [inst_4 : MetricSpace M] → [inst_5 : ChartedSpace H M] → [inst_6 : IsManifold I (↑⊤) M] → [inst_7 : NormedAddCommGroup Amb] → [inst_8 : NormedSpace ℝ Amb] → [inst_9 : NormedAddCommGroup F] → [inst_10 : NormedSpace ℝ F] → [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] → {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} → {form : TauCeti.SmoothTwoForm I M} → {K : JainFirst.Floer.ContinuationData form} → {δ : ℝ} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} → {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T → ℝ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.exists_common_constants

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {ι : Type u_1} [Finite ι] (threshold : ι → ℝ) (P : ι → ℝ → ℝ → Prop), (∀ (i : ι) (ν N ν' N' : ℝ), ν' ≤ ν → N ≤ N' → P i ν N → P i ν' N') → (∀ (i : ι), ∃ ν > 0, ∃ N ≥ threshold i, P i ν N) → ∃ ν > 0, ∃ (N : ℝ), ∀ (i : ι), threshold i ≤ N ∧ P i ν N
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.mk.injEq

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
∀ {X H M Amb F : Type} [inst : NormedAddCommGroup X] [inst_1 : NormedSpace ℝ X] [inst_2 : ProperSpace X] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ X H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] [inst_7 : NormedAddCommGroup Amb] [inst_8 : NormedSpace ℝ Amb] [inst_9 : NormedAddCommGroup F] [inst_10 : NormedSpace ℝ F] [inst_11 : ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] {incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb} {form : TauCeti.SmoothTwoForm I M} {K : JainFirst.Floer.ContinuationData form} {δ : ℝ} {lower upper : JainFirst.Floer.ChordInterval → Set M} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M} {input output : C(JainFirst.Floer.ChordInterval, M)} {preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue} (threshold : ℝ) (start_le : T.start ≤ threshold) (inverseBound : ℝ) (inverseBound_pos : 0 < inverseBound) (phase : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4) →L[ℝ] ℝ) (inverse : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) (derivative_comp_inverse : ∀ (R : ℝ) (hR : threshold ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le hR)).sectionMap 0 ∘SL inverse R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) (norm_inverse_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖inverse R hR‖ ≤ inverseBound) (inverse_range : ∀ (R : ℝ) (hR : threshold ≤ R), (↑(inverse R hR)).range = (↑(phase R hR)).ker) (correction : (R : ℝ) → (hR : threshold ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le hR)).planes 4)) (correction_range : ∀ (R : ℝ) (hR : threshold ≤ R), correction R hR ∈ (↑(inverse R hR)).range) (correction_zero : ∀ (R : ℝ) (hR : threshold ≤ R), (T.frames R (LE.le.trans start_le hR)).sectionMap (correction R hR) = 0) (normBound : ℝ → ℝ) (normBound_tendsto : Filter.Tendsto normBound Filter.atTop (nhds 0)) (correction_norm_le : ∀ (R : ℝ) (hR : threshold ≤ R), ‖correction R hR‖ ≤ normBound R) (threshold_1 : ℝ) (start_le_1 : T.start ≤ threshold_1) (inverseBound_1 : ℝ) (inverseBound_pos_1 : 0 < inverseBound_1) (phase_1 : (R : ℝ) → (hR : threshold_1 ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le_1 hR)).planes 4) →L[ℝ] ℝ) (inverse_1 : (R : ℝ) → (hR : threshold_1 ≤ R) → ↥(JainFirst.NativeInterface.V2.StripLp 4) →L[ℝ] ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le_1 hR)).planes 4)) (derivative_comp_inverse_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), fderiv ℝ (T.frames R (LE.le.trans start_le_1 hR)).sectionMap 0 ∘SL inverse_1 R hR = ContinuousLinearMap.id ℝ ↥(JainFirst.NativeInterface.V2.StripLp 4)) (norm_inverse_le_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), ‖inverse_1 R hR‖ ≤ inverseBound_1) (inverse_range_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), (↑(inverse_1 R hR)).range = (↑(phase_1 R hR)).ker) (correction_1 : (R : ℝ) → (hR : threshold_1 ≤ R) → ↥(JainFirst.NativeInterface.V2.StripW1p δ (T.frames R (LE.le.trans start_le_1 hR)).planes 4)) (correction_range_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), correction_1 R hR ∈ (↑(inverse_1 R hR)).range) (correction_zero_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), (T.frames R (LE.le.trans start_le_1 hR)).sectionMap (correction_1 R hR) = 0) (normBound_1 : ℝ → ℝ) (normBound_tendsto_1 : Filter.Tendsto normBound_1 Filter.atTop (nhds 0)) (correction_norm_le_1 : ∀ (R : ℝ) (hR : threshold_1 ≤ R), ‖correction_1 R hR‖ ≤ normBound_1 R), ({ threshold := threshold, start_le := start_le, inverseBound := inverseBound, inverseBound_pos := inverseBound_pos, phase := phase, inverse := inverse, derivative_comp_inverse := derivative_comp_inverse, norm_inverse_le := norm_inverse_le, inverse_range := inverse_range, correction := correction, correction_range := correction_range, correction_zero := correction_zero, normBound := normBound, normBound_tendsto := normBound_tendsto, correction_norm_le := correction_norm_le } = { threshold := threshold_1, start_le := start_le_1, inverseBound := inverseBound_1, inverseBound_pos := inverseBound_pos_1, phase := phase_1, inverse := inverse_1, derivative_comp_inverse := derivative_comp_inverse_1, norm_inverse_le := norm_inverse_le_1, inverse_range := inverse_range_1, correction := correction_1, correction_range := correction_range_1, correction_zero := correction_zero_1, normBound := normBound_1, normBound_tendsto := normBound_tendsto_1, correction_norm_le := correction_norm_le_1 }) = (threshold = threshold_1 ∧ inverseBound = inverseBound_1 ∧ phase ≍ phase_1 ∧ inverse ≍ inverse_1 ∧ correction ≍ correction_1 ∧ normBound = normBound_1)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compact_value_unique_mono

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D] {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} {K : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} {δ : ℝ} {Pm Pp : JainFirst.Floer.StripData form} {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} {Wm Wp : Type} [inst_1 : NormedAddCommGroup Wm] [inst_2 : NormedSpace ℝ Wm] [inst_3 : NormedAddCommGroup Wp] [inst_4 : NormedSpace ℝ Wp] {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt T b) {ν N ν' N' : ℝ}, JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactValueUniqueAfter T b S ν N → ν' ≤ ν → N ≤ N' → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactValueUniqueAfter T b S ν' N'
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compact_exists_value_uniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D] {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} {K : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} {δ : ℝ} {Pm Pp : JainFirst.Floer.StripData form} {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} {Wm Wp : Type} [inst_1 : NormedAddCommGroup Wm] [inst_2 : NormedSpace ℝ Wm] [inst_3 : NormedAddCommGroup Wp] [inst_4 : NormedSpace ℝ Wp] {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt T b), 0 ≤ δ → ∃ ν > 0, ∃ N ≥ JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactCorrectionThreshold T b S, JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactValueUniqueAfter T b S ν N
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingValueUniqueAfter

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {rW : ℝ} → {hrW : 0 < rW} → {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} → {forward : Bool} → {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt T b → ℝ → ℝ → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt._proof_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D], IsManifold (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (↑⊤) ((ℂ × ↑JainFirst.UnitSphere × ↑JainFirst.UnitSphere) × (D → ↑JainFirst.UnitSphere))
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt.match_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} → (motive : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p → Sort u_1) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → ((input : C(JainFirst.Floer.ChordInterval, D → ↑JainFirst.UnitSphere)) → (x y : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → (w : JainFirst.Floer.ContinuationStrip K lower upper input ↑x) → (u : JainFirst.Floer.Strip Pm x y) → motive (Sum.inl ⟨input, ⟨x, ⟨y, (w, u)⟩⟩⟩)) → ((output : C(JainFirst.Floer.ChordInterval, D → ↑JainFirst.UnitSphere)) → (x y : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → (w : JainFirst.Floer.ContinuationStrip K lower upper (↑x) output) → (u : JainFirst.Floer.Strip Pp y x) → motive (Sum.inr ⟨output, ⟨x, ⟨y, (w, u)⟩⟩⟩)) → motive b
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt._proof_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D], IsManifold (ModelWithCorners.pi fun (x : D) => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) (↑⊤) (D → ↑JainFirst.UnitSphere)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingCorrectionThreshold.match_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → (motive : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p → Sort u_1) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → ((fst : C(JainFirst.Floer.ChordInterval, JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))) → (fst_1 fst_2 : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → (fst_3 : JainFirst.Floer.ContinuationStrip K lower upper fst ↑fst_1) → (snd : JainFirst.Floer.Strip Pm fst_1 fst_2) → motive (Sum.inl ⟨fst, ⟨fst_1, ⟨fst_2, (fst_3, snd)⟩⟩⟩)) → ((fst : C(JainFirst.Floer.ChordInterval, JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))) → (fst_1 fst_2 : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → (fst_3 : JainFirst.Floer.ContinuationStrip K lower upper (↑fst_1) fst) → (snd : JainFirst.Floer.Strip Pp fst_2 fst_1) → motive (Sum.inr ⟨fst, ⟨fst_1, ⟨fst_2, (fst_3, snd)⟩⟩⟩)) → motive b
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.moving_exists_value_uniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D] {rW : ℝ} {hrW : 0 < rW} {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} {forward : Bool} {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {K : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {δ : ℝ} {Pm Pp : JainFirst.Floer.StripData form} {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {Wm Wp : Type} [inst_1 : NormedAddCommGroup Wm] [inst_2 : NormedSpace ℝ Wm] [inst_3 : NormedAddCommGroup Wp] [inst_4 : NormedSpace ℝ Wp] {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt T b), 0 ≤ δ → ∃ ν > 0, ∃ N ≥ JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingCorrectionThreshold T b S, JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingValueUniqueAfter T b S ν N
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {rW : ℝ} → {hrW : 0 < rW} → {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} → {forward : Bool} → {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp → JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p → Type
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactFiniteValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D] {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} {K : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} {δ : ℝ} {Pm Pp : JainFirst.Floer.StripData form} {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} {Wm Wp : Type} [inst_1 : NormedAddCommGroup Wm] [inst_2 : NormedSpace ℝ Wm] [inst_3 : NormedAddCommGroup Wp] [inst_4 : NormedSpace ℝ Wp] {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp), 0 ≤ δ → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactFiniteValueUniqueness T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt._proof_4

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type}, SMulCommClass ℝ ℝ (D → JainFirst.Vec3)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactCorrectionThreshold.match_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} → (motive : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p → Sort u_1) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → ((fst : C(JainFirst.Floer.ChordInterval, D → ↑JainFirst.UnitSphere)) → (fst_1 fst_2 : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → (fst_3 : JainFirst.Floer.ContinuationStrip K lower upper fst ↑fst_1) → (snd : JainFirst.Floer.Strip Pm fst_1 fst_2) → motive (Sum.inl ⟨fst, ⟨fst_1, ⟨fst_2, (fst_3, snd)⟩⟩⟩)) → ((fst : C(JainFirst.Floer.ChordInterval, D → ↑JainFirst.UnitSphere)) → (fst_1 fst_2 : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → (fst_3 : JainFirst.Floer.ContinuationStrip K lower upper (↑fst_1) fst) → (snd : JainFirst.Floer.Strip Pp fst_2 fst_1) → motive (Sum.inr ⟨fst, ⟨fst_1, ⟨fst_2, (fst_3, snd)⟩⟩⟩)) → motive b
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt.match_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → (motive : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p → Sort u_1) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → ((input : C(JainFirst.Floer.ChordInterval, JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))) → (x y : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → (w : JainFirst.Floer.ContinuationStrip K lower upper input ↑x) → (u : JainFirst.Floer.Strip Pm x y) → motive (Sum.inl ⟨input, ⟨x, ⟨y, (w, u)⟩⟩⟩)) → ((output : C(JainFirst.Floer.ChordInterval, JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))) → (x y : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → (w : JainFirst.Floer.ContinuationStrip K lower upper (↑x) output) → (u : JainFirst.Floer.Strip Pp y x) → motive (Sum.inr ⟨output, ⟨x, ⟨y, (w, u)⟩⟩⟩)) → motive b
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt._proof_2

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D], ProperSpace (D → EuclideanSpace ℝ (Fin 2))
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactValueUniqueAfter

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt T b → ℝ → ℝ → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingCorrectionThreshold

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {rW : ℝ} → {hrW : 0 < rW} → {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} → {forward : Bool} → {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt T b → ℝ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt._proof_2

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D], ProperSpace ((ℂ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) × (D → EuclideanSpace ℝ (Fin 2)))
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactFiniteValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp → JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p → Type
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.moving_value_unique_mono

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D] {rW : ℝ} {hrW : 0 < rW} {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} {forward : Bool} {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {K : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {δ : ℝ} {Pm Pp : JainFirst.Floer.StripData form} {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {Wm Wp : Type} [inst_1 : NormedAddCommGroup Wm] [inst_2 : NormedSpace ℝ Wm] [inst_3 : NormedAddCommGroup Wp] [inst_4 : NormedSpace ℝ Wp] {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) (S : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingSuppliedAt T b) {ν N ν' N' : ℝ}, JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingValueUniqueAfter T b S ν N → ν' ≤ ν → N ≤ N' → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingValueUniqueAfter T b S ν' N'
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingFiniteValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {rW : ℝ} → {hrW : 0 < rW} → {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} → {forward : Bool} → {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.compactCorrectionThreshold

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: definition.

````lean
{D : Type} → [inst : Fintype D] → {form : TauCeti.SmoothTwoForm (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {K : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set (D → ↑JainFirst.UnitSphere)} → {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (JainFirst.Floer.sphereProductModel D) (D → ↑JainFirst.UnitSphere)} → {δ : ℝ} → {Pm Pp : JainFirst.Floer.StripData form} → {L₀m L₁m L₀p L₁p : Set (D → ↑JainFirst.UnitSphere)} → {Wm Wp : Type} → [inst_1 : NormedAddCommGroup Wm] → [inst_2 : NormedSpace ℝ Wm] → [inst_3 : NormedAddCommGroup Wp] → [inst_4 : NormedSpace ℝ Wp] → {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} → {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} → (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp) → (b : JainFirst.Unconditional.ContinuationBreakingNonlinear.BreakingIndex K lower upper Pm Pp L₀m L₁m L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt T b → ℝ
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.movingFiniteValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
∀ {D : Type} [inst : Fintype D] {rW : ℝ} {hrW : 0 < rW} {W : JainFirst.Pairwise.NativeCylindricalTestWindow hrW} {forward : Bool} {form : TauCeti.SmoothTwoForm (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {K : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData (((modelWithCornersSelf ℝ ℂ).prod ((modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))))).prod (JainFirst.Floer.sphereProductModel D)) (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {δ : ℝ} {Pm Pp : JainFirst.Floer.StripData form} {L₀m L₁m L₀p L₁p : Set (JainFirst.Pairwise.CobordismFixedBoundaryAmbient (D → ↑JainFirst.UnitSphere))} {Wm Wp : Type} [inst_1 : NormedAddCommGroup Wm] [inst_2 : NormedSpace ℝ Wm] [inst_3 : NormedAddCommGroup Wp] [inst_4 : NormedSpace ℝ Wp] {Cm : (x : JainFirst.Floer.HamiltonianChord Pm L₀m L₁m) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pm L₀m L₁m (↑x) Wm} {Cp : (x : JainFirst.Floer.HamiltonianChord Pp L₀p L₁p) → JainFirst.Unconditional.ContinuationBreakingPreglue.ChordFlowCoordinates Pp L₀p L₁p (↑x) Wp} (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp L₀m L₁m L₀p L₁p Cm Cp), 0 ≤ δ → JainFirst.Unconditional.ContinuationBreakingValueUniqueness.MovingFiniteValueUniqueness T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.CompactSuppliedAt._proof_3

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Classes. Kind: theorem.

````lean
RingHomIsometric (RingHom.id ℝ)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness._proof_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {E : Type} [Fintype E], Finite (JainFirst.Dart E)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.paperValueUniqueness_of_nonnegative

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] {G : JainFirst.Graph V E} {φ : (v : V) → Fin 3 ≃ G.Incident v} {edge : E} {R : ℝ} {hR : 0 < R} [inst_3 : Fact (R < 1 / 8)] {a : JainFirst.Dart E → JainFirst.Vec3} {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)} {Q : JainFirst.Unconditional.CylindricalEndData.EndFamily (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a U} (hQ : JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR a U Q) (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) (ordinaryAxes : JainFirst.Dart E → JainFirst.Vec3) {ε : ℝ} (F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : ↥JainFirst.Analysis.HilbertParameters) {δ : ℝ}, 0 ≤ δ → ∀ (problem : JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation hQ W ordinaryAxes F aL) (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames hQ W ordinaryAxes F aL δ problem), JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness hQ W ordinaryAxes F aL δ problem T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness._proof_3

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {E : Type} [inst : Fintype E], (JainFirst.Floer.sphereProductForm (JainFirst.Dart E)).Compatible (JainFirst.Floer.V4.potentialProductStructure (JainFirst.Dart E))
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: definition.

````lean
{V E : Type} → [inst : Fintype V] → [inst_1 : Fintype E] → [inst_2 : DecidableEq E] → {G : JainFirst.Graph V E} → {φ : (v : V) → Fin 3 ≃ G.Incident v} → {edge : E} → {R : ℝ} → {hR : 0 < R} → [inst_3 : Fact (R < 1 / 8)] → {a : JainFirst.Dart E → JainFirst.Vec3} → {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)} → {Q : JainFirst.Unconditional.CylindricalEndData.EndFamily (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a U} → (hQ : JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR a U Q) → (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) → (ordinaryAxes : JainFirst.Dart E → JainFirst.Vec3) → {ε : ℝ} → (F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε) → (aL : ↥JainFirst.Analysis.HilbertParameters) → (δ : ℝ) → (problem : JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation hQ W ordinaryAxes F aL) → JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames hQ W ordinaryAxes F aL δ problem → Prop
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness.match_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: definition.

````lean
{V E : Type} → [inst : Fintype V] → [inst_1 : Fintype E] → [inst_2 : DecidableEq E] → {G : JainFirst.Graph V E} → {φ : (v : V) → Fin 3 ≃ G.Incident v} → {edge : E} → {R : ℝ} → {hR : 0 < R} → [inst_3 : Fact (R < 1 / 8)] → {a : JainFirst.Dart E → JainFirst.Vec3} → {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)} → {Q : JainFirst.Unconditional.CylindricalEndData.EndFamily (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a U} → (hQ : JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR a U Q) → (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) → (ordinaryAxes : JainFirst.Dart E → JainFirst.Vec3) → {ε : ℝ} → (F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε) → (aL : ↥JainFirst.Analysis.HilbertParameters) → (motive : JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation hQ W ordinaryAxes F aL → Sort u_1) → (problem : JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation hQ W ordinaryAxes F aL) → ((Pminus Pplus : JainFirst.Unconditional.OrdinaryStage.OrdinaryStageFamily G φ ordinaryAxes F aL) → (s : Finset E) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (Pminus.data s) (Pplus.data s)) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.ordinary Pminus Pplus s K)) → ((i : Finset E × Bool) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a i) (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a i)) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.compactPhysical i K)) → ((i : Finset E × Bool) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a i) (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a i)) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.compactFinal i K)) → ((P : JainFirst.Unconditional.OrdinaryStage.OrdinaryStageFamily G φ ordinaryAxes F aL) → (s : Finset E) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (P.data s) (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a (s, false))) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.ordinaryToIncoming P s K)) → ((P : JainFirst.Unconditional.OrdinaryStage.OrdinaryStageFamily G φ ordinaryAxes F aL) → (s : Finset E) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a (s, false)) (P.data s)) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.incomingToOrdinary P s K)) → ((pminus pplus : ↥JainFirst.Analysis.HilbertParameters) → (i : Finset E × Bool) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (Q.data pminus i) (Q.data pplus i)) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.selectedCompact pminus pplus i K)) → ((P : JainFirst.Unconditional.OrdinaryStage.OrdinaryStageFamily G φ ordinaryAxes F aL) → (s : Finset E) → (p : ↥JainFirst.Analysis.HilbertParameters) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (P.data s) (Q.data p (s, false))) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.ordinaryToSelectedIncoming P s p K)) → ((P : JainFirst.Unconditional.OrdinaryStage.OrdinaryStageFamily G φ ordinaryAxes F aL) → (s : Finset E) → (p : ↥JainFirst.Analysis.HilbertParameters) → (K : JainFirst.Unconditional.ContinuationData.CompactContinuationFamily (Q.data p (s, false)) (P.data s)) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.selectedIncomingToOrdinary P s p K)) → ((s : Finset E) → (he : edge ∉ s) → (p b : ↥JainFirst.Analysis.HilbertParameters) → (forward : Bool) → (K : JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family G φ edge (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR (JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow W) s a (JainFirst.Unconditional.CylindricalAlignedMembers.retainedData hQ W p s b) forward) → motive (JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation.selectedMoving s he p b forward K)) → motive problem
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.valueUniquenessPaperTraceManifold

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {R : ℝ} {hR : 0 < R} [inst : Fact (R < 1 / 8)], IsManifold (modelWithCornersSelf ℝ ((ℝ × ℝ) × ℝ)) ↑⊤ ↑(JainFirst.Pairwise.GraphTrace.cylindricalTrace hR)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.valueUniquenessPaperTraceAtlas

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: definition.

````lean
{R : ℝ} → {hR : 0 < R} → [Fact (R < 1 / 8)] → ChartedSpace ((ℝ × ℝ) × ℝ) ↑(JainFirst.Pairwise.GraphTrace.cylindricalTrace hR)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness._proof_2

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {E : Type} [inst : Fintype E], IsManifold (ModelWithCorners.pi fun (x : JainFirst.Dart E) => modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) (↑⊤) (JainFirst.Dart E → ↑JainFirst.UnitSphere)
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.paperValueUniqueness

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {V E : Type} [inst : Fintype V] [inst_1 : Fintype E] [inst_2 : DecidableEq E] {G : JainFirst.Graph V E} {φ : (v : V) → Fin 3 ≃ G.Incident v} {edge : E} {R : ℝ} {hR : 0 < R} [inst_3 : Fact (R < 1 / 8)] {a : JainFirst.Dart E → JainFirst.Vec3} {U : Set (JainFirst.Dart E → ↑JainFirst.UnitSphere)} {Q : JainFirst.Unconditional.CylindricalEndData.EndFamily (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) a U} (hQ : JainFirst.Unconditional.CylindricalEndData.EndMembers G φ edge (JainFirst.Native.Slice.Block.productStructure_compatible (JainFirst.Dart E)) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper hR edge) (JainFirst.Unconditional.CylindricalEndData.Boundary.manuscriptUpper_compatible hR edge) hR a U Q) (W : JainFirst.Pairwise.NativeCylindricalTestWindow hR) (ordinaryAxes : JainFirst.Dart E → JainFirst.Vec3) {ε : ℝ} (F : JainFirst.Pairwise.TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : ↥JainFirst.Analysis.HilbertParameters) {δ : ℝ}, JainFirst.Pairwise.NativeCylindricalCommonWeightPicker.OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ → ∀ (problem : JainFirst.Pairwise.NativeSelectedContinuationRegularity.PaperContinuation hQ W ordinaryAxes F aL) (T : JainFirst.Unconditional.ContinuationBreakingFrames.RetainedPaperFrames hQ W ordinaryAxes F aL δ problem), JainFirst.Unconditional.ContinuationBreakingValueUniqueness.PaperValueUniqueness hQ W ordinaryAxes F aL δ problem T
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.valueUniquenessPaperTraceAtlas._proof_2

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
∀ {R : ℝ} [Fact (R < 1 / 8)], R < 1 / 8
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.valueUniquenessPaperTraceAtlas._proof_1

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Paper. Kind: theorem.

````lean
(7 + 1).AtLeastTwo
````
