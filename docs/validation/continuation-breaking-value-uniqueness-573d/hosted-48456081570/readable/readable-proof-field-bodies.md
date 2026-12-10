# Complete readable audit view: PROJECTION_PROOF

Checked integration commit: `28ee962b4a0c28c12904d72dd20276d4ec85a9a6`.

Authenticated input ZIP SHA-256: `9a9127393b8e9742b67e7d78801c2e38a41ec9042d4ca1c565e131bae91bada2`.

This view preserves the complete emitted readable expressions for this inventory. The original ZIP retains the full raw expressions. Original-contract acceptance requires a separate mathematical review.

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.derivative_comp_inverse

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.7
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_range

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.11
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverse_range

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.9
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_zero

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.12
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.inverseBound_pos

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.4
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.normBound_tendsto

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.14
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.start_le

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.2
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.correction_norm_le

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.15
````

## JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections.norm_inverse_le

Origin: JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Family. Kind: theorem.

````lean
fun (X H M Amb F : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [TopologicalSpace H] (I : ModelWithCorners ℝ X H) [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (ℝ × ℝ →L[ℝ] F))] (incl : TauCeti.SmoothEmbedding I (modelWithCornersSelf ℝ Amb) (↑⊤) M Amb) (form : TauCeti.SmoothTwoForm I M) (K : JainFirst.Floer.ContinuationData form) (δ : ℝ) (lower upper : JainFirst.Floer.ChordInterval → Set M) (lowerBrane upperBrane : JainFirst.Floer.ChordInterval → JainFirst.NativeInterface.V2.BraneData I M) (input output : C(JainFirst.Floer.ChordInterval, M)) (preglue : ℝ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (T : JainFirst.Unconditional.ContinuationBreakingFrames.BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) (self : JainFirst.Unconditional.ContinuationBreakingValueUniqueness.SuppliedCorrections T) => self.8
````
