# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.Paper

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.negativeBoundaryOfRepresentatives

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {D : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {Am : JainFirst.Floer.StripData form} → {Lm₀ Lm₁ : Set M} → {input : C(JainFirst.Floer.ChordInterval, M)} → {middle output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} → JainFirst.Floer.ContinuationStrip D lower upper input ↑middle → { s : JainFirst.Floer.Strip Am middle output // s.Nonstationary } → JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper input output
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {Am : JainFirst.Floer.StripData form} {Lm₀ Lm₁ : Set M} {input : C(JainFirst.Floer.ChordInterval, M)} {middle output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (centre : JainFirst.Floer.ContinuationStrip D lower upper input ↑middle) (u : { s : JainFirst.Floer.Strip Am middle output // s.Nonstationary }) => ⟨middle, (centre, JainFirst.NativeInterface.V2.stripPoint Am middle output u)⟩
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.positiveBoundaryOfRepresentatives

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {D : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {Ap : JainFirst.Floer.StripData form} → {Lp₀ Lp₁ : Set M} → {output : C(JainFirst.Floer.ChordInterval, M)} → {input middle : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} → JainFirst.Floer.ContinuationStrip D lower upper (↑middle) output → { s : JainFirst.Floer.Strip Ap input middle // s.Nonstationary } → JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input output
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {Ap : JainFirst.Floer.StripData form} {Lp₀ Lp₁ : Set M} {output : C(JainFirst.Floer.ChordInterval, M)} {input middle : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} (centre : JainFirst.Floer.ContinuationStrip D lower upper (↑middle) output) (u : { s : JainFirst.Floer.Strip Ap input middle // s.Nonstationary }) => ⟨middle, (centre, JainFirst.NativeInterface.V2.stripPoint Ap input middle u)⟩
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.negativeBoundary_has_representative

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {Am : JainFirst.Floer.StripData form} {Lm₀ Lm₁ : Set M} {input : C(JainFirst.Floer.ChordInterval, M)} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (b : JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper input output), ∃ (u : { s : JainFirst.Floer.Strip Am b.fst output // s.Nonstationary }), JainFirst.Unconditional.ContinuationLimitUniqueness.negativeBoundaryOfRepresentatives b.snd.1 u = b
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.positiveBoundary_has_representative

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {Ap : JainFirst.Floer.StripData form} {Lp₀ Lp₁ : Set M} {output : C(JainFirst.Floer.ChordInterval, M)} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} (b : JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input output), ∃ (u : { s : JainFirst.Floer.Strip Ap input b.fst // s.Nonstationary }), JainFirst.Unconditional.ContinuationLimitUniqueness.positiveBoundaryOfRepresentatives b.snd.1 u = b
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.admissibleFamily_native_limit_unique

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {lower upper : JainFirst.Floer.ChordInterval → Set M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {D₀ : JainFirst.Floer.ContinuationData form} {O K : Set M} (F : JainFirst.Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Am Ap O K) (parameter : ↥JainFirst.Analysis.HilbertParameters) {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (w : ℕ → JainFirst.Floer.ContinuationStrip (F.data parameter) lower upper ↑input ↑output) {b d : JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit (F.data parameter) lower upper input output}, JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges w b → JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges w d → b = d
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.admissibleFamily_indexOne_limit_unique

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {lower upper : JainFirst.Floer.ChordInterval → Set M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {D₀ : JainFirst.Floer.ContinuationData form} {O K : Set M} (F : JainFirst.Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Am Ap O K) (parameter : ↥JainFirst.Analysis.HilbertParameters) {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (index : JainFirst.Floer.ContinuationStrip (F.data parameter) lower upper ↑input ↑output → ℤ) (w : ℕ → { u : JainFirst.Floer.ContinuationStrip (F.data parameter) lower upper ↑input ↑output // index u = 1 }) {b d : JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit (F.data parameter) lower upper input output}, JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges (fun (n : ℕ) => ↑(w n)) b → JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges (fun (n : ℕ) => ↑(w n)) d → b = d
```
