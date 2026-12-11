# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.Density

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.central_densityReading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)}, form.IsNondegenerate → ∀ {centralInput centralOutput : C(JainFirst.Floer.ChordInterval, M)} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (centre : JainFirst.Floer.ContinuationStrip D lower upper centralInput centralOutput), JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading (fun (n : ℕ) => (w n).map) (fun (x : ℕ) => 0) centre.map → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w (fun (x : ℕ) => 0) (JainFirst.Floer.continuationDensity D centre.map)
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.end_densityReading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)}, form.IsNondegenerate → ∀ {A : JainFirst.Floer.StripData form} {A₀ A₁ : Set M} {i o : JainFirst.Floer.HamiltonianChord A A₀ A₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (u : JainFirst.Floer.Strip A i o) (a : ℕ → ℝ), JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading (fun (n : ℕ) => (w n).map) a u.map → ∀ {S : Set ℝ}, D.ExactOnStripData A S → (∀ q ∈ JainFirst.Floer.openStrip, ∀ᶠ (n : ℕ) in Filter.atTop, q.1 + a n ∈ S) → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w a (JainFirst.Floer.stripDensity A u.map)
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.negative_end_densityReading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)}, form.IsNondegenerate → ∀ {A : JainFirst.Floer.StripData form} {A₀ A₁ : Set M} {i o : JainFirst.Floer.HamiltonianChord A A₀ A₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (u : JainFirst.Floer.Strip A i o) (a : ℕ → ℝ), JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading (fun (n : ℕ) => (w n).map) a u.map → ∀ {c : ℝ}, D.ExactOnStripData A (Set.Iic c) → Filter.Tendsto a Filter.atTop Filter.atBot → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w a (JainFirst.Floer.stripDensity A u.map)
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.positive_end_densityReading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [FiniteDimensional ℝ E] [inst_3 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_4 : MetricSpace M] [inst_5 : ChartedSpace H M] [inst_6 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)}, form.IsNondegenerate → ∀ {A : JainFirst.Floer.StripData form} {A₀ A₁ : Set M} {i o : JainFirst.Floer.HamiltonianChord A A₀ A₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (u : JainFirst.Floer.Strip A i o) (a : ℕ → ℝ), JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading (fun (n : ℕ) => (w n).map) a u.map → ∀ {c : ℝ}, D.ExactOnStripData A (Set.Ici c) → Filter.Tendsto a Filter.atTop Filter.atTop → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w a (JainFirst.Floer.stripDensity A u.map)
```
