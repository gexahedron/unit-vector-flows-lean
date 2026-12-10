# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.EndAccounting

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {D : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {input output : C(JainFirst.Floer.ChordInterval, M)} → (ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) → (ℕ → ℝ) → (ℝ × ℝ → ℝ) → Prop
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (a : ℕ → ℝ) (e : ℝ × ℝ → ℝ) => ∀ (m : ℕ), ∀ᵐ (q : ℝ × ℝ) ∂MeasureTheory.volume.restrict (JainFirst.Unconditional.ContinuationCentralEquationPassage.continuationEnergyRectangle m), Filter.Tendsto (fun (n : ℕ) => JainFirst.Floer.continuationDensity D (w n).map (q + (a n, 0))) Filter.atTop (nhds (e q))
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.densityReading_of_openStrip

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (a : ℕ → ℝ) (e : ℝ × ℝ → ℝ), (∀ q ∈ JainFirst.Floer.openStrip, Filter.Tendsto (fun (n : ℕ) => JainFirst.Floer.continuationDensity D (w n).map (q + (a n, 0))) Filter.atTop (nhds (e q))) → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w a e
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.integral_closedStrip_eq_openStrip

```lean
∀ (e : ℝ × ℝ → ℝ), ∫ (q : ℝ × ℝ) in JainFirst.Floer.closedStrip, e q = ∫ (q : ℝ × ℝ) in JainFirst.Floer.openStrip, e q
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.central_and_escaping_energy_le_limit

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)} {ι : Type} [inst_6 : Fintype ι] (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (c : ι → ℕ → ℝ), (∀ (i j : ι), i ≠ j → Filter.Tendsto (fun (n : ℕ) => |c i n - c j n|) Filter.atTop Filter.atTop) → (∀ (i : ι), Filter.Tendsto (fun (n : ℕ) => |c i n|) Filter.atTop Filter.atTop) → ∀ (central : ℝ × ℝ → ℝ) (ends : ι → ℝ × ℝ → ℝ), JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w (fun (x : ℕ) => 0) central → (∀ (i : ι), JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w (c i) (ends i)) → ∀ {energy : ℝ}, Filter.Tendsto (fun (n : ℕ) => (w n).energy) Filter.atTop (nhds energy) → (∫ (q : ℝ × ℝ) in JainFirst.Floer.closedStrip, central q) + ∑ i : ι, ∫ (q : ℝ × ℝ) in JainFirst.Floer.closedStrip, ends i q ≤ energy
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.exists_frequently_bounded_end_centres

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)} {A B : JainFirst.Floer.StripData form} {A₀ A₁ B₀ B₁ : Set M} {iA oA : JainFirst.Floer.HamiltonianChord A A₀ A₁} {iB oB : JainFirst.Floer.HamiltonianChord B B₀ B₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (central : ℝ × ℝ → ℝ) (u : JainFirst.Floer.Strip A iA oA) (v : JainFirst.Floer.Strip B iB oB) (a b : ℕ → ℝ), Filter.Tendsto (fun (n : ℕ) => |a n|) Filter.atTop Filter.atTop → Filter.Tendsto (fun (n : ℕ) => |b n|) Filter.atTop Filter.atTop → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w (fun (x : ℕ) => 0) central → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w a (JainFirst.Floer.stripDensity A u.map) → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w b (JainFirst.Floer.stripDensity B v.map) → Filter.Tendsto (fun (n : ℕ) => (w n).energy) Filter.atTop (nhds ((∫ (q : ℝ × ℝ) in JainFirst.Floer.closedStrip, central q) + u.energy)) → v.Nonstationary → ∃ (R : ℝ), ∃ᶠ (n : ℕ) in Filter.atTop, |b n - a n| ≤ R
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.exists_frequently_bounded_native_end_centres

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)} {A B : JainFirst.Floer.StripData form} {A₀ A₁ B₀ B₁ : Set M} {iA oA : JainFirst.Floer.HamiltonianChord A A₀ A₁} {iB oB : JainFirst.Floer.HamiltonianChord B B₀ B₁} {centralInput centralOutput : C(JainFirst.Floer.ChordInterval, M)} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper input output) (centre : JainFirst.Floer.ContinuationStrip D lower upper centralInput centralOutput) (u : JainFirst.Floer.Strip A iA oA) (v : JainFirst.Floer.Strip B iB oB) (a b : ℕ → ℝ), Filter.Tendsto (fun (n : ℕ) => |a n|) Filter.atTop Filter.atTop → Filter.Tendsto (fun (n : ℕ) => |b n|) Filter.atTop Filter.atTop → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w (fun (x : ℕ) => 0) (JainFirst.Floer.continuationDensity D centre.map) → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w a (JainFirst.Floer.stripDensity A u.map) → JainFirst.Unconditional.ContinuationLimitUniqueness.DensityReading w b (JainFirst.Floer.stripDensity B v.map) → Filter.Tendsto (fun (n : ℕ) => (w n).energy) Filter.atTop (nhds (centre.energy + u.energy)) → v.Nonstationary → ∃ (R : ℝ), ∃ᶠ (n : ℕ) in Filter.atTop, |b n - a n| ≤ R
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.not_frequently_bounded_of_opposite_centres

```lean
∀ (a b : ℕ → ℝ), Filter.Tendsto a Filter.atTop Filter.atBot → Filter.Tendsto b Filter.atTop Filter.atTop → ¬∃ (R : ℝ), ∃ᶠ (n : ℕ) in Filter.atTop, |b n - a n| ≤ R
```
