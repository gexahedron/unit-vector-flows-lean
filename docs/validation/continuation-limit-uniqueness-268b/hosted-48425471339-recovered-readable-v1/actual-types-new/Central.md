# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.Central

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.central_map_unique

```lean
∀ {M : Type} [inst : MetricSpace M] (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (u v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)), JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w (fun (x : ℕ) => 0) u → JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w (fun (x : ℕ) => 0) v → u = v
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.central_full_ends_eq

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {i₀ o₀ i₁ o₁ : C(JainFirst.Floer.ChordInterval, M)} (u : JainFirst.Floer.ContinuationStrip D lower upper i₀ o₀) (v : JainFirst.Floer.ContinuationStrip D lower upper i₁ o₁), u.map = v.map → i₀ = i₁ ∧ o₀ = o₁
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.continuation_eq_of_map_eq

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input output : C(JainFirst.Floer.ChordInterval, M)} (u v : JainFirst.Floer.ContinuationStrip D lower upper input output), u.map = v.map → u = v
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.not_interior_and_negative_reading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {A : JainFirst.Floer.StripData form} {L₀ L₁ : Set M} {input output : JainFirst.Floer.HamiltonianChord A L₀ L₁} (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (u : JainFirst.Floer.Strip A input output) (a : ℕ → ℝ), Filter.Tendsto a Filter.atTop Filter.atBot → Filter.Tendsto w Filter.atTop (nhds v) → JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w a u.map → u.Nonstationary → False
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.not_interior_and_positive_reading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {A : JainFirst.Floer.StripData form} {L₀ L₁ : Set M} {input output : JainFirst.Floer.HamiltonianChord A L₀ L₁} (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (u : JainFirst.Floer.Strip A input output) (a : ℕ → ℝ), Filter.Tendsto a Filter.atTop Filter.atTop → Filter.Tendsto w Filter.atTop (nhds v) → JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w a u.map → u.Nonstationary → False
```
