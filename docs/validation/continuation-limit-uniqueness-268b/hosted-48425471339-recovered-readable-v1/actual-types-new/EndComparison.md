# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.EndComparison

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.map_eq_shift_of_bounded_centres

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {A : JainFirst.Floer.StripData form} {L₀ L₁ : Set M} {i₀ o₀ i₁ o₁ : JainFirst.Floer.HamiltonianChord A L₀ L₁} (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (u : JainFirst.Floer.Strip A i₀ o₀) (v : JainFirst.Floer.Strip A i₁ o₁) (a b : ℕ → ℝ) (M_1 : ℝ), (∀ᶠ (n : ℕ) in Filter.atTop, |b n - a n| ≤ M_1) → (∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (a n, 0))) (JainFirst.Floer.stripMap u.map) Filter.atTop K) → (∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (b n, 0))) (JainFirst.Floer.stripMap v.map) Filter.atTop K) → ∃ (d : ℝ), v.map = (u.longitudinalShift d).map
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.map_eq_shift_of_frequently_bounded_centres

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {A : JainFirst.Floer.StripData form} {L₀ L₁ : Set M} {i₀ o₀ i₁ o₁ : JainFirst.Floer.HamiltonianChord A L₀ L₁} (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (u : JainFirst.Floer.Strip A i₀ o₀) (v : JainFirst.Floer.Strip A i₁ o₁) (a b : ℕ → ℝ) (R : ℝ), (∃ᶠ (n : ℕ) in Filter.atTop, |b n - a n| ≤ R) → (∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (a n, 0))) (JainFirst.Floer.stripMap u.map) Filter.atTop K) → (∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (b n, 0))) (JainFirst.Floer.stripMap v.map) Filter.atTop K) → ∃ (d : ℝ), v.map = (u.longitudinalShift d).map
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.full_chords_eq_of_map_eq_shift

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {A : JainFirst.Floer.StripData form} {L₀ L₁ : Set M} {i₀ o₀ i₁ o₁ : JainFirst.Floer.HamiltonianChord A L₀ L₁} (u : JainFirst.Floer.Strip A i₀ o₀) (v : JainFirst.Floer.Strip A i₁ o₁) {d : ℝ}, v.map = (u.longitudinalShift d).map → i₁ = i₀ ∧ o₁ = o₀
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.stripPoint_eq_of_frequently_bounded_centres

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {A : JainFirst.Floer.StripData form} {L₀ L₁ : Set M} {input output : JainFirst.Floer.HamiltonianChord A L₀ L₁} (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (u v : { s : JainFirst.Floer.Strip A input output // s.Nonstationary }) (a b : ℕ → ℝ) (R : ℝ), (∃ᶠ (n : ℕ) in Filter.atTop, |b n - a n| ≤ R) → (∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (a n, 0))) (JainFirst.Floer.stripMap (↑u).map) Filter.atTop K) → (∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (b n, 0))) (JainFirst.Floer.stripMap (↑v).map) Filter.atTop K) → JainFirst.NativeInterface.V2.stripPoint A input output v = JainFirst.NativeInterface.V2.stripPoint A input output u
```
