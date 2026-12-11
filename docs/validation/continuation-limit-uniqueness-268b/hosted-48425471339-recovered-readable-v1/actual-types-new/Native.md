# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.Native

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {Am : JainFirst.Floer.StripData form} → {Lm₀ Lm₁ : Set M} → JainFirst.Floer.ContinuationData form → (JainFirst.Floer.ChordInterval → Set M) → (JainFirst.Floer.ChordInterval → Set M) → C(JainFirst.Floer.ChordInterval, M) → JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁ → Type
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am : JainFirst.Floer.StripData form} {Lm₀ Lm₁ : Set M} (D : JainFirst.Floer.ContinuationData form) (lower upper : JainFirst.Floer.ChordInterval → Set M) (input : C(JainFirst.Floer.ChordInterval, M)) (output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁) => (middle : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁) × JainFirst.Floer.ContinuationStrip D lower upper input ↑middle × JainFirst.Floer.StripModuli middle output
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {Ap : JainFirst.Floer.StripData form} → {Lp₀ Lp₁ : Set M} → JainFirst.Floer.ContinuationData form → (JainFirst.Floer.ChordInterval → Set M) → (JainFirst.Floer.ChordInterval → Set M) → JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁ → C(JainFirst.Floer.ChordInterval, M) → Type
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Ap : JainFirst.Floer.StripData form} {Lp₀ Lp₁ : Set M} (D : JainFirst.Floer.ContinuationData form) (lower upper : JainFirst.Floer.ChordInterval → Set M) (input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁) (output : C(JainFirst.Floer.ChordInterval, M)) => (middle : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁) × JainFirst.Floer.ContinuationStrip D lower upper (↑middle) output × JainFirst.Floer.StripModuli input middle
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {Am Ap : JainFirst.Floer.StripData form} → {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} → JainFirst.Floer.ContinuationData form → (JainFirst.Floer.ChordInterval → Set M) → (JainFirst.Floer.ChordInterval → Set M) → JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁ → JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁ → Type
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} (D : JainFirst.Floer.ContinuationData form) (lower upper : JainFirst.Floer.ChordInterval → Set M) (input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁) (output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁) => JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output ⊕ JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper (↑input) output ⊕ JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input ↑output
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {Am Ap : JainFirst.Floer.StripData form} → {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} → {D : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} → {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} → (ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) → JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper (↑input) output → Prop
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) (b : JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper (↑input) output) => ∃ (u : { s : JainFirst.Floer.Strip Am b.fst output // s.Nonstationary }) (a : ℕ → ℝ), JainFirst.NativeInterface.V2.stripPoint Am b.fst output u = b.snd.2 ∧ Filter.Tendsto a Filter.atTop Filter.atBot ∧ JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading (fun (n : ℕ) => (w n).map) (fun (x : ℕ) => 0) b.snd.1.map ∧ JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading (fun (n : ℕ) => (w n).map) a (↑u).map ∧ Filter.Tendsto (fun (n : ℕ) => (w n).energy) Filter.atTop (nhds (b.snd.1.energy + (↑u).energy))
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {Am Ap : JainFirst.Floer.StripData form} → {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} → {D : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} → {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} → (ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) → JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input ↑output → Prop
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) (b : JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input ↑output) => ∃ (u : { s : JainFirst.Floer.Strip Ap input b.fst // s.Nonstationary }) (a : ℕ → ℝ), JainFirst.NativeInterface.V2.stripPoint Ap input b.fst u = b.snd.2 ∧ Filter.Tendsto a Filter.atTop Filter.atTop ∧ JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading (fun (n : ℕ) => (w n).map) (fun (x : ℕ) => 0) b.snd.1.map ∧ JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading (fun (n : ℕ) => (w n).map) a (↑u).map ∧ Filter.Tendsto (fun (n : ℕ) => (w n).energy) Filter.atTop (nhds (b.snd.1.energy + (↑u).energy))
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst_3 : MetricSpace M] → [inst_4 : ChartedSpace H M] → [inst_5 : IsManifold I (↑⊤) M] → {form : TauCeti.SmoothTwoForm I M} → {Am Ap : JainFirst.Floer.StripData form} → {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} → {D : JainFirst.Floer.ContinuationData form} → {lower upper : JainFirst.Floer.ChordInterval → Set M} → {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} → {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} → (ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) → JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit D lower upper input output → Prop
```

Complete printed body:

```lean
fun {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) (b : JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit D lower upper input output) =>
  match b with
  | Sum.inl v => Filter.Tendsto (fun (n : ℕ) => (w n).map) Filter.atTop (nhds v.map)
  | Sum.inr (Sum.inl v) => JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges w v
  | Sum.inr (Sum.inr v) => JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges w v
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.negative_limit_unique

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {c : ℝ}, D.ExactOnStripData Am (Set.Iic c) → ∀ (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) {b d : JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper (↑input) output}, JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges w b → JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges w d → b = d
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.positive_limit_unique

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {c : ℝ}, D.ExactOnStripData Ap (Set.Ici c) → ∀ (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) {b d : JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input ↑output}, JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges w b → JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges w d → b = d
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.not_negative_and_positive_limits

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {cm cp : ℝ}, D.ExactOnStripData Am (Set.Iic cm) → D.ExactOnStripData Ap (Set.Ici cp) → ∀ (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) {b : JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeBoundary D lower upper (↑input) output} {d : JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveBoundary D lower upper input ↑output}, JainFirst.Unconditional.ContinuationLimitUniqueness.NegativeConverges w b → JainFirst.Unconditional.ContinuationLimitUniqueness.PositiveConverges w d → False
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.native_limit_unique

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {cm cp : ℝ}, D.ExactOnStripData Am (Set.Iic cm) → D.ExactOnStripData Ap (Set.Ici cp) → ∀ (w : ℕ → JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output) {b d : JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit D lower upper input output}, JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges w b → JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges w d → b = d
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.native_indexOne_limit_unique

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] [inst_5 : IsManifold I (↑⊤) M] {form : TauCeti.SmoothTwoForm I M} {Am Ap : JainFirst.Floer.StripData form} {Lm₀ Lm₁ Lp₀ Lp₁ : Set M} {D : JainFirst.Floer.ContinuationData form} {lower upper : JainFirst.Floer.ChordInterval → Set M} {input : JainFirst.Floer.HamiltonianChord Ap Lp₀ Lp₁} {output : JainFirst.Floer.HamiltonianChord Am Lm₀ Lm₁} [FiniteDimensional ℝ E], form.IsNondegenerate → ∀ {cm cp : ℝ}, D.ExactOnStripData Am (Set.Iic cm) → D.ExactOnStripData Ap (Set.Ici cp) → ∀ (index : JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output → ℤ) (w : ℕ → { u : JainFirst.Floer.ContinuationStrip D lower upper ↑input ↑output // index u = 1 }) {b d : JainFirst.Unconditional.ContinuationLimitUniqueness.NativeLimit D lower upper input output}, JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges (fun (n : ℕ) => ↑(w n)) b → JainFirst.Unconditional.ContinuationLimitUniqueness.NativeConverges (fun (n : ℕ) => ↑(w n)) d → b = d
```
