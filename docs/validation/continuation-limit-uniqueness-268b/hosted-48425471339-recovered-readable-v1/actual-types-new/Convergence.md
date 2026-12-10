# Actual original Audit output: JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence

New readable rendering of the exact original strict Audit JSON rows.

## JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading

```lean
{M : Type} → [inst : MetricSpace M] → (ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) → (ℕ → ℝ) → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M) → Prop
```

Complete printed body:

```lean
fun {M : Type} [MetricSpace M] (w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) (a : ℕ → ℝ) (v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) => ∀ (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip → TendstoUniformlyOn (fun (n : ℕ) (z : ℝ × ℝ) => JainFirst.Floer.stripMap (w n) (z + (a n, 0))) (JainFirst.Floer.stripMap v) Filter.atTop K
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst : MetricSpace M] → [ChartedSpace H M] → (ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) → (ℕ → ℝ) → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M) → Prop
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading.mk

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] {w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {a : ℕ → ℝ} {v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)}, JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w a v → (∀ q ∈ JainFirst.Floer.openStrip, Filter.Tendsto (fun (n : ℕ) => fderiv ℝ (↑(extChartAt I (JainFirst.Floer.stripMap v q)) ∘ JainFirst.Floer.stripMap (JainFirst.Floer.compactStripShift (a n) (w n))) q) Filter.atTop (nhds (fderiv ℝ (↑(extChartAt I (JainFirst.Floer.stripMap v q)) ∘ JainFirst.Floer.stripMap v) q))) → JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading w a v
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading

```lean
{E H M : Type} → [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℝ E] → [inst_2 : TopologicalSpace H] → {I : ModelWithCorners ℝ E H} → [inst : MetricSpace M] → [ChartedSpace H M] → (ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)) → (ℕ → ℝ) → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M) → Prop
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading.mk

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] {w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {a : ℕ → ℝ} {v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)}, JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w a v → (∀ (p : M) (K : Set (ℝ × ℝ)), IsCompact K → K ⊆ JainFirst.Floer.closedStrip ∩ JainFirst.Floer.stripMap v ⁻¹' (extChartAt I p).source → ∀ (k : ℕ), TendstoUniformlyOn (fun (n : ℕ) => iteratedFDerivWithin ℝ k (↑(extChartAt I p) ∘ JainFirst.Floer.stripMap (JainFirst.Floer.compactStripShift (a n) (w n))) JainFirst.Floer.closedStrip) (iteratedFDerivWithin ℝ k (↑(extChartAt I p) ∘ JainFirst.Floer.stripMap v) JainFirst.Floer.closedStrip) Filter.atTop K) → JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading w a v
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading.tendsto_at

```lean
∀ {M : Type} [inst : MetricSpace M] {w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {a : ℕ → ℝ} {v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)}, JainFirst.Unconditional.ContinuationLimitUniqueness.CompactReading w a v → ∀ {q : ℝ × ℝ}, q ∈ JainFirst.Floer.closedStrip → Filter.Tendsto (fun (n : ℕ) => JainFirst.Floer.stripMap (w n) (q + (a n, 0))) Filter.atTop (nhds (JainFirst.Floer.stripMap v q))
```

## JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading.firstJetReading

```lean
∀ {E H M : Type} [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℝ E] [inst_2 : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [inst_3 : MetricSpace M] [inst_4 : ChartedSpace H M] {w : ℕ → C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)} {a : ℕ → ℝ} {v : C(JainFirst.Floer.ChordInterval × JainFirst.Floer.ChordInterval, M)}, JainFirst.Unconditional.ContinuationLimitUniqueness.SmoothReading w a v → JainFirst.Unconditional.ContinuationLimitUniqueness.FirstJetReading w a v
```
