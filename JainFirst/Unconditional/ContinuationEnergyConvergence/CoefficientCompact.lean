module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform control of the genuine continuation quadratic coefficient

Only the coefficient's length variable is compressed.  The physical maps
and physical derivatives stay at their original source points.  Exact
cylindrical ends make this compression an equality, and compactness of a
common physical image then gives uniform bounds and uniform continuity.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} (D : ContinuationData form)
  (i : M → W) (normalize : W → M)
  {Pminus Pplus : StripData form}
  (hNeg : D.ExactOnStripData Pminus (Iic 0))
  (hPos : D.ExactOnStripData Pplus (Ici 1))

include hNeg hPos in
/-- Compressing the coefficient clock preserves the genuine bilinear
coefficient everywhere, including at the two exact ends. -/
theorem ambientTameBilinear_eq_boundedLength (z : Point) (y : W) :
    ambientTameBilinear D i normalize ((continuationBoundedLength 1 z.1, z.2), y) =
      ambientTameBilinear D i normalize (z, y) := by
  let w : Point := (continuationBoundedLength 1 z.1, z.2)
  have hSame : D.complexStructure.tangentEndomorphism (w, normalize y) =
      D.complexStructure.tangentEndomorphism (z, normalize y) := by
    rcases lt_or_ge z.1 (-1) with hL | hL
    · have hWL := continuationBoundedLength_le_left (R := 1) zero_le_one hL.le
      have hW0 : w.1 ∈ Iic (0 : ℝ) := hWL.trans (by norm_num)
      have hz0 : z.1 ∈ Iic (0 : ℝ) := by change z.1 ≤ 0; linarith
      exact (hNeg.complexStructure w.1 hW0 z.2 (normalize y)).trans
        ((hNeg.complexStructure z.1 hz0 z.2 (normalize y)).symm)
    · rcases le_or_gt z.1 1 with hR | hR
      · have hw : w = z := Prod.ext (continuationBoundedLength_eq_of_mem ⟨hL, hR⟩) rfl
        rw [hw]
      · have hWR := le_continuationBoundedLength_right (R := 1) zero_le_one hR.le
        exact (hPos.complexStructure w.1 hWR z.2 (normalize y)).trans
          ((hPos.complexStructure z.1 hR.le z.2 (normalize y)).symm)
  change ambientTameBilinear D i normalize (w, y) = ambientTameBilinear D i normalize (z, y)
  simp only [ambientTameBilinear, continuationSpatialAmbientStructure, hSame]

include hNeg hPos in
/-- One compact physical carrier gives both the uniform coefficient
bound and the uniform position modulus needed by quadratic energy
comparison.  No compactness of the entire target is needed. -/
theorem exists_ambientTameBilinear_controls [FiniteDimensional ℝ W]
    {O : Set W} (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
    (hImage : range i ⊆ O) {K : Set M} (hK : IsCompact K) :
    ∃ L ≥ 0,
      (∀ z : Point, z.2 ∈ Icc (0 : ℝ) 1 → ∀ x ∈ K,
        ‖ambientTameBilinear D i normalize (z, i x)‖ ≤ L) ∧
      (∀ ε > 0, ∃ d > 0, ∀ z : Point, z.2 ∈ Icc (0 : ℝ) 1 →
        ∀ x ∈ K, ∀ y ∈ K, ‖i x - i y‖ < d →
          ‖ambientTameBilinear D i normalize (z, i x) -
            ambientTameBilinear D i normalize (z, i y)‖ ≤ ε) := by
  obtain ⟨clock, hClock, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let A : Set (Point × W) := (range clock ×ˢ Icc (0 : ℝ) 1) ×ˢ (i '' K)
  have hA : IsCompact A :=
    ((isCompact_range clock.continuous).prod isCompact_Icc).prod (hK.image hi.continuous)
  have hAO : A ⊆ univ ×ˢ O := by
    rintro ⟨z, y⟩ ⟨_, x, _, rfl⟩
    exact ⟨mem_univ _, hImage (mem_range_self x)⟩
  have hcont : ContinuousOn (ambientTameBilinear D i normalize) A :=
    (continuousOn_ambientTameBilinear D i normalize hO hi hNormalize).mono hAO
  have hmem (z : Point) (hz : z.2 ∈ Icc (0 : ℝ) 1) (x : M) (hx : x ∈ K) :
      ((continuationBoundedLength 1 z.1, z.2), i x) ∈ A :=
    ⟨⟨⟨stripParameter z.1, hClock z.1⟩, hz⟩, mem_image_of_mem i hx⟩
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn
    (E := W →L[ℝ] W →L[ℝ] ℝ) (f := ambientTameBilinear D i normalize) hcont
  refine ⟨max 0 B, le_max_left _ _, ?_, ?_⟩
  · intro z hz x hx
    rw [← ambientTameBilinear_eq_boundedLength D i normalize hNeg hPos z (i x)]
    exact (hB _ (hmem z hz x hx)).trans (le_max_right _ _)
  · intro ε hε
    obtain ⟨d, hd, hmod⟩ := (Metric.uniformContinuousOn_iff
      (α := Point × W) (β := W →L[ℝ] W →L[ℝ] ℝ)
      (f := ambientTameBilinear D i normalize) (s := A)).1
      (hA.uniformContinuousOn_of_continuous
        (f := ambientTameBilinear D i normalize) hcont) ε hε
    refine ⟨d, hd, fun z hz x hx y hy hxy ↦ ?_⟩
    have hdist : dist ((continuationBoundedLength 1 z.1, z.2), i x)
        ((continuationBoundedLength 1 z.1, z.2), i y) = ‖i x - i y‖ :=
      (dist_prod_same_left (x := (continuationBoundedLength 1 z.1, z.2))
        (y₁ := i x) (y₂ := i y)).trans (dist_eq_norm (i x) (i y))
    have h := hmod _ (hmem z hz x hx) _ (hmem z hz y hy)
      (hdist.trans_lt hxy)
    have hnorm := (dist_eq_norm
      (ambientTameBilinear D i normalize ((continuationBoundedLength 1 z.1, z.2), i x))
      (ambientTameBilinear D i normalize ((continuationBoundedLength 1 z.1, z.2), i y))).symm.trans_le h.le
    simpa only [ambientTameBilinear_eq_boundedLength D i normalize hNeg hPos] using hnorm

/-- The actual coefficient field along a compactified physical map is
measurable on the original open strip. -/
theorem aestronglyMeasurable_ambientTameBilinear [FiniteDimensional ℝ W]
    {O : Set W} (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
    (hImage : range i ⊆ O) (q : C(Square, M)) :
    AEStronglyMeasurable (fun z : Point ↦
      ambientTameBilinear D i normalize (z, i (stripMap q z)))
      (volume.restrict openStrip) := by
  have hq : Continuous (stripMap q) :=
    q.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
      (continuous_projIcc.comp continuous_snd))
  have hc : ContinuousOn (fun z : Point ↦
      ambientTameBilinear D i normalize (z, i (stripMap q z))) openStrip :=
    (continuousOn_ambientTameBilinear D i normalize hO hi hNormalize).comp
      (continuous_id.prodMk (hi.continuous.comp hq)).continuousOn
      (fun z _ ↦ ⟨mem_univ _, hImage (mem_range_self _)⟩)
  exact hc.aestronglyMeasurable (μ := volume)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

end JainFirst.Unconditional.ContinuationEnergyConvergence
