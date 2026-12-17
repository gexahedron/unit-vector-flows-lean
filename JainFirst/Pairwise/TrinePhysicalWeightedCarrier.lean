module

public import JainFirst.Native.StripAnalysis.AmbientWeightedTopology
public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.Native.StripAnalysis.DifferenceDecay
public import JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Native.StripAnalysis.AmbientWeightedTopology

/-! One common weighted topology for a family of actual physical strip maps. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "i" => trineSpatialInclusion
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Z P₀ : Type} [TopologicalSpace P₀] [SecondCountableTopology P₀]
  (param : Z → P₀) (maps : Z → C(Square, P))
  (hSmooth : ∀ z, ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (maps z)) closedStrip)

include hSmooth in
/-- On one fixed chord stratum, common physical chord limits give one
second-countable topology of weighted ambient jets across all parameters.
The reference can be any one actual strip on the stratum. -/
theorem exists_trinePhysicalWeightedCarrier
    {δ rate : ℝ} (hRate : δ < rate) (ends : Bool → Point → Ambient)
    (hEnds : ∀ out, ContDiffOn ℝ ∞ (ends out) closedStrip)
    (hDecay : ∀ z : Z, ∀ (out : Bool) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ w ∈ closedStrip,
        (if out then w.1 ≤ -R else R ≤ w.1) →
        ‖iteratedFDerivWithin ℝ k (i ∘ stripMap (maps z) - ends out) closedStrip w‖ ≤
          C * Real.exp (-rate * |w.1|)) :
    ∃ reference : Point → Ambient, ContDiffOn ℝ 1 reference closedStrip ∧
      ∃ hMem : ∀ z, MemLp (ambientStripJet i reference δ (maps z)) 4 μ,
        let weighted (z : Z) := (hMem z).toLp (ambientStripJet i reference δ (maps z))
        letI := TopologicalSpace.induced (fun z ↦ (param z, weighted z)) inferInstance
        SecondCountableTopology Z ∧ Continuous param ∧ Continuous weighted := by
  classical
  have hSm (z : Z) : ContDiffOn ℝ ∞ (i ∘ stripMap (maps z)) closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn (hSmooth z)).contDiffOn
  have hMember : ∃ reference : Point → Ambient, ContDiffOn ℝ 1 reference closedStrip ∧
      ∀ z, MemLp (ambientStripJet i reference δ (maps z)) 4 μ := by
    rcases isEmpty_or_nonempty Z with hZ | hZ
    · exact ⟨fun _ ↦ 0, contDiffOn_const, fun z ↦ (hZ.false z).elim⟩
    · let z₀ := Classical.choice hZ
      let reference := i ∘ stripMap (maps z₀)
      refine ⟨reference, (hSm z₀).of_le (by simp), fun z ↦ ?_⟩
      let e := i ∘ stripMap (maps z) - reference
      have he : ContDiffOn ℝ 1 e closedStrip := ((hSm z).sub (hSm z₀)).of_le (by simp)
      obtain ⟨C, R, hC, hR, hNear⟩ := exists_strip_firstJet_decay_of_jets e rate
        (exists_stripDifference_jet_decay _ _ ends (hSm z) (hSm z₀) hEnds rate
          (hDecay z) (hDecay z₀))
      change MemLp (stripJet δ e) 4 μ
      refine memLp_stripJet_of_exp_decay hRate e he (C := C) (R := R) ?_ 4
      intro w hw hR'
      let d := fderivWithin ℝ e closedStrip w
      have h₁ : ‖d (1, 0)‖ ≤ ‖d‖ := (d.le_opNorm _).trans_eq (by simp [Prod.norm_def])
      have h₂ : ‖d (0, 1)‖ ≤ ‖d‖ := (d.le_opNorm _).trans_eq (by simp [Prod.norm_def])
      have hJet : ‖e w‖ + ‖d‖ ≤ C * Real.exp (-(rate * |w.1|)) := by
        simpa only [neg_mul] using hNear w hw hR'
      rw [norm_prod_le_iff, norm_prod_le_iff]
      exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hJet,
        h₁.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hJet),
        h₂.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans hJet)⟩
  obtain ⟨reference, hReference, hMem⟩ := hMember
  let weighted (z : Z) := (hMem z).toLp (ambientStripJet i reference δ (maps z))
  let chart (z : Z) := (param z, weighted z)
  let _ : TopologicalSpace Z := TopologicalSpace.induced chart inferInstance
  have hChart : Continuous chart := continuous_induced_dom
  exact ⟨reference, hReference, hMem, secondCountableTopology_induced_ambientStripJet
    param i reference δ (fun z ↦ (maps z)) hMem, continuous_fst.comp hChart,
    continuous_snd.comp hChart⟩

end JainFirst.Pairwise.TrineAmbient
