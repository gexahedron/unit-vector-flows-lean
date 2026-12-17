module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedReading
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripAffine

/-!
# Exact local masses and ambient derivatives under a source translation

A longitudinal translation has Jacobian one and preserves the closed strip.
Consequently the local mass supplied to the compact-family estimate is the
original local homotopy mass.  Derivatives within the closed strip, including
both boundary lines, also agree exactly after translating the source centre.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open JainFirst.Floer JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)

/-- Source translation carries the whole relative ball, including its
boundary, onto the relative ball at the translated centre. -/
theorem sourceShift_relativeBall_image (a : ℝ) (z : R2) (r : ℝ) :
    (fun q : R2 ↦ q+(a,0)) '' (ball z r ∩ closedStrip) =
      ball (z+(a,0)) r ∩ closedStrip := by
  ext q
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨?_,?_⟩
    · simpa only [mem_ball,dist_add_right] using hp.1
    · simpa only [closedStrip,mem_ofPred_eq,Prod.snd_add,add_zero] using hp.2
  · intro hq
    refine ⟨q-(a,0),⟨?_,?_⟩,sub_add_cancel _ _⟩
    · have hd : dist (q-(a,0)) z = dist q (z+(a,0)) := by
        rw [← dist_add_right (q-(a,0)) z (a,0),sub_add_cancel]
      simpa only [mem_ball,hd] using hq.1
    · simpa only [closedStrip,mem_ofPred_eq,Prod.snd_sub,sub_zero] using hq.2

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D D' : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Agreement on one closed source window gives equality with the
original translated mass. No global one-way equation is assumed. -/
theorem shifted_continuation_integral_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {B : Set R2} (hB : MeasurableSet B) (hS : B ⊆ closedStrip)
    (h : ∀ z ∈ B, AgreesAt D D' (z+(a,0)) z) :
    (∫ z in B, continuationDensity D' (compactStripShift a u.map) z) =
      ∫ z in (fun q : R2 ↦ q+(a,0)) '' B, continuationDensity D u.map z := by
  have hV : MeasurePreserving (fun z : R2 ↦ z+(a,0)) volume volume := by
    have h' := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h'
    convert h' using 1
    ext z <;> simp
  rw [hV.setIntegral_image_emb (Homeomorph.addRight (a,0)).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hB,
    ae_restrict_of_ae (closedStrip_ae_le_openStrip hS)] with z hz hzo
  exact shifted_continuation_density_of_agrees u a (hzo hz) (h z hz)

/-- The compact-family smallness input is the identical original local
energy at the translated centre. -/
theorem shifted_continuation_local_mass_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    (z : R2) (r : ℝ)
    (h : ∀ q ∈ ball z r ∩ closedStrip, AgreesAt D D' (q+(a,0)) q) :
    (∫ q in ball z r ∩ closedStrip,
        continuationDensity D' (compactStripShift a u.map) q) =
      ∫ q in ball (z+(a,0)) r ∩ closedStrip, continuationDensity D u.map q := by
  rw [← sourceShift_relativeBall_image a z r]
  exact shifted_continuation_integral_of_agrees u a
    (isOpen_ball.measurableSet.inter
      (isClosed_Icc.preimage continuous_snd).measurableSet) inter_subset_right h

/-- The ambient derivative in the paper is preserved by literal source
translation even when the centre lies on either original boundary line. -/
theorem shifted_continuation_ambient_derivative
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {z : R2} (hz : z ∈ closedStrip) :
    fderivWithin ℝ (i ∘ stripMap (compactStripShift a u.map)) closedStrip z =
      fderivWithin ℝ (i ∘ stripMap u.map) closedStrip (z+(a,0)) := by
  let c : R2 := (a,0)
  have hpre : (fun q : R2 ↦ c+(1 : ℝ) • q) ⁻¹' closedStrip = closedStrip :=
    preimage_affine_closedStrip (Or.inl ⟨rfl,rfl⟩)
  have hzs : c+(1 : ℝ) • z ∈ closedStrip := by
    simpa only [c,one_smul,closedStrip,mem_ofPred_eq,Prod.snd_add,zero_add] using hz
  have hg : DifferentiableWithinAt ℝ (i ∘ stripMap u.map) closedStrip
      (c+(1 : ℝ) • z) :=
    ((contMDiffOn_iff_contDiffOn.1
      (hi.comp_contMDiffOn (u.smooth.of_le (by simp)))).differentiableOn
      one_ne_zero) _ hzs
  have huniq : UniqueDiffWithinAt ℝ
      ((fun q : R2 ↦ c+(1 : ℝ) • q) ⁻¹' closedStrip) z := by
    rw [hpre]
    exact uniqueDiffOn_closedStrip z hz
  have hf := fderivWithin_comp_affine hg huniq
  have heq : i ∘ stripMap (compactStripShift a u.map) =
      (fun q : R2 ↦ (i ∘ stripMap u.map) (c+(1 : ℝ) • q)) := by
    funext q
    simp only [Function.comp_apply,stripMap_compactStripShift,c,one_smul]
    congr 2
    ext <;> simp [add_comm]
  rw [heq]
  rw [hpre] at hf
  simpa only [c,one_smul,add_comm] using hf

/-- Two fixed source patches cover every short-neck centre that is not
already covered by an autonomous tail. Their offsets do not depend on T. -/
theorem short_neck_two_patch_cover {z : R2}
    (hz : z.1 ∈ Icc (-(5/4) : ℝ) (9/4)) :
    (|z.1| ≤ 5/4) ∨ (|z.1-1| ≤ 5/4) := by
  by_cases h : z.1 ≤ 5/4
  · exact Or.inl (abs_le.2 ⟨hz.1,h⟩)
  · right
    apply abs_le.2
    constructor <;> linarith [hz.1,hz.2]

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
