module

public import JainFirst.Native.BlockG2NeckWeights
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockG2NeckWeights

/-!
# Exact comparison with the moving neck completion

Both domains are closures of actual smooth compactly supported jets with the
same curved linear boundary planes. Scalar rescaling preserves those planes.
The forward and inverse core identities prove that the uniformly bounded jet
coordinate change maps the whole frozen V2 completion onto the whole moving
completion. The target is not defined as the image of a gluing map.

This closes a norm-comparison step only. Native nonlinear sections, uniform
inverses of their derivatives, recovery and gluing collars are separate results.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Slice.Block

/-- Actual smooth curved-boundary jets with the specified moving neck weight. -/
def movingStripCore (δ R : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (q : ℝ≥0∞) : Set (Lp BlockJet q (volume.restrict openStrip)) :=
  {v | ∃ ξ : ℝ × ℝ → CornerCoordinates, ContDiffOn ℝ ∞ ξ closedStrip ∧
    HasCompactSupport ξ ∧ (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) ∧
    (v : ℝ × ℝ → BlockJet) =ᵐ[volume.restrict openStrip] movingNeckJet δ R ξ}

/-- The complete moving-neck source, defined by its actual smooth geometric core. -/
def movingStripW1p (δ R : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Submodule ℝ (Lp BlockJet q (volume.restrict openStrip)) :=
  (Submodule.span ℝ (movingStripCore δ R planes q)).topologicalClosure

variable (δ : ℝ) (hδ : 0 ≤ δ) (R : ℝ)
  (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

private theorem neckJetLp_maps_core {x : Lp BlockJet q (volume.restrict openStrip)}
    (hx : x ∈ NativeInterface.V2.stripCore δ planes q) :
    neckJetLp δ hδ R q x ∈ movingStripCore δ R planes q := by
  obtain ⟨ξ, hξ, hc, hb, hreal⟩ := hx
  let η : ℝ × ℝ → CornerCoordinates := fun z ↦ neckRescaling δ R z.1 • ξ z
  refine ⟨η, ((contDiff_neckRescaling δ R).comp contDiff_fst).contDiffOn.smul hξ,
    hc.smul_left (f := fun z : ℝ × ℝ ↦ neckRescaling δ R z.1),
    fun s ↦ ⟨(planes false s).smul_mem _ (hb s).1,
      (planes true s).smul_mem _ (hb s).2⟩, ?_⟩
  filter_upwards [neckJetLp_ae δ hδ R q x, hreal,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hr hzin
  rw [hz, hr]
  exact (movingNeckJet_rescale δ R (Ioo_subset_Icc_self hzin)
    (hξ.differentiableOn (by simp) z (Ioo_subset_Icc_self hzin))).symm

private theorem neckJetLpInverse_maps_core {x : Lp BlockJet q (volume.restrict openStrip)}
    (hx : x ∈ movingStripCore δ R planes q) :
    neckJetLpInverse δ hδ R q x ∈ NativeInterface.V2.stripCore δ planes q := by
  obtain ⟨η, hη, hc, hb, hreal⟩ := hx
  let ξ : ℝ × ℝ → CornerCoordinates := fun z ↦ (neckRescaling δ R z.1)⁻¹ • η z
  have hscalar : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (neckRescaling δ R z.1)⁻¹) :=
    ((contDiff_neckRescaling δ R).comp contDiff_fst).inv (fun _ ↦ Real.exp_ne_zero _)
  have hξ : ContDiffOn ℝ ∞ ξ closedStrip := hscalar.contDiffOn.smul hη
  refine ⟨ξ, hξ, hc.smul_left (f := fun z : ℝ × ℝ ↦ (neckRescaling δ R z.1)⁻¹),
    fun s ↦ ⟨(planes false s).smul_mem _ (hb s).1,
    (planes true s).smul_mem _ (hb s).2⟩, ?_⟩
  have heq : (fun z ↦ neckRescaling δ R z.1 • ξ z) = η := by
    funext z
    have hne : neckRescaling δ R z.1 ≠ 0 := by
      unfold neckRescaling
      exact Real.exp_ne_zero _
    simp only [ξ, smul_smul, mul_inv_cancel₀ hne, one_smul]
  filter_upwards [neckJetLpInverse_ae δ hδ R q x, hreal,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hr hzin
  have hid := movingNeckJet_rescale δ R (Ioo_subset_Icc_self hzin)
    (hξ.differentiableOn (by simp) z (Ioo_subset_Icc_self hzin))
  rw [heq] at hid
  rw [hz, hr, hid, neckJetInverseCoefficient_apply]

private theorem neckJetLp_mem_completion
    {x : Lp BlockJet q (volume.restrict openStrip)}
    (hx : x ∈ NativeInterface.V2.StripW1p δ planes q) :
    neckJetLp δ hδ R q x ∈ movingStripW1p δ R planes q := by
  have hle : NativeInterface.V2.StripW1p δ planes q ≤
      (movingStripW1p δ R planes q).comap (neckJetLp δ hδ R q).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro x hx
      exact (Submodule.span ℝ _).le_topologicalClosure
        (Submodule.subset_span (neckJetLp_maps_core δ hδ R planes q hx))
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (neckJetLp δ hδ R q).continuous
  exact hle hx

private theorem neckJetLpInverse_mem_completion
    {x : Lp BlockJet q (volume.restrict openStrip)}
    (hx : x ∈ movingStripW1p δ R planes q) :
    neckJetLpInverse δ hδ R q x ∈ NativeInterface.V2.StripW1p δ planes q := by
  have hle : movingStripW1p δ R planes q ≤
      (NativeInterface.V2.StripW1p δ planes q).comap
        (neckJetLpInverse δ hδ R q).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      intro x hx
      exact (Submodule.span ℝ _).le_topologicalClosure
        (Submodule.subset_span (neckJetLpInverse_maps_core δ hδ R planes q hx))
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        (neckJetLpInverse δ hδ R q).continuous
  exact hle hx

/-- The full frozen source is isomorphic to the full moving completion through actual
smooth rescaling, with neither core nor zero locus replaced by a selected image. -/
def neckStripCoordinateEquiv :
    NativeInterface.V2.StripW1p δ planes q ≃L[ℝ] movingStripW1p δ R planes q where
  toLinearMap :=
    { toFun := fun x ↦ ⟨neckJetLp δ hδ R q x.val,
        neckJetLp_mem_completion δ hδ R planes q x.property⟩
      map_add' x y := Subtype.ext (map_add _ x.val y.val)
      map_smul' c x := Subtype.ext (map_smul _ c x.val) }
  invFun x := ⟨neckJetLpInverse δ hδ R q x.val,
    neckJetLpInverse_mem_completion δ hδ R planes q x.property⟩
  left_inv x := Subtype.ext (neckJetLpInverse_apply δ hδ R q x.val)
  right_inv x := Subtype.ext (neckJetLp_apply_inverse δ hδ R q x.val)
  continuous_toFun := ((neckJetLp δ hδ R q).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((neckJetLpInverse δ hδ R q).continuous.comp continuous_subtype_val).subtype_mk _

/-- The coordinate equivalence uses exactly the completed geometric jet coefficient. -/
theorem neckStripCoordinateEquiv_apply (x : NativeInterface.V2.StripW1p δ planes q) :
    (neckStripCoordinateEquiv δ hδ R planes q x).val = neckJetLp δ hδ R q x.val := by
  unfold neckStripCoordinateEquiv
  rfl

/-- Inverse source coordinates also have their actual coefficient realization. -/
theorem neckStripCoordinateEquiv_symm_apply (x : movingStripW1p δ R planes q) :
    ((neckStripCoordinateEquiv δ hδ R planes q).symm x).val =
      neckJetLpInverse δ hδ R q x.val := by
  unfold neckStripCoordinateEquiv
  rfl

/-- The actual two completions satisfy the exact frozen two-sided uniform norm
comparison for all neck lengths, with fixed growing weight and curved boundary planes. -/
theorem neckStrip_uniformNormComparison :
    NativeInterface.V2.UniformNormComparison
      (W := NativeInterface.V2.StripW1p δ planes q) (univ : Set ℝ)
      (fun _ x ↦ ‖x‖) (fun R x ↦ ‖neckStripCoordinateEquiv δ hδ R planes q x‖) := by
  obtain ⟨C, hC, hbound⟩ := neckJet_uniformNormComparison δ hδ q
  refine ⟨C, hC, fun R hR x ↦ ?_⟩
  exact hbound R hR x.val

end JainFirst.Native.BlockG2
