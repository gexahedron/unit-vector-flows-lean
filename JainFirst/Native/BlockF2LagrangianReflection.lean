module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.Lagrangian.TotallyReal
import all Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import all TauCeti.Geometry.Symplectic.Lagrangian.Basic

/-!
# Lagrangian reflection and strip coordinates

Orthogonal reflection in a compatible Lagrangian plane fixes its boundary
values and anticommutes with the complex structure. The real product and
complex strip coordinates carry the same Lebesgue measure.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A compatible Lagrangian plane supplies an isometric real-linear reflection fixing
its elements and anticommuting with the almost complex structure. -/
theorem exists_lagrangianReflection {form : SymplecticForm V} {J : AlmostComplexStructure V}
    (hg : ∀ v w, form v (J w) = ⟪v, w⟫)
    (L : Submodule ℝ V) (hL : form.IsLagrangian L) :
    ∃ κ : V →L[ℝ] V, (∀ v, ‖κ v‖ = ‖v‖) ∧
      (∀ v, κ (J v) = -J (κ v)) ∧ (∀ v ∈ L, κ v = v) := by
  let κ : V →L[ℝ] V := L.reflection.toContinuousLinearEquiv.toContinuousLinearMap
  have hfix (v : V) (hv : v ∈ L) : L.reflection v = v :=
    L.reflection_mem_subspace_eq_self hv
  have hneg (v : V) (hv : v ∈ L) : L.reflection (J v) = -J v := by
    apply L.reflection_mem_subspace_orthogonalComplement_eq_neg
    refine (L.mem_orthogonal' (J v)).mpr fun w hw ↦ ?_
    rw [SymplecticForm.inner_apply_left_eq_of_apply_apply_eq_inner hg]
    have hIso : L ≤ form.orthogonal L := hL.isIsotropic
    exact (form.mem_orthogonal_iff'.mp (hIso hv)) w hw
  have hTames : form.Tames J := fun v hv ↦ by
    rw [hg]
    exact real_inner_self_pos.mpr hv
  refine ⟨κ, L.reflection.norm_map, ?_, hfix⟩
  intro x
  change L.reflection (J x) = -J (L.reflection x)
  obtain ⟨⟨a, y⟩, hAdd, -⟩ := hL.existsUnique_add_of_tames hTames x
  obtain ⟨b, hb, hBy⟩ := y.property
  have hx : (a : V) + J b = x := by
    change (a : V) + (y : V) = x at hAdd
    rw [show J b = (y : V) from hBy]
    exact hAdd
  rw [← hx, J.apply_add, J.apply_apply, map_add, map_neg, hneg _ a.property, hfix _ hb,
    map_add, hfix _ a.property, hneg _ hb, J.apply_add]
  have h : J (-J b) = b := by
    rw [map_neg]
    change -J (J b) = b
    rw [J.apply_apply, neg_neg]
  rw [h, neg_add]

/-- Reading a complex strip as pairs preserves the Lebesgue measure of the closed strip. -/
theorem measurePreserving_complexStrip_realProd :
    MeasurePreserving Complex.equivRealProdCLM
      (volume.restrict {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}) StripSobolev.stripMeasure := by
  have hp : Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ Icc (0 : ℝ) 1) =
      {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} := by
    ext z
    simp
  have h := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (univ ×ˢ Icc (0 : ℝ) 1)
  rw [hp] at h
  convert h using 1
  funext z
  rfl

end JainFirst.Native.Slice.Block
