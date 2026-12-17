module

public import JainFirst.Pairwise.TrineGlobalIntersection
public import JainFirst.Pairwise.TrineLocalStripLift
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.SymplecticTransport

/-! Centred symplectic charts for the actual trine and equator labels. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IS" => 𝓘(ℝ, Space)

/-- Euclidean coordinates for the local caps of the native trine strip. -/
abbrev TrineEndpointSpace := EuclideanSpace ℝ (Fin 6)

local notation "IV" => 𝓘(ℝ, TrineEndpointSpace)

private def endpointLinearEquiv : Space ≃L[ℝ] TrineEndpointSpace :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [TrineEndpointSpace, Module.finrank_prod])

private def lowerSpace : Submodule ℝ Space := (pL.prod (bL.prod dL)).toLinearMap.ker
private def upperSpace : Submodule ℝ Space := (pL.prod (aL.prod cL)).toLinearMap.ker

/-- The trine plane in centred coordinates. -/
def trineEndpointLower : Submodule ℝ TrineEndpointSpace :=
  lowerSpace.comap endpointLinearEquiv.symm.toLinearMap

/-- The equator plane in centred coordinates. -/
def trineEndpointUpper : Submodule ℝ TrineEndpointSpace :=
  upperSpace.comap endpointLinearEquiv.symm.toLinearMap

private def coordinateForm : SymplecticForm Space :=
  let h := SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))
  (h.prod (h.prod h)).symplecticFormAt (0 : Space)

/-- The same constant form is used on the chart of either endpoint on either circle. -/
def trineEndpointForm : SymplecticForm TrineEndpointSpace :=
  coordinateForm.transport endpointLinearEquiv.toLinearEquiv

private theorem trineEndpointForm_apply (v w : Space) :
    trineEndpointForm (endpointLinearEquiv v) (endpointLinearEquiv w) = area v w := by
  calc
    _ = coordinateForm v w :=
      SymplecticForm.transport_apply_apply coordinateForm endpointLinearEquiv.toLinearEquiv v w
    _ = area v w := by
      let h := SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := ℝ))
      exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply (h.prod (h.prod h))
        (0 : Space) v w).trans (nativeFullForm_area 0 v w)

private def branchAround (q : ℝ) : Set ambientDomain :=
  branchSet (q - Real.pi / 2) (q + Real.pi / 2) ∩ pairDomain

private theorem isOpen_branchAround (q : ℝ) : IsOpen (branchAround q) :=
  (isOpen_branchSet _ _).inter pairDomain.isOpen

private theorem axisPoint_mem_branchAround (q : ℝ) : axisPoint q ∈ branchAround q := by
  refine ⟨?_, axisPoint_mem_pairDomain q⟩
  change q ∈ Ioo (q - Real.pi / 2) (q + Real.pi / 2) ∧
    (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) ∧ (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2)
  have h : (0 : ℝ) ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, h, h⟩

private theorem circleMap_isLocalDiffeomorph (other : Bool) :
    IsLocalDiffeomorph IS I₃ ∞ (circleMap other) := by
  cases other
  · exact ambientMap_localDiffeomorph
  · exact otherAmbientMap_localDiffeomorph

private def axisBranch (other : Bool) (q : ℝ) :
    PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  ((circleMap_isLocalDiffeomorph other).isLocalDiffeomorphOn (branchAround q)).partialDiffeomorphOfInjOn
    (isOpen_branchAround q) (by
      intro z hz w hw h
      apply ambientMap_injOn_branchSet (q - Real.pi / 2) (q + Real.pi / 2)
        (by linarith [Real.pi_pos]) hz.1 hw.1
      have he : modelSwap other (ambientMap z) = modelSwap other (ambientMap w) := by
        simpa only [modelSwap_ambientMap] using h
      exact (modelSwap other).injective he)

private theorem axisBranch_source (other : Bool) (q : ℝ) :
    (axisBranch other q).source = branchAround q := by
  simp only [axisBranch, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]

private theorem coe_axisBranch (other : Bool) (q : ℝ) :
    (axisBranch other q : ambientDomain → TrineProduct) = circleMap other := by
  simp only [axisBranch, IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]

private def axisCentre (q : ℝ) : Space ≃ₘ⟮IS, IV⟯ TrineEndpointSpace :=
  (Diffeomorph.smulAdd ∞ (1 : ℝ) (axisPoint q : Space) one_ne_zero).symm.trans
    endpointLinearEquiv.toDiffeomorph

private theorem axisCentre_apply (q : ℝ) (v : Space) :
    axisCentre q v = endpointLinearEquiv (v - (axisPoint q : Space)) := by
  simp only [axisCentre, Diffeomorph.coe_trans, Function.comp_apply,
    ContinuousLinearEquiv.coe_toDiffeomorph, Diffeomorph.smulAdd_symm_apply, inv_one, one_smul]

private def centredCoordinates (q : ℝ) :
    PartialDiffeomorph IS IV ambientDomain TrineEndpointSpace ∞ :=
  (PartialDiffeomorph.subtypeVal IS ∞ ambientDomain inferInstance).trans
    (axisCentre q).toPartialDiffeomorph

private theorem centredCoordinates_source (q : ℝ) : (centredCoordinates q).source = univ := by
  rw [centredCoordinates, PartialDiffeomorph.trans_source, PartialDiffeomorph.subtypeVal_source,
    show (axisCentre q).toPartialDiffeomorph.source = univ from rfl, preimage_univ, inter_univ]

private theorem coe_centredCoordinates (q : ℝ) :
    (centredCoordinates q : ambientDomain → TrineEndpointSpace) = axisCentre q ∘ Subtype.val := by
  rw [centredCoordinates, PartialDiffeomorph.coe_trans, PartialDiffeomorph.coe_subtypeVal]
  rfl

private theorem centredCoordinates_apply (q : ℝ) (z : ambientDomain) :
    centredCoordinates q z = endpointLinearEquiv ((z : Space) - (axisPoint q : Space)) := by
  rw [coe_centredCoordinates]
  exact axisCentre_apply q z

private theorem mfderiv_centredCoordinates_apply (q : ℝ) (z : ambientDomain) (v : Space) :
    (mfderiv IS IV (centredCoordinates q) z v : TrineEndpointSpace) = endpointLinearEquiv v := by
  rw [coe_centredCoordinates, TauCeti.Manifold.mfderiv_comp_subtype_val_apply, mfderiv_eq_fderiv]
  have he : (axisCentre q : Space → TrineEndpointSpace) =
      fun z ↦ endpointLinearEquiv.toContinuousLinearMap (z - (axisPoint q : Space)) :=
    funext (axisCentre_apply q)
  rw [he, fderiv_comp_sub, ContinuousLinearMap.fderiv]
  rfl

/-- Invert the actual short angle branch, then translate the circle point to zero. -/
def trineEndpointChart (other : Bool) (q : ℝ) :
    PartialDiffeomorph I₃ IV TrineProduct TrineEndpointSpace ∞ :=
  (axisBranch other q).symm.trans (centredCoordinates q)

private theorem trineEndpointChart_source (other : Bool) (q : ℝ) :
    (trineEndpointChart other q).source = (axisBranch other q).target := by
  change (axisBranch other q).target ∩ (axisBranch other q).symm ⁻¹'
    (centredCoordinates q).source = _
  rw [centredCoordinates_source, preimage_univ, inter_univ]

/-- The chart is defined at the indicated circle point and sends it to the origin. -/
theorem trineEndpointChart_at_axis (other : Bool) (q : ℝ) :
    circleMap other (axisPoint q) ∈ (trineEndpointChart other q).source ∧
      trineEndpointChart other q (circleMap other (axisPoint q)) = 0 := by
  have hz : axisPoint q ∈ (axisBranch other q).source := by
    rw [axisBranch_source]
    exact axisPoint_mem_branchAround q
  rw [← coe_axisBranch other q, trineEndpointChart_source]
  refine ⟨(axisBranch other q).map_source hz, ?_⟩
  change centredCoordinates q ((axisBranch other q).symm (axisBranch other q (axisPoint q))) = 0
  have he : (axisBranch other q).symm (axisBranch other q (axisPoint q)) = axisPoint q :=
    (axisBranch other q).left_inv hz
  exact (congrArg (centredCoordinates q) he).trans (by
    rw [centredCoordinates_apply, sub_self, map_zero])

private theorem trineEndpointChart_labelMembership (other : Bool) (q : ℝ)
    {y : TrineProduct} (hy : y ∈ (trineEndpointChart other q).source) :
    (trineEndpointChart other q y ∈ trineEndpointLower ↔ y ∈ globalTrine) ∧
      (trineEndpointChart other q y ∈ trineEndpointUpper ↔ y ∈ globalEquators) := by
  rw [trineEndpointChart_source] at hy
  let z := (axisBranch other q).symm y
  have hz : z ∈ branchAround q := by
    rw [← axisBranch_source other q]
    exact (axisBranch other q).map_target hy
  have hy' : circleMap other z = y := by
    rw [← coe_axisBranch other q]
    exact (axisBranch other q).right_inv hy
  have hRead : endpointLinearEquiv.symm (trineEndpointChart other q y) =
      (z : Space) - (axisPoint q : Space) := by
    change endpointLinearEquiv.symm (centredCoordinates q z) = _
    rw [centredCoordinates_apply, ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · change endpointLinearEquiv.symm (trineEndpointChart other q y) ∈ lowerSpace ↔ y ∈ globalTrine
    rw [hRead, ← hy', circleMap_trine_iff other z hz.2]
    simp [lowerSpace, pL, bL, dL]
  · change endpointLinearEquiv.symm (trineEndpointChart other q y) ∈ upperSpace ↔ y ∈ globalEquators
    rw [hRead, ← hy', circleMap_equators_iff other z]
    simp [upperSpace, pL, aL, cL]

/-- The two labels are exactly the inverse images of their linear planes on the chart source. -/
theorem trineEndpointChart_isImage (other : Bool) (q : ℝ) :
    (trineEndpointChart other q).toOpenPartialHomeomorph.IsImage globalTrine trineEndpointLower ∧
      (trineEndpointChart other q).toOpenPartialHomeomorph.IsImage globalEquators trineEndpointUpper :=
  ⟨fun _ hy ↦ (trineEndpointChart_labelMembership other q hy).1,
    fun _ hy ↦ (trineEndpointChart_labelMembership other q hy).2⟩

/-- The chart transports the actual sphere-product form to the constant coordinate form. -/
theorem trineEndpointChart_eval₂ (other : Bool) (q : ℝ) (y : TrineProduct)
    (hy : y ∈ (trineEndpointChart other q).source) (v w : TangentSpace I₃ y) :
    trineProductForm.eval₂ y v w =
      trineEndpointForm (mfderiv I₃ IV (trineEndpointChart other q) y v)
        (mfderiv I₃ IV (trineEndpointChart other q) y w) := by
  rw [trineEndpointChart_source] at hy
  let e := axisBranch other q
  let z := e.symm y
  have hD (u : TangentSpace I₃ y) :
      (mfderiv I₃ IV (trineEndpointChart other q) y u : TrineEndpointSpace) =
        endpointLinearEquiv (mfderiv I₃ IS e.symm y u) := by
    change (mfderiv I₃ IV (centredCoordinates q ∘ e.symm) y u : TrineEndpointSpace) = _
    rw [mfderiv_comp_apply y
      ((centredCoordinates q).mdifferentiableAt (by simp) (by rw [centredCoordinates_source]; trivial))
      (e.symm.mdifferentiableAt (by simp) hy), mfderiv_centredCoordinates_apply]
  have hArea := circleMap_area other z (mfderiv I₃ IS e.symm y v) (mfderiv I₃ IS e.symm y w)
  rw [← coe_axisBranch other q] at hArea
  change (show ℝ from trineProductForm.eval₂ (e z)
    (mfderiv IS I₃ e z (mfderiv I₃ IS e.symm y v))
    (mfderiv IS I₃ e z (mfderiv I₃ IS e.symm y w))) = _ at hArea
  rw [e.mfderiv_apply_mfderiv_symm_apply (by simp) hy v,
    e.mfderiv_apply_mfderiv_symm_apply (by simp) hy w] at hArea
  have he : e z = y := e.right_inv hy
  have hEval := congrArg (fun p : TrineProduct ↦ trineProductForm.eval₂ p v w) he
  rw [hD v, hD w, trineEndpointForm_apply]
  exact hEval.symm.trans hArea

/-- Every common point of the actual trine and equators admits a centred chart of the
two labels with the exact two-form identity used by the radial caps. -/
theorem exists_trineEndpointChart {x : TrineProduct} (hx : x ∈ globalTrine ∩ globalEquators) :
    ∃ ψ : PartialDiffeomorph I₃ IV TrineProduct TrineEndpointSpace ∞,
      x ∈ ψ.source ∧ ψ x = 0 ∧
        ψ.toOpenPartialHomeomorph.IsImage globalTrine trineEndpointLower ∧
        ψ.toOpenPartialHomeomorph.IsImage globalEquators trineEndpointUpper ∧
        ∀ y ∈ ψ.source, ∀ v w : TangentSpace I₃ y,
          trineProductForm.eval₂ y v w =
            trineEndpointForm (mfderiv I₃ IV ψ y v) (mfderiv I₃ IV ψ y w) := by
  have hAxis : ∃ (other : Bool) (q : ℝ), circleMap other (axisPoint q) = x := by
    rw [globalIntersection_eq_cleanCircles] at hx
    rcases hx with hx | ⟨p, hp, rfl⟩
    · rw [cleanCircle_eq_axis_range] at hx
      obtain ⟨q, rfl⟩ := hx
      exact ⟨false, q, rfl⟩
    · rw [cleanCircle_eq_axis_range] at hp
      obtain ⟨q, rfl⟩ := hp
      exact ⟨true, q, rfl⟩
  obtain ⟨other, q, rfl⟩ := hAxis
  have hAxis := trineEndpointChart_at_axis other q
  have hLabels := trineEndpointChart_isImage other q
  exact ⟨trineEndpointChart other q, hAxis.1, hAxis.2, hLabels.1, hLabels.2, trineEndpointChart_eval₂ other q⟩

end JainFirst.Pairwise.TrineAmbient
