module

public import JainFirst.Floer.V4.PairExistence.CompactAlignedFibreRadius
public import JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! The finite-dimensional splice of the two actual chord-chart
readouts has a common injective ball at every limiting time. -/

public noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Features" => (X × Y × ℝ)
local notation "Point" => (Features × E)

variable (L : X × E → E) (R : Y × E → E) (eL eR : E ≃L[ℝ] E)

@[expose] def compactChordSpliceJacobian (q : Features) : E →L[ℝ] E :=
  q.2.2 • (fiberDerivative L (q.1,0)).comp eL.toContinuousLinearMap +
    (1-q.2.2) • (fiberDerivative R (q.2.1,0)).comp eR.toContinuousLinearMap

@[expose] def compactChordSpliceLeft (p : Point) : X × E :=
  (p.1.1,(fiberDerivative L (p.1.1,0)).inverse (compactChordSpliceJacobian L R eL eR p.1 p.2))

@[expose] def compactChordSpliceRight (p : Point) : Y × E :=
  (p.1.2.1,(fiberDerivative R (p.1.2.1,0)).inverse (compactChordSpliceJacobian L R eL eR p.1 p.2))

@[expose] def compactChordSplice (p : Point) : E :=
  p.1.2.2 • L (compactChordSpliceLeft L R eL eR p) +
    (1-p.1.2.2) • R (compactChordSpliceRight L R eL eR p)

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_fibre_derivative {Z : Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : Z × E → E} {p : Z × E}
    (hF : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (fiberDerivative F) p :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const

variable (U : Set (X × E)) (V : Set (Y × E))

/-- This open test keeps both zero-fibre Jacobians on the invertible
locus and in the actual chord-chart validity domains. -/
@[expose] def compactChordSpliceBase : Set Features :=
  {q | (q.1,0) ∈ U ∧ (q.2.1,0) ∈ V ∧
    (fiberDerivative L (q.1,0)).IsInvertible ∧ (fiberDerivative R (q.2.1,0)).IsInvertible}

theorem isOpen_compactChordSpliceBase (hU : IsOpen U) (hV : IsOpen V)
    (hL : ContDiffOn ℝ ∞ L U) (hR : ContDiffOn ℝ ∞ R V) :
    IsOpen (compactChordSpliceBase L R U V) := by
  let f (q : Features) : X × E := (q.1,0)
  let g (q : Features) : Y × E := (q.2.1,0)
  let D := f ⁻¹' U ∩ g ⁻¹' V
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk contDiff_const
  have hg : ContDiff ℝ ∞ g := (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  have hD : IsOpen D := (hU.preimage hf.continuous).inter (hV.preimage hg.continuous)
  have hA : ContinuousOn (fiberDerivative L ∘ f) D := fun q hq ↦
    ((contDiffAt_fibre_derivative ((hL _ hq.1).contDiffAt (hU.mem_nhds hq.1))).continuousAt.comp
      hf.continuous.continuousAt).continuousWithinAt
  have hB : ContinuousOn (fiberDerivative R ∘ g) D := fun q hq ↦
    ((contDiffAt_fibre_derivative ((hR _ hq.2).contDiffAt (hV.mem_nhds hq.2))).continuousAt.comp
      hg.continuous.continuousAt).continuousWithinAt
  have hI : IsOpen {J : E →L[ℝ] E | J.IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have h := (hA.prodMk hB).isOpen_inter_preimage hD (hI.prod hI)
  convert h using 1
  ext q
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  tauto

/-- Joint regularity of both actual reparameterized component readouts
and their convex splice on the full open validity domain. -/
theorem compactChordSplice_open_smooth (hU : IsOpen U) (hV : IsOpen V)
    (hL : ContDiffOn ℝ ∞ L U) (hR : ContDiffOn ℝ ∞ R V) :
    let O := Prod.fst ⁻¹' compactChordSpliceBase L R U V ∩
      (compactChordSpliceLeft L R eL eR ⁻¹' U ∩ compactChordSpliceRight L R eL eR ⁻¹' V)
    IsOpen O ∧ ContDiffOn ℝ ∞ (compactChordSplice L R eL eR) O := by
  let D : Set Point := Prod.fst ⁻¹' compactChordSpliceBase L R U V
  let a (p : Point) : X × E := (p.1.1,0)
  let b (p : Point) : Y × E := (p.1.2.1,0)
  have ha : ContDiff ℝ ∞ a := (contDiff_fst.comp contDiff_fst).prodMk contDiff_const
  have hb : ContDiff ℝ ∞ b :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_const
  have hA (p : Point) (hp : p ∈ D) : ContDiffAt ℝ ∞ (fiberDerivative L ∘ a) p :=
    (contDiffAt_fibre_derivative ((hL _ hp.1).contDiffAt (hU.mem_nhds hp.1))).comp p ha.contDiffAt
  have hB (p : Point) (hp : p ∈ D) : ContDiffAt ℝ ∞ (fiberDerivative R ∘ b) p :=
    (contDiffAt_fibre_derivative ((hR _ hp.2.1).contDiffAt (hV.mem_nhds hp.2.1))).comp p hb.contDiffAt
  have hβ : ContDiff ℝ ∞ (fun p : Point ↦ p.1.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
  have hE (p : Point) (hp : p ∈ D) :
      ContDiffAt ℝ ∞ (fun q : Point ↦ compactChordSpliceJacobian L R eL eR q.1 q.2) p := by
    have hJ : ContDiffAt ℝ ∞ (fun q : Point ↦ compactChordSpliceJacobian L R eL eR q.1) p := by
      exact (hβ.contDiffAt.smul ((hA p hp).clm_comp contDiffAt_const)).add
        ((contDiffAt_const.sub hβ.contDiffAt).smul ((hB p hp).clm_comp contDiffAt_const))
    exact hJ.clm_apply contDiffAt_snd
  have hLeft (p : Point) (hp : p ∈ D) : ContDiffAt ℝ ∞ (compactChordSpliceLeft L R eL eR) p :=
    (contDiff_fst.comp contDiff_fst).contDiffAt.prodMk
      (((hA p hp).clm_inverse hp.2.2.1).clm_apply (hE p hp))
  have hRight (p : Point) (hp : p ∈ D) : ContDiffAt ℝ ∞ (compactChordSpliceRight L R eL eR) p :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt.prodMk
      (((hB p hp).clm_inverse hp.2.2.2).clm_apply (hE p hp))
  have hD : IsOpen D := (isOpen_compactChordSpliceBase L R U V hU hV hL hR).preimage continuous_fst
  have hOpen := (ContinuousOn.prodMk (fun p hp ↦ (hLeft p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hRight p hp).continuousAt.continuousWithinAt)).isOpen_inter_preimage hD (hU.prod hV)
  refine ⟨hOpen,fun p hp ↦ ?_⟩
  have hLP := ((hL _ hp.2.1).contDiffAt (hU.mem_nhds hp.2.1)).comp p (hLeft p hp.1)
  have hRP := ((hR _ hp.2.2).contDiffAt (hV.mem_nhds hp.2.2)).comp p (hRight p hp.1)
  exact ((hβ.contDiffAt.smul hLP).add ((contDiffAt_const.sub hβ.contDiffAt).smul hRP)).contDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- The normalized common limiting fibre really has the identity
derivative. This equality is on the actual computed splice. -/
theorem fiberDerivative_compactChordSplice_eq_one {q : Features}
    (hL : DifferentiableAt ℝ L (q.1,0)) (hR : DifferentiableAt ℝ R (q.2.1,0))
    (hAt : DifferentiableAt ℝ (compactChordSplice L R eL eR) (q,0))
    (h₀ : fiberDerivative L (q.1,0) = eL.symm.toContinuousLinearMap)
    (h₁ : fiberDerivative R (q.2.1,0) = eR.symm.toContinuousLinearMap) :
    fiberDerivative (compactChordSplice L R eL eR) (q,0) = 1 := by
  have hJ : compactChordSpliceJacobian L R eL eR q = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [compactChordSpliceJacobian,h₀,h₁,add_apply,
      smul_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
    rw [← add_smul]
    simp
  have hRead (x : E) : compactChordSplice L R eL eR (q,x) =
      q.2.2 • L (q.1,eL x) + (1-q.2.2) • R (q.2.1,eR x) := by
    simp only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,
      hJ,h₀,h₁,one_apply_eq_self,ContinuousLinearMap.inverse_equiv,
      ContinuousLinearEquiv.symm_symm,ContinuousLinearEquiv.coe_coe]
  have hComp₀ : HasFDerivAt (fun v ↦ L (q.1,v)) eL.symm.toContinuousLinearMap (eL 0) := by
    simpa only [map_zero,h₀] using hasFDerivAt_fiberDerivative L hL
  have hComp₁ : HasFDerivAt (fun v ↦ R (q.2.1,v)) eR.symm.toContinuousLinearMap (eR 0) := by
    simpa only [map_zero,h₁] using hasFDerivAt_fiberDerivative R hR
  have hD₀ := hComp₀.comp 0 eL.toContinuousLinearMap.hasFDerivAt
  have hD₁ := hComp₁.comp 0 eR.toContinuousLinearMap.hasFDerivAt
  have hD := (hD₀.const_smul q.2.2).add (hD₁.const_smul (1-q.2.2))
  have hD' : HasFDerivAt (fun x ↦ q.2.2 • L (q.1,eL x) + (1-q.2.2) • R (q.2.1,eR x))
      (compactChordSpliceJacobian L R eL eR q) 0 := by
    rw [compactChordSpliceJacobian,h₀,h₁]
    apply hD.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro x
    rfl
  have hExact := hasFDerivAt_fiberDerivative (compactChordSplice L R eL eR) hAt
  rw [funext hRead] at hExact
  exact (hExact.unique hD').trans hJ

end JainFirst.Floer.V4
