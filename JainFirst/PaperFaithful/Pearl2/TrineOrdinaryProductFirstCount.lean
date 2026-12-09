module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductIncidenceCoordinates
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.Basic

/-! The classwise first incidence for the literal product structure persists
under an ordinary smooth deformation of the Morse data. Both the minimum
and the input stable cell may move. -/

public noncomputable section

open Complex Filter Function Manifold Metric Projectivization Set TauCeti Topology
open JainFirst.Floer
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

open TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "P" => ℙ ℝ (Fin 4 → ℝ)
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The actual two-marked disc quotient with a moved first evaluation and
the literal pullback of the sheared stable cell as second constraint. -/
abbrev OrdinaryProductFirstIncidence (i : Fin 3) (p : TrineLevel) (g : P → P) :=
  {u : TriangleTwoMarkedFibre i p //
    ShearStableOne (g (projectiveTrineHomeomorph.symm (DiscModuli.eval 1 u.val)))}

private theorem phase_pi : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

private def phaseAngle (w : Circle) : ℝ := Real.pi + Complex.arg ((-w : Circle) : ℂ)

private theorem phaseAngle_exp (w : Circle) : Circle.exp (phaseAngle w) = w := by
  rw [phaseAngle, Circle.exp_add, phase_pi, Circle.exp_arg]
  simp

private theorem phaseAngle_antipode : phaseAngle (-1) = Real.pi := by
  rw [phaseAngle, neg_neg, Circle.arg_eq_zero.2 rfl, add_zero]

private theorem continuousAt_phaseAngle : ContinuousAt phaseAngle (-1) := by
  let T : Circle → ℂ := fun w ↦ ((-w : Circle) : ℂ)
  have h' : ContinuousAt T (-1) := by
    have h : Continuous (fun w : Circle ↦ -(w : ℂ)) := continuous_subtype_val.neg
    simpa only [T, Circle.coe_neg] using (h.continuousAt (x := (-1 : Circle)))
  have ha : ContinuousAt Complex.arg (T (-1)) := by
    apply Complex.continuousAt_arg
    simp [T, Complex.slitPlane]
  exact continuousAt_const.add (ContinuousAt.comp (f := T) ha h')

private theorem pulledCut_closedHyperplane
    (p : P) (hp : ShearStableOne p) : p ∉ affineOpen (0 : Fin 4) :=
  fun h ↦ ((shearStableOne_iff _).1 hp).2 ((shear_mem_affineOpen_zero_iff _).2 h)

private theorem affineNormal_contMDiffAt (p : P) (hp : p ∈ affineOpen (3 : Fin 4)) :
    ContMDiffAt Iₚ 𝓘(ℝ) ∞ (fun q : P ↦ affineChart (3 : Fin 4) q (0 : Fin 3)) p := by
  have he (a b : Fin 4) : ContMDiff Iₚ 𝓘(ℝ) ∞ (fun q : P ↦ projector q a b) :=
    (contDiff_apply ℝ (fun _ : Fin 4 × Fin 4 ↦ ℝ) (a, b)).contMDiff.comp (contMDiff_projector ∞)
  have hn : projector p (3 : Fin 4) 3 ≠ 0 := fun hz ↦
    (projector_apply_self_eq_zero_iff.1 hz) hp
  have h := (he 0 3).contMDiffAt.div₀ ((he 3 3).contMDiffAt) hn
  convert h using 1
  funext q
  exact congrFun (affineChart_eq_projector_div (3 : Fin 4) q) (0 : Fin 3)

private theorem eventual_scalar_firstIncidence (i : Fin 3) (E : ℝ × ℝ → P)
    (hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) Iₚ ∞ E)
    (hE₀ : ∀ s, E (0, s) = projectiveTrineHomeomorph.symm (axialBoundary i (Circle.exp s))) :
    ∃ s : ℝ → ℝ, s 0 = Real.pi ∧ ContinuousAt s 0 ∧
      ∀ᶠ v in 𝓝 ((0 : ℝ), Real.pi), ShearStableOne (E v) ↔ s v.1 = v.2 := by
  let F := fun v : ℝ × ℝ ↦ affineChart (3 : Fin 4) (E v) (0 : Fin 3)
  have hbase : E (0, Real.pi) ∈ stableOneNormalNeighbourhood := by
    rw [hE₀, phase_pi]
    exact axialBoundary_antipode_mem_normalNeighbourhood i
  have hF : ContDiffAt ℝ 1 F (0, Real.pi) :=
    ((affineNormal_contMDiffAt (E (0, Real.pi)) hbase.1).comp _ hE.contMDiffAt).contDiffAt.of_le (by simp)
  have hF₀ : F (0, Real.pi) = 0 := (shearStableOne_iff_affineNormal_zero _ hbase).1 (by
    rw [hE₀, phase_pi]
    exact (axialBoundary_mem_shearStableOne_iff i _).2 rfl)
  have hd : HasDerivAt (fun s ↦ F (0, s)) (-normalFactor i / 2) Real.pi := by
    convert hasDerivAt_axialBoundary_affineNormal i using 1
    funext s
    change affineChart (3 : Fin 4) (E (0, s)) (0 : Fin 3) = _
    rw [hE₀]
  have hni := axialBoundary_affineNormal_derivative_ne_zero i
  have hpartial : (fderiv ℝ F (0, Real.pi) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hni)
    refine ⟨L, ?_⟩
    exact (hd.hasFDerivAt_equiv hni).fderiv.symm.trans
      (((hF.differentiableAt (by simp)).hasFDerivAt.comp Real.pi
        (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt).fderiv)
  let s := hF.implicitFunction (by simp) hpartial
  refine ⟨s, hF.implicitFunction_apply_self (by simp) hpartial,
    (hF.contDiffAt_implicitFunction (by simp) hpartial).continuousAt, ?_⟩
  filter_upwards [hE.continuous.continuousAt (isOpen_stableOneNormalNeighbourhood.mem_nhds hbase),
    hF.eventually_apply_eq_iff_implicitFunction (by simp) hpartial] with v hv he
  exact (shearStableOne_iff_affineNormal_zero _ hv).trans (by simpa only [hF₀] using he)

private theorem eventually_phase_in_neighbourhood (i : Fin 3) (C : ℝ × Circle → P)
    (hC : Continuous C)
    (hbase : ∀ w, C (0, w) = projectiveTrineHomeomorph.symm (axialBoundary i w))
    {W : Set Circle} (hWo : IsOpen W) (hW : (-1 : Circle) ∈ W) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w : Circle, ShearStableOne (C (t, w)) → w ∈ W := by
  let bad := C ⁻¹' (affineOpen (0 : Fin 4))ᶜ ∩ (univ ×ˢ Wᶜ)
  have hbad : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace _ (((isOpen_affineOpen (0 : Fin 4)).isClosed_compl.preimage hC).inter
      (isClosed_univ.prod hWo.isClosed_compl))
  have hgood : (0 : ℝ) ∉ Prod.fst '' bad := by
    rintro ⟨⟨t, w⟩, ⟨h, -, hw⟩, rfl⟩
    have h' : projectiveTrineHomeomorph.symm (axialBoundary i w) ∉ affineOpen (0 : Fin 4) := by
      change C (0, w) ∉ affineOpen (0 : Fin 4) at h
      rwa [hbase] at h
    exact hw ((axialBoundary_not_mem_affineOpen_zero_iff i w).1 h' ▸ hW)
  filter_upwards [hbad.isOpen_compl.mem_nhds hgood] with t ht w hw
  by_contra hn
  exact ht ⟨(t, w), ⟨pulledCut_closedHyperplane _ hw, mem_univ _, hn⟩, rfl⟩

private def movedBoundary (i : Fin 3) (p : ℝ → TrineLevel) (g : ℝ × P → P) (v : ℝ × Circle) : P :=
  g (v.1, projectiveTrineHomeomorph.symm (basedBoundary i (p v.1) v.2))

private theorem continuous_movedBoundary (i : Fin 3) (p : ℝ → TrineLevel) (g : ℝ × P → P)
    (hp : Continuous p) (hg : Continuous g) : Continuous (movedBoundary i p g) := by
  let f : ℝ × Circle → TrineLevel × Circle := fun v ↦ (p v.1, v.2)
  have hf : Continuous f := (hp.comp continuous_fst).prodMk continuous_snd
  have hB := (continuous_basedBoundary i).comp hf
  have hP := projectiveTrineHomeomorph.symm.continuous.comp hB
  exact hg.comp (continuous_fst.prodMk hP)

private theorem contMDiff_movedBoundary_exp (i : Fin 3) (p : ℝ → TrineLevel) (g : ℝ × P → P)
    (hp : ContMDiff 𝓘(ℝ) Iₚ ∞ p) (hg : ContMDiff (𝓘(ℝ).prod Iₚ) Iₚ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) Iₚ ∞ (fun v : ℝ × ℝ ↦ movedBoundary i p g (v.1, Circle.exp v.2)) := by
  let f : ℝ × ℝ → TrineLevel × ℝ := fun v ↦ (p v.1, v.2)
  have hf : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) ((Iₚ).prod 𝓘(ℝ)) ∞ f :=
    (hp.comp contMDiff_fst).prodMk contMDiff_snd
  have hB := (contMDiff_basedBoundary_exp i).comp hf
  have hP := contMDiff_projectiveTrineHomeomorph_symm.comp hB
  have hM : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) Iₚ ∞
      (fun v : ℝ × ℝ ↦ movedBoundary i p g (v.1, Circle.exp v.2)) :=
    hg.comp (contMDiff_fst.prodMk hP)
  have hprod : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun v : ℝ × ℝ ↦ (v.1, v.2)) := contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
  exact hM.comp hprod

/-- For the fixed product structure every smooth small ordinary deformation
retains a singleton first incidence in each actual integral diagonal class.
The statement concerns the complete two-marked quotient in this degree. -/
theorem ordinaryProductFirstIncidence_eventually_card_one (i : Fin 3)
    (p : ℝ → TrineLevel) (hp : ContMDiff 𝓘(ℝ) Iₚ ∞ p) (hp₀ : p 0 = axialBasePoint)
    (g : ℝ × P → P) (hg : ContMDiff (𝓘(ℝ).prod Iₚ) Iₚ ∞ g)
    (hg₀ : ∀ x, g (0, x) = x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Nat.card (OrdinaryProductFirstIncidence i (p t) (fun x ↦ g (t, x))) = 1 := by
  let C := movedBoundary i p g
  let E := fun v : ℝ × ℝ ↦ C (v.1, Circle.exp v.2)
  have hbase (w : Circle) : C (0, w) = projectiveTrineHomeomorph.symm (axialBoundary i w) := by
    change g (0, projectiveTrineHomeomorph.symm (basedBoundary i (p 0) w)) = _
    rw [hp₀, hg₀, basedBoundary_axialBase]
  have hC : Continuous C := continuous_movedBoundary i p g hp.continuous hg.continuous
  have hE : ContMDiff 𝓘(ℝ, ℝ × ℝ) Iₚ ∞ E := contMDiff_movedBoundary_exp i p g hp hg
  obtain ⟨s, hs₀, hs, hloc⟩ := eventual_scalar_firstIncidence i E hE (fun r ↦ hbase (Circle.exp r))
  rw [nhds_prod_eq] at hloc
  obtain ⟨T, hT, V, hV, hl⟩ := Filter.mem_prod_iff.1 hloc
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  let U : Set Circle := phaseAngle ⁻¹' ball Real.pi r
  have hU : U ∈ 𝓝 (-1 : Circle) := continuousAt_phaseAngle
    (by rw [phaseAngle_antipode]; exact isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨W, hWU, hWo, hW⟩ := _root_.mem_nhds_iff.1 hU
  have hnear := eventually_phase_in_neighbourhood i C hC hbase hWo hW
  have hsV : ∀ᶠ t in 𝓝 (0 : ℝ), s t ∈ V :=
    hs (by rwa [hs₀])
  have hsne : ∀ᶠ t in 𝓝 (0 : ℝ), Circle.exp (s t) ≠ 1 := by
    apply (Circle.exp.continuous.continuousAt.comp hs).eventually_ne
    change Circle.exp (s 0) ≠ 1
    rw [hs₀, phase_pi]
    intro he
    have hc := congrArg (fun w : Circle ↦ (w : ℂ)) he
    norm_num at hc
  filter_upwards [hT, hnear, hsV, hsne] with t ht hwt hst hphase
  let w₀ : TriangleSecondMark := ⟨Circle.exp (s t), hphase⟩
  have hselect : ShearStableOne (C (t, w₀.val)) :=
    (hl (show (t, s t) ∈ T ×ˢ V from ⟨ht, hst⟩)).2 rfl
  let u₀ : OrdinaryProductFirstIncidence i (p t) (fun x ↦ g (t, x)) :=
    ⟨triangleTwoMarkedOrbit i (p t) w₀, by
      rw [secondEvaluation_eq_based, triangleTwoMarkedFibreEquiv_orbit]
      exact hselect⟩
  let Uq : Unique (OrdinaryProductFirstIncidence i (p t) (fun x ↦ g (t, x))) :=
    { default := u₀
      uniq := fun u ↦ by
        let w := triangleTwoMarkedFibreEquiv i (p t) u.val
        have hinc : ShearStableOne (C (t, w.val)) := by
          have h := u.property
          rwa [secondEvaluation_eq_based] at h
        have hwV : phaseAngle w.val ∈ V := hrV (hWU (hwt w.val hinc))
        have hEq : s t = phaseAngle w.val :=
          (hl (show (t, phaseAngle w.val) ∈ T ×ˢ V from ⟨ht, hwV⟩)).1 (by
            change ShearStableOne (C (t, Circle.exp (phaseAngle w.val)))
            rwa [phaseAngle_exp])
        apply Subtype.ext
        apply (triangleTwoMarkedFibreEquiv i (p t)).injective
        rw [triangleTwoMarkedFibreEquiv_orbit]
        exact Subtype.ext ((phaseAngle_exp w.val).symm.trans (congrArg Circle.exp hEq.symm)) }
  let := Uq
  simp

end JainFirst.PaperFaithful.Pearl2.Incidence
