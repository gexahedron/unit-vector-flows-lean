module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Coefficients
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Analysis.Normed.Module.Alternating.Curry

/-! Continuity of the energy density in the parameter and the whole first
jet. In the middle of a long neck the perturbation decays but can remain
nonzero on a fixed window. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.CompactRelativeLevels

open Floer StripCompactness ContinuationCentralEquationPassage
  CompactHomotopyEquationPassage Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "Par" => (ℝ × R2)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ) IR)
local notation "Jet" => ((Par × E) × (R2 →L[ℝ] E))

def familyJet (F : SmoothFamily form) (a : M) (p : Jet) : ℝ :=
  ContinuousAlternatingMap.flatL ℝ E ℝ
    (RoughForm.inChartAt (form : RoughForm I M ℝ 2) a p.1.2)
    (p.2 (1, 0))
    (p.2 (0, 1) - form.hamiltonianVectorFieldInChartAt a
      (fun z x ↦ (F.data p.1.1.1).hamiltonian (z,x)) (p.1.1.2,p.1.2))

theorem familyJet_agrees (F : SmoothFamily form) (a : M)
    {D : ContinuationData form} {b : ℝ} {w : R2 → M} {q z : R2}
    (h : AgreesAt D (F.data b) q z) (hw : MDifferentiableAt IR I w q)
    (hc : w q ∈ (extChartAt I a).source) :
    familyJet F a (((b,z),extChartAt I a (w q)),fderiv ℝ (extChartAt I a ∘ w) q) =
      continuationLimitDensity D w q := by
  refine Eq.trans ?_ (centralChartJetDensity_eq_intrinsic (D := D) a hw hc)
  rw [familyJet,centralChartJetDensity,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply,
    SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
  dsimp only
  rw [show (fun x ↦ (F.data b).hamiltonian (z,x)) = fun x ↦ D.hamiltonian (q,x)
    from funext fun x ↦ (h.1 x).symm]

variable [FiniteDimensional ℝ E]

theorem familyJet_continuous (F : SmoothFamily form) (hω : form.IsNondegenerate) (a : M) :
    ContinuousOn (familyJet F a) ((univ ×ˢ (extChartAt I a).target) ×ˢ univ) := by
  let e := trivializationAt E (TangentSpace I) a
  let K := fun (q : Par) (x : M) ↦ F.hamiltonian (q,x)
  have hK : ContMDiff ((IP).prod I) 𝓘(ℝ) ((∞ : WithTop ℕ∞) + 1) (uncurry K) :=
    F.hamiltonian.contMDiff.of_le (by simp)
  have hX := hω.contMDiff_hamiltonianVectorField_uncurry (J := IP) (n := ∞) (by simp) hK
  have hG : ContMDiffOn ((IP).prod I) 𝓘(ℝ, E) ∞
      (fun q : Par × M ↦ e.continuousLinearMapAt ℝ q.2
        (form.hamiltonianVectorField (K q.1) q.2)) (Prod.snd ⁻¹' e.baseSet) := by
    have h := (e.contMDiffOn_iff (IM := (IP).prod I) (n := ∞)
      (f := fun q : Par × M ↦ (⟨q.2,
        form.hamiltonianVectorField (K q.1) q.2⟩ : TangentBundle I M))
      (s := Prod.snd ⁻¹' e.baseSet) fun q hq ↦ e.mem_source.2 hq).1 hX.contMDiffOn
    exact h.2.congr fun q hq ↦ e.continuousLinearMapAt_apply_of_mem (R := ℝ) hq _
  have hx : ContinuousOn
      (fun p : Par × E ↦ form.hamiltonianVectorFieldInChartAt a
        (fun z x ↦ (F.data p.1.1).hamiltonian (z,x)) (p.1.2,p.2))
      (univ ×ˢ (extChartAt I a).target) := by
    have ht : ContinuousOn (fun p : Par × E ↦ (p.1,(extChartAt I a).symm p.2))
        (univ ×ˢ (extChartAt I a).target) :=
      continuousOn_fst.prodMk ((continuousOn_extChartAt_symm a).comp
        continuousOn_snd (fun _ hp ↦ hp.2))
    refine (hG.continuousOn.comp ht (fun _ hp ↦
      TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.2)).congr ?_
    intro z _
    dsimp only [comp_apply]
    rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
    rfl
  have hform : ContinuousOn
      (fun p : Jet ↦ ContinuousAlternatingMap.flatL ℝ E ℝ
        (RoughForm.inChartAt (form : RoughForm I M ℝ 2) a p.1.2))
      ((univ ×ˢ (extChartAt I a).target) ×ˢ univ) :=
    (ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
    ((form.isSmoothForm.continuousOn_inChartAt a).comp continuousOn_fst.snd
      (fun _ hp ↦ hp.1.2))
  exact (hform.clm_apply (continuousOn_snd.clm_apply continuousOn_const)).clm_apply
    ((continuousOn_snd.clm_apply continuousOn_const).sub
      (hx.comp continuousOn_fst (fun _ hp ↦ hp.1)))

end JainFirst.Unconditional.CompactRelativeLevels
