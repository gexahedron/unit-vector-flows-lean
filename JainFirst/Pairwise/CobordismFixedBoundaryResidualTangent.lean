module

public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalResidualTransport

/-! A zero of the physical tube residual has ambient derivative in the
physical tangent range, even when the off-centre tube moves that range. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {B E W V M H : Type}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "IB" => 𝓘(ℝ, B × E)
local notation "IW" => 𝓘(ℝ, W)

/-- At the zero, the moving normalizer projection contributes no term.
The residual derivative is fixed by the centre tangent projection. -/
theorem tubeAmbientResidual_derivative_fixed_by_centre_projection
    (i : SmoothEmbedding I IW ∞ M W) (n : W → M)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    {U : Set W} (hU : IsOpen U) (hn : ContMDiffOn IW I ∞ n U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse n i)
    {Γ : B × E → M} (z s w : B) (t : ℝ)
    (hΓ : ContMDiffAt IB I ∞ Γ (z,0))
    (hNear : ∀ᶠ v : E in 𝓝 0, MDifferentiableAt IB I Γ (z,v))
    (L : E →L[ℝ] W)
    (hL : HasFDerivAt (tubeAmbientResidual (⇑i ∘ Γ)
      (fun a ↦ spatialAmbientStructure i n J (t,a)) z s w) L 0)
    (hzero : tubeAmbientResidual (⇑i ∘ Γ)
      (fun a ↦ spatialAmbientStructure i n J (t,a)) z s w (0 : E) = 0) :
    L = (fderiv ℝ (⇑i ∘ n) (i (Γ (z,0)))).comp L := by
  let R : E → W := tubeAmbientResidual (⇑i ∘ Γ)
    (fun a ↦ spatialAmbientStructure i n J (t,a)) z s w
  let P (v : E) := fderiv ℝ (⇑i ∘ n) (i (Γ (z,v)))
  have he : (fun v ↦ P v (R v)) =ᶠ[𝓝 0] R := by
    filter_upwards [hNear] with v hv
    let y := Γ (z,v)
    rw [show R v = _ from tubeAmbientResidual_embedded_eq i n J hU hn hdom hleft s w t hv]
    exact (embeddedTransport_fderiv_apply_tangent i i n id contMDiff_id
      hU hn hdom hleft y _).trans (by rw [mfderiv_id]; rfl)
  have hy : i (Γ (z,0)) ∈ U := hdom (mem_univ _)
  have hn' := (hn _ hy).contMDiffAt (hU.mem_nhds hy)
  have hnorm : ContDiffAt ℝ ∞ (⇑i ∘ n) (i (Γ (z,0))) :=
    (i.contMDiff.contMDiffAt.comp _ hn').contDiffAt
  have hΓ' : ContDiffAt ℝ ∞ (fun v : E ↦ i (Γ (z,v))) 0 :=
    (i.contMDiff.contMDiffAt.comp _ (hΓ.comp (0 : E)
      ((contDiffAt_const.prodMk contDiffAt_id).contMDiffAt))).contDiffAt
  have hP : DifferentiableAt ℝ P 0 :=
    (((hnorm.fderiv_right (m := ∞) (by simp)).comp 0 hΓ').differentiableAt (by simp))
  change HasFDerivAt R L 0 at hL
  change R 0 = 0 at hzero
  have h := hP.hasFDerivAt.clm_apply hL
  rw [hzero, map_zero, add_zero] at h
  exact hL.unique (h.congr_of_eventuallyEq he.symm)

omit [IsManifold I ∞ M] in
/-- A derivative fixed by the geometric centre projection has an exact
factorization through any specified frame of that same tangent space. -/
theorem derivative_factor_of_centre_projection
    (i : SmoothEmbedding I IW ∞ M W) (n : W → M)
    {U : Set W} (hU : IsOpen U) (hn : ContMDiffOn IW I ∞ n U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse n i)
    (y : M) (e : E ≃L[ℝ] TangentSpace I y) (L : E →L[ℝ] W)
    (hL : L = (fderiv ℝ (⇑i ∘ n) (i y)).comp L) :
    ∃ S : E →L[ℝ] E,
      L = ((mfderiv I IW i y).comp e.toContinuousLinearMap).comp S := by
  have hy : i y ∈ U := hdom (mem_univ y)
  have hnd := ((hn _ hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hh := mfderiv_comp (i y) (i.contMDiff.mdifferentiableAt (by simp)) hnd
  rw [mfderiv_eq_fderiv, hleft y] at hh
  let N : W →L[ℝ] TangentSpace I y := mfderiv IW I n (i y)
  refine ⟨e.symm.toContinuousLinearMap.comp (N.comp L), hL.trans ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hh' := congrArg (fun A : W →L[ℝ] W ↦ A (L v)) hh
  change fderiv ℝ (⇑i ∘ n) (i y) (L v) = mfderiv I IW i y (N (L v)) at hh'
  change fderiv ℝ (⇑i ∘ n) (i y) (L v) = mfderiv I IW i y (e (e.symm (N (L v))))
  simpa only [e.apply_symm_apply] using hh'

/-- If the centre of a physical tube is an actual zero-Hamiltonian
strip, its compact ambient residual already vanishes before readout. -/
theorem tubeAmbientResidual_zero_of_actual_strip
    {σ : SmoothTwoForm I M} {A : StripData σ}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (w : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (i : SmoothEmbedding I IW ∞ M W) (n : W → M)
    {U : Set W} (hU : IsOpen U) (hn : ContMDiffOn IW I ∞ n U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse n i)
    {Γ : (ℝ × ℝ) × E → M} (z : ℝ × ℝ) (hz : z ∈ openStrip)
    (hΓ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) I Γ (z,0))
    (hΓ₀ : ∀ y, Γ (y,0) = stripMap w.map y) :
    tubeAmbientResidual (⇑i ∘ Γ)
      (fun a ↦ spatialAmbientStructure i n A.complexStructure (z.2,a)) z (1,0) (0,1) (0 : E) = 0 := by
  let ψ : ℝ × ℝ → (ℝ × ℝ) × E := fun y ↦ (y,0)
  have heψ : Γ ∘ ψ = stripMap w.map := funext hΓ₀
  have hdψ : HasFDerivAt ψ ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod 0) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : E) z)
  have hD (v : ℝ × ℝ) :
      mfderiv 𝓘(ℝ, (ℝ × ℝ) × E) I Γ (z,0) (v,0) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap w.map) z v := by
    have hh := mfderiv_comp_apply z hΓ hdψ.differentiableAt.mdifferentiableAt v
    rw [heψ, mfderiv_eq_fderiv, hdψ.fderiv] at hh
    exact hh.symm
  rw [tubeAmbientResidual_embedded_eq i n A.complexStructure hU hn hdom hleft _ _ _ hΓ,
    hD, hD]
  have hw := w.equation z hz
  rw [stripTimeDerivative, show (fun x ↦ A.hamiltonian (z.2,x)) = fun _ ↦ 0 from
    funext (hZero z.2), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero] at hw
  rw [hΓ₀ z, hw, map_zero]

/-- For a genuine smooth physical tube and smooth local normalizer, the
compact ambient residual is differentiable at its centre. -/
theorem tubeAmbientResidual_differentiableAt_of_physical_tube [FiniteDimensional ℝ W]
    (i : SmoothEmbedding I IW ∞ M W) (n : W → M)
    (J : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ) ℝ ⊤)
    {U : Set W} (hU : IsOpen U) (hn : ContMDiffOn IW I ∞ n U)
    (hdom : MapsTo i univ U) {Γ : (ℝ × ℝ) × E → M} (z s w : ℝ × ℝ) (t : ℝ)
    (hΓ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E) I ∞ Γ (z,0)) :
    DifferentiableAt ℝ (tubeAmbientResidual (⇑i ∘ Γ)
      (fun a ↦ spatialAmbientStructure i n J (t,a)) z s w) (0 : E) := by
  let y := i (Γ (z,0))
  have hy : (t,y) ∈ (univ : Set ℝ) ×ˢ U := ⟨mem_univ _, hdom (mem_univ _)⟩
  have hJ := ((contDiffOn_spatialAmbientStructure i n J hU i.contMDiff hn _ hy).contDiffAt
    ((isOpen_univ.prod hU).mem_nhds hy)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  exact tubeAmbientResidual_differentiableAt z s w
    (i.contMDiff.contMDiffAt.comp _ hΓ).contDiffAt hJ

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_derivative_fixed_by_centre_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_derivative_fixed_by_centre_projection

/-- info: 'JainFirst.Pairwise.derivative_factor_of_centre_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.derivative_factor_of_centre_projection

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_zero_of_actual_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_zero_of_actual_strip

/-- info: 'JainFirst.Pairwise.tubeAmbientResidual_differentiableAt_of_physical_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.tubeAmbientResidual_differentiableAt_of_physical_tube
