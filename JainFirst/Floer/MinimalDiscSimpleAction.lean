module

public import JainFirst.Floer.MinimalDiscSourceAction
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# The genuine source action preserves the simple-disc stratum

Every closed-disc automorphism restricts to an actual homeomorphism of its
interior. Its differential is injective there, and both the immersed condition
and the whole-closed-source singleton fibre condition transport through it.
Consequently the native simplicity condition is invariant under source change.
No differentiable action on the ambient Sobolev mapping space is asserted.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DiscAutomorphism

/-- The actual topological source change on the open native disc. -/
@[expose] def interiorHomeomorph (f : DiscAutomorphism) : openDisc ≃ₜ openDisc where
  toFun := fun z ↦ ⟨f.toFun z, f.interior z.property⟩
  invFun := fun z ↦ ⟨f.invFun z, f.interior_inv z.property⟩
  left_inv := fun z ↦ Subtype.ext (f.inverse.1 (ball_subset_closedBall z.property))
  right_inv := fun z ↦ Subtype.ext (f.inverse.2 (ball_subset_closedBall z.property))
  continuous_toFun :=
    (f.continuous.mono ball_subset_closedBall).domRestrict.subtype_mk _
  continuous_invFun :=
    (f.continuous_inv.mono ball_subset_closedBall).domRestrict.subtype_mk _

/-- The genuine biholomorphic source change has nonzero complex derivative. -/
theorem deriv_ne_zero (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ openDisc) :
    deriv f.toFun z ≠ 0 := by
  have hf := (f.holomorphic z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hg := (f.holomorphic_inv (f.toFun z) (f.interior hz)).differentiableAt
    (isOpen_ball.mem_nhds (f.interior hz))
  have hd := hg.hasDerivAt.comp z hf.hasDerivAt
  have he : (fun w ↦ f.invFun (f.toFun w)) =ᶠ[𝓝 z] id := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact f.inverse.1 (ball_subset_closedBall hw)
  have hone := (hd.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id z)
  intro hzero
  simp [hzero] at hone

/-- Injectivity is for the literal real manifold differential of the source map. -/
theorem injective_mfderiv (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ openDisc) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.toFun z) := by
  have hf := (f.holomorphic z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hf' := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hm (w : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.toFun z w = deriv f.toFun z * w := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ f.toFun z w = _
    rw [hf'.fderiv]
    exact mul_comm _ _
  change Injective (fun w : ℂ ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.toFun z w)
  intro a b hab
  exact mul_left_cancel₀ (f.deriv_ne_zero hz) ((hm a).symm.trans (hab.trans (hm b)))

end DiscAutomorphism

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {L : Set M} {u : Disc I L}

/-- Native immersed singleton-fibre points transport through the entire closed
source change, not merely through a locally injective parametrization. -/
theorem Disc.interiorInjectivePoint_reparametrize (u : Disc I L) (f : DiscAutomorphism)
    {z : ℂ} (hz : z ∈ openDisc) (hu : f.toFun z ∈ u.interiorInjectivePoints) :
    z ∈ (u.reparametrize f).interiorInjectivePoints := by
  have hfd := (f.holomorphic z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hclosed : closedDisc ∈ 𝓝 (f.toFun z) :=
    mem_of_superset (isOpen_ball.mem_nhds (f.interior hz)) ball_subset_closedBall
  have hud := (u.smooth (f.toFun z) (ball_subset_closedBall (f.interior hz))).contMDiffAt hclosed
  have hc := mfderiv_comp z (hud.mdifferentiableAt (by simp))
    (hfd.restrictScalars ℝ).mdifferentiableAt
  refine ⟨hz, ?_, ?_⟩
  · change Injective (mfderiv 𝓘(ℝ, ℂ) I (u ∘ f.toFun) z)
    rw [hc]
    exact hu.2.1.comp (f.injective_mfderiv hz)
  · intro w hw h
    have he : f.toFun w = f.toFun z := hu.2.2 _ (f.mapsTo_closed hw) h
    exact f.inverse.1.injOn hw (ball_subset_closedBall hz) he

/-- The source action preserves the actual native simple-disc stratum. -/
theorem Disc.Simple.reparametrize (hu : u.Simple) (f : DiscAutomorphism) :
    (u.reparametrize f).Simple := by
  have hd : Dense {z : openDisc | (z : ℂ) ∈ (u.reparametrize f).interiorInjectivePoints} :=
    (hu.dense_interiorInjectivePoints.preimage f.interiorHomeomorph.isOpenMap).mono
      (fun z hz ↦ u.interiorInjectivePoint_reparametrize f z.property hz)
  intro z hz
  rw [mem_closure_iff_nhds]
  intro W hW
  have hW' : (Subtype.val ⁻¹' W : Set openDisc) ∈ 𝓝 (⟨z, hz⟩ : openDisc) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hW
  obtain ⟨w, hwW, hw⟩ := mem_closure_iff_nhds.1 (hd (⟨z, hz⟩ : openDisc)) _ hW'
  exact ⟨w, hwW, hw⟩

end JainFirst.Floer
