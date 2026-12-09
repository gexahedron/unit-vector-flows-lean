module

public import JainFirst.PaperFaithful.Pearl2.TrineActualStableTrace
public import JainFirst.PaperFaithful.Pearl2.RealIncidencePersistence
import all JainFirst.PaperFaithful.Pearl2.TrineActualStableTrace
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstCount
import all JainFirst.Floer.Disc
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The unique second mark on nearby normalized physical trine discs. -/

public noncomputable section

open Complex Filter Function Manifold Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

omit [NormedSpace ℝ T] in
private theorem normalReference_read (i : Fin 3) (e : T × P → P)
    (he₀ : ∀ p, e (0, p) = p) (θ : ℝ) :
    movedDiscBoundaryNormal e 0 (axialDisc i).map.val θ =
      affineChart (3 : Fin 4) (projectiveTrineHomeomorph.symm (axialBoundary i (Circle.exp θ))) (0 : Fin 3) := by
  unfold movedDiscBoundaryNormal movedDiscBoundary
  rw [he₀, axialBoundary_eval]

/-- Every sufficiently late normalized source has exactly one
boundary point imposing the moved stable-one cut. The point is
distinct from the marked first source point. -/
theorem eventually_existsUnique_movedDiscBoundary_cut (i : Fin 3)
    (e : T × P → P) (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ e) (he₀ : ∀ p, e (0, p) = p)
    (t : ℕ → T) (ht : Tendsto t atTop (𝓝 0)) (u : ℕ → Disc triangleModel triangle)
    (hu : ∀ᶠ n in atTop, MapsTo (u n) closedDisc (axialAffineChart i).source)
    (hjets : ∀ j, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ j (axialAffineChart i ∘ u n) closedDisc)
      (iteratedFDerivWithin ℝ j (triangleDiscCoordinates i) closedDisc) atTop closedDisc) :
    ∀ᶠ n in atTop, ∃! w : Circle, w ≠ 1 ∧ ShearStableOne (movedDiscBoundary e (t n) (u n) w) := by
  let f₀ := movedDiscBoundaryNormal e 0 (axialDisc i).map.val
  let f (n : ℕ) := movedDiscBoundaryNormal e (t n) (u n)
  obtain ⟨r, hr, hf₀C, hf₀, hf, hv, hd⟩ :=
    movedDiscBoundaryNormal_tendsto_C1 i e he he₀ t ht u hu hjets
  have hzero : f₀ Real.pi = 0 := by
    change movedDiscBoundaryNormal e 0 (axialDisc i).map.val Real.pi = 0
    rw [normalReference_read i e he₀, phase_pi]
    exact (shearStableOne_iff_affineNormal_zero _ (axialBoundary_antipode_mem_normalNeighbourhood i)).1
      ((axialBoundary_mem_shearStableOne_iff i (-1)).2 rfl)
  have hder : deriv f₀ Real.pi ≠ 0 := by
    have h : HasDerivAt f₀ (-normalFactor i / 2) Real.pi := by
      convert hasDerivAt_axialBoundary_affineNormal i using 1
      exact funext (normalReference_read i e he₀)
    rw [h.deriv]
    exact axialBoundary_affineNormal_derivative_ne_zero i
  have hC : ContinuousAt (deriv f₀) Real.pi :=
    (hf₀C.derivWithin (m := 0) (by simp)).continuousAt
  obtain ⟨ρ, hρ, hρr, hroot⟩ := eventually_unique_real_incidence_of_uniformC1 hr hzero hder hC hf₀
    (hf.mono fun _ h x hx ↦ (h x hx).1) hv hd
  let I := Ioo (Real.pi - ρ) (Real.pi + ρ)
  let A : Set Circle := phaseAngle ⁻¹' I
  have hA : A ∈ 𝓝 (-1 : Circle) := continuousAt_phaseAngle
    (isOpen_Ioo.mem_nhds (show phaseAngle (-1 : Circle) ∈ I by
      rw [phaseAngle_antipode]
      exact ⟨sub_lt_self _ hρ, lt_add_of_pos_right _ hρ⟩))
  have hne : (-1 : Circle) ≠ 1 := by
    intro h
    have h' := congrArg (fun w : Circle ↦ (w : ℂ)) h
    norm_num at h'
  let W := interior (A ∩ ({1} : Set Circle)ᶜ)
  have hne' : (-1 : Circle) ∈ ({1} : Set Circle)ᶜ := by
    simpa only [mem_compl_iff, mem_singleton_iff] using hne
  have hW : (-1 : Circle) ∈ W := mem_interior_iff_mem_nhds.2
    (inter_mem hA (isClosed_singleton.isOpen_compl.mem_nhds hne'))
  have hval : TendstoUniformlyOn (fun n ↦ axialAffineChart i ∘ u n)
      (triangleDiscCoordinates i) atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hjets 0
  have hnear := eventually_movedDiscBoundary_in_any_antipode_neighbourhood i e he he₀ t ht u hu hval
    isOpen_interior hW
  have hsub : I ⊆ Icc (Real.pi - r) (Real.pi + r) := fun _ hx ↦
    ⟨(sub_le_sub_left hρr _).trans hx.1.le, hx.2.le.trans (add_le_add_right hρr _)⟩
  filter_upwards [hf, hroot, hnear] with n hns hnr hWn
  obtain ⟨θ, hθ, huθ⟩ := hnr
  let w := Circle.exp θ
  have hcut : ShearStableOne (movedDiscBoundary e (t n) (u n) w) :=
    (shearStableOne_iff_affineNormal_zero _ (hns θ (hsub hθ.1)).2).2 hθ.2
  refine ⟨w, ⟨?_, hcut⟩, ?_⟩
  · simpa only [mem_compl_iff, mem_singleton_iff] using (interior_subset (hWn w hcut)).2
  intro w' hw'
  have hθ' : phaseAngle w' ∈ I := (interior_subset (hWn w' hw'.2)).1
  have hcut' : f n (phaseAngle w') = 0 := by
    change affineChart (3 : Fin 4)
      (movedDiscBoundary e (t n) (u n) (Circle.exp (phaseAngle w'))) (0 : Fin 3) = 0
    have hs : ShearStableOne (movedDiscBoundary e (t n) (u n) (Circle.exp (phaseAngle w'))) := by
      rw [phaseAngle_exp]
      exact hw'.2
    exact (shearStableOne_iff_affineNormal_zero _ (hns (phaseAngle w') (hsub hθ')).2).1 hs
  exact (phaseAngle_exp w').symm.trans (congrArg Circle.exp (huθ _ ⟨hθ', hcut'⟩))

end JainFirst.PaperFaithful.Pearl2.Incidence
