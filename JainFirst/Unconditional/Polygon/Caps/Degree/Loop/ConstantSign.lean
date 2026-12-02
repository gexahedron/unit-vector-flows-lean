module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.PairingDegree
public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison

/-!
# Frames of a fixed plane along a connected family keep their orientation (CD-5, step P, generic part)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h: an orientation transported continuously inside a fixed
real plane does not change. For a continuous family `F t` of injective real frames whose ranges lie in the range of a
fixed injective frame `B`, the change `P t` with `F t = B ∘ P t` has determinant of constant sign on a preconnected
parameter space (`exists_pos_of_continuous_frames`).
-/

public noncomputable section

open Function Module Set

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]

/-- **Constant orientation of a continuous family of frames of a fixed plane.** -/
theorem exists_pos_of_continuous_frames (B : (ι → ℝ) →ₗ[ℝ] V) (hB : Injective B)
    (F : T → (ι → ℝ) →L[ℝ] V) (hF : Continuous F) (hinj : ∀ t, Injective (F t))
    (hrange : ∀ t, LinearMap.range (F t : (ι → ℝ) →ₗ[ℝ] V) ≤ LinearMap.range B) (s t : T)
    (hs : ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (F s : (ι → ℝ) →ₗ[ℝ] V) = B ∘ₗ P ∧ 0 < LinearMap.det P) :
    ∃ P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (F t : (ι → ℝ) →ₗ[ℝ] V) = B ∘ₗ P ∧ 0 < LinearMap.det P := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective B (LinearMap.ker_eq_bot.2 hB)
  let πc : V →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap π
  let Q : T → (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := fun r ↦ π ∘ₗ (F r : (ι → ℝ) →ₗ[ℝ] V)
  have hQ : ∀ r, (F r : (ι → ℝ) →ₗ[ℝ] V) = B ∘ₗ Q r := by
    intro r
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨y, hy⟩ := hrange r (LinearMap.mem_range_self _ v)
    have hy' : F r v = B y := hy.symm
    change F r v = B (π (F r v))
    rw [hy']
    change B y = B ((π ∘ₗ B) y)
    rw [hπ, LinearMap.id_apply]
  have hQinj : ∀ r, Injective (Q r) := by
    intro r v w h
    apply hinj r
    have h' := congrArg B h
    have e1 : B (Q r v) = F r v := (LinearMap.congr_fun (hQ r) v).symm
    have e2 : B (Q r w) = F r w := (LinearMap.congr_fun (hQ r) w).symm
    rw [e1, e2] at h'
    exact h'
  have hdet : ∀ r, LinearMap.det (Q r) ≠ 0 := by
    intro r
    have hu : IsUnit (Q r) := (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 (hQinj r))
    exact (LinearMap.isUnit_det _ hu).ne_zero
  have hcont : Continuous fun r ↦ LinearMap.det (Q r) := by
    have hmat : Continuous fun r ↦ LinearMap.toMatrix' (Q r) := by
      refine continuous_matrix fun i j ↦ ?_
      have : (fun r ↦ LinearMap.toMatrix' (Q r) i j) = fun r ↦ πc (F r (Pi.single j 1)) i := by
        funext r
        rw [LinearMap.toMatrix'_apply]
        rfl
      rw [this]
      exact (continuous_apply i).comp (πc.continuous.comp
        ((ContinuousLinearMap.apply ℝ V (Pi.single j 1 : ι → ℝ)).continuous.comp hF))
    have := hmat.matrix_det
    simpa only [LinearMap.det_toMatrix'] using this
  obtain ⟨P, hP, hPdet⟩ := hs
  have hPQ : P = Q s := by
    refine LinearMap.ext fun v ↦ hB ?_
    rw [← LinearMap.comp_apply B P, ← hP, hQ s, LinearMap.comp_apply]
  have hpos := Native.StripAnalysis.mul_pos_of_continuous_ne_zero hcont hdet s t
  refine ⟨Q t, hQ t, ?_⟩
  rw [hPQ] at hPdet
  by_contra h
  rw [not_lt] at h
  have : LinearMap.det (Q s) * LinearMap.det (Q t) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hPdet.le h
  linarith

end JainFirst.Unconditional.Polygon.Caps.Degree
