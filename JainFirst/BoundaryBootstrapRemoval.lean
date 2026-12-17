module

public import JainFirst.BoundaryBootstrap
public import JainFirst.CompactnessG3cGlobalRemoval
public import JainFirst.CompactnessG3cBoundarySmooth
public import JainFirst.RelativePrimitive
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Smooth removal after a continuous Lagrangian boundary filling

The boundary elliptic bootstrap applies in the Euclidean adapted charts used by
`CompactnessG3cGlobalRemoval`. It supplies every finite local Sobolev order and, in
particular, the four derivatives needed by the existing classical filling theorem.
No boundary Sobolev estimate is assumed in the removal results of this file.
The compact closed-form theorem uses `RelativePrimitive` to supply the puncture limit.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

private def boundaryReflection (n : ℕ) : BoundaryCoordinates n ≃ₗᵢ[ℝ] BoundaryCoordinates n :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ _)
    (LinearIsometryEquiv.neg ℝ)

private theorem boundaryReflection_ofLp {n : ℕ} (v : BoundaryCoordinates n) :
    (boundaryReflection n v).ofLp = (v.ofLp.1, -v.ofLp.2) := rfl

/-- A continuous weak half-plane solution in adapted Euclidean coordinates gains one
Sobolev order beyond the differentiability order of its almost complex structure. -/
theorem memWkpLoc_boundaryCoordinates_of_isWeakCauchyRiemannOn
    {n ℓ : ℕ} {Ω : Opens ℂ} {p : ENNReal}
    {u : ℂ → BoundaryCoordinates n}
    {A : BoundaryCoordinates n → BoundaryCoordinates n →L[ℝ] BoundaryCoordinates n}
    {W : Set (BoundaryCoordinates n)} (hp : 2 < p) (hpTop : p ≠ ⊤)
    (hW : IsOpen W) (hA : ContDiffOn ℝ ℓ A W)
    (huW : MapsTo u ((Ω : Set ℂ) ∩ boundaryHalfPlane) W)
    (hA2 : ∀ x ∈ W, ∀ v, A x (A x v) = -v)
    (huL : ∀ s : ℝ, (s : ℂ) ∈ Ω → u s ∈ boundaryPlane n)
    (hstd : ∀ x ∈ W ∩ boundaryPlane n, A x = boundaryStandardComplex n)
    (hw : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ boundaryHalfPlane) (fun _ ↦ A) 0 u) :
    MemWkpLoc p ((Ω : Set ℂ) ∩ boundaryHalfPlane) (ℓ + 1) u := by
  let R := boundaryReflection n
  have hR : Function.Involutive R := fun v ↦ by
    apply WithLp.ofLp_injective (p := 2)
    simp only [R, boundaryReflection_ofLp, neg_neg]
  have huR (s : ℝ) (hs : (s : ℂ) ∈ Ω) : R (u s) = u s := by
    apply WithLp.ofLp_injective (p := 2)
    have hzero := mem_boundaryPlane.mp (huL s hs)
    change ((u s).ofLp.1, -(u s).ofLp.2) = (u s).ofLp
    apply Prod.ext
    · rfl
    · simp only [hzero, neg_zero]
  have hJR (s : ℝ) (hs : (s : ℂ) ∈ Ω) (v : BoundaryCoordinates n) :
      R (A (u s) v) = -A (u s) (R v) := by
    have hsu : u s ∈ W ∩ boundaryPlane n :=
      ⟨huW ⟨hs, by simp [boundaryHalfPlane]⟩, huL s hs⟩
    rw [hstd _ hsu]
    apply WithLp.ofLp_injective (p := 2)
    simp only [R, boundaryReflection_ofLp, boundaryStandardComplex_ofLp, WithLp.ofLp_neg,
      Prod.neg_mk, neg_neg]
  refine TauCeti.memWkpLoc_of_isWeakCauchyRiemannOn_halfPlane
    (Ω := Ω) (u := u) (J := fun _ => A) (η := 0) (ℓ := ℓ)
    (W := (univ : Set ℂ) ×ˢ W) (R := R) hp hpTop (isOpen_univ.prod hW)
    (hA.comp contDiffOn_snd fun x hx ↦ hx.1.2) contDiffOn_const
    (fun z hz ↦ ⟨mem_univ _, huW hz⟩) ?_ hR huR hJR hw
  refine (ae_restrict_iff' (Ω.isOpen.measurableSet.inter
    (isClosed_le continuous_const continuous_im).measurableSet)).2
      (.of_forall fun z hz ↦ ?_)
  exact ContinuousLinearMap.ext fun v ↦ by simp [hA2 _ (huW hz) v]

/-- In an adapted smooth Lagrangian chart, a continuous weak solution with exponent
above two has every finite local Sobolev order up to the real edge. -/
theorem memWkpLoc_boundary_of_adaptedChart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {J : SmoothAlmostComplexStructure I M} {Ω : Opens ℂ} {n : ℕ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    {u : ℂ → M} {p : ENNReal} (hp : 2 < p) (hpTop : p ≠ ⊤)
    (huψ : MapsTo u ((Ω : Set ℂ) ∩ boundaryHalfPlane) ψ.source)
    (huL : ∀ s : ℝ, (s : ℂ) ∈ Ω → ψ (u s) ∈ boundaryPlane n)
    (hstd : ∀ x ∈ ψ.target ∩ boundaryPlane n,
      J.chartPushforward ψ.toOpenPartialHomeomorph x = boundaryStandardComplex n)
    (hw : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ boundaryHalfPlane)
      (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0 (ψ ∘ u)) (k : ℕ) :
    MemWkpLoc p ((Ω : Set ℂ) ∩ boundaryHalfPlane) k (ψ ∘ u) := by
  have hmap : MapsTo (ψ ∘ u) ((Ω : Set ℂ) ∩ boundaryHalfPlane) ψ.target :=
    fun _ hz ↦ ψ.map_source (huψ hz)
  have hA : ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target :=
    J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hA2 (x : BoundaryCoordinates n) (hx : x ∈ ψ.target) (v : BoundaryCoordinates n) :
      J.chartPushforward ψ.toOpenPartialHomeomorph x
        (J.chartPushforward ψ.toOpenPartialHomeomorph x v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
        ψ.toOpenPartialHomeomorph hx (ψ.mdifferentiableAt (by simp) (ψ.map_target hx))
        (ψ.symm.mdifferentiableAt (by simp) hx) v
  exact (memWkpLoc_boundaryCoordinates_of_isWeakCauchyRiemannOn
    (ℓ := k) hp hpTop ψ.open_target (hA.of_le (by simp)) hmap hA2 huL hstd hw).of_succ

/-- The boundary regularity criterion in an adapted Lagrangian chart needs only the
continuous weak equation and its real trace; its `W^{4,p}` premise follows from ellipticity. -/
theorem contMDiffOn_boundary_of_adaptedChart
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {J : SmoothAlmostComplexStructure I M} {Ω : Opens ℂ} {n : ℕ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    {u : ℂ → M} {p : ENNReal} (hp : 2 < p) (hpTop : p ≠ ⊤)
    (huψ : MapsTo u ((Ω : Set ℂ) ∩ boundaryHalfPlane) ψ.source)
    (huL : ∀ s : ℝ, (s : ℂ) ∈ Ω → ψ (u s) ∈ boundaryPlane n)
    (hstd : ∀ x ∈ ψ.target ∩ boundaryPlane n,
      J.chartPushforward ψ.toOpenPartialHomeomorph x = boundaryStandardComplex n)
    (hw : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ boundaryHalfPlane)
      (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0 (ψ ∘ u)) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u ((Ω : Set ℂ) ∩ boundaryHalfPlane) ∧
      ∀ z ∈ (Ω : Set ℂ) ∩ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)) := by
  have hs (k : ℕ) := memWkpLoc_boundary_of_adaptedChart ψ hp hpTop huψ huL hstd hw k
  have h3 := contMDiffOn_boundary_of_chart_memWkpLoc_four ψ hp huψ hw (hs 4)
  refine ⟨?_, h3.2⟩
  have hc : ContDiffOn ℝ ∞ (ψ ∘ u) ((Ω : Set ℂ) ∩ boundaryHalfPlane) := by
    apply contDiffOn_infty.2
    intro k
    obtain ⟨V, hUV, -, g, hg, hae⟩ :=
      MemWkpLoc.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (k := k) hp (hs (k + 1))
    exact (hg.mono hUV).congr (Measure.eqOn_of_ae_eq hae hw.continuousOn
      (hg.continuousOn.mono hUV) (subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen))
  have hmap : MapsTo (ψ ∘ u) ((Ω : Set ℂ) ∩ boundaryHalfPlane) ψ.target :=
    fun _ hz ↦ ψ.map_source (huψ hz)
  exact (ψ.symm.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.mpr hc) hmap).congr
    (fun _ hz ↦ (ψ.left_inv (huψ hz)).symm)

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F G}
  [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {u : ℂ → M} {x₀ : ℂ} {R : ℝ}

/-- A finite-area Lagrangian boundary puncture with a limit in the Lagrangian has a
smooth filling on a smaller half-disc, satisfying the Cauchy–Riemann equation also
at the puncture and along the straight edge. The boundary elliptic estimate is discharged. -/
theorem exists_smooth_lagrangian_boundary_filling_of_tendsto
    (hω : form.IsNondegenerate) (hJ : form.Tames J) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (hx₀ : x₀.im = 0) (hR : 0 < R)
    {q₀ : M} (hq₀ : q₀ ∈ range i)
    (hlim : Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q₀))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R)) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧
      ∃ r ∈ Ioo 0 R,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Function.update u x₀ q)
          (boundaryHalfPlane ∩ ball x₀ r) ∧
        ∀ z ∈ boundaryHalfPlane ∩ ball x₀ r,
          mfderivWithin 𝓘(ℝ, ℂ) I (Function.update u x₀ q) boundaryHalfPlane z Complex.I =
            J (Function.update u x₀ q z)
              (mfderivWithin 𝓘(ℝ, ℂ) I (Function.update u x₀ q) boundaryHalfPlane z (1 : ℂ)) := by
  classical
  obtain ⟨q, hq, hlim', hc, ψ, r, p, hr, hp, hpTop, hψL, hstd, hmap, hw⟩ :=
    exists_weak_lagrangian_boundary_filling_above_two_of_tendsto
      hω hJ hL hx₀ hR hq₀ hlim hu hCR huL henergy
  let Ω : Opens ℂ := ⟨ball x₀ r, isOpen_ball⟩
  let v := Function.update u x₀ q
  have hmap' : MapsTo v ((Ω : Set ℂ) ∩ boundaryHalfPlane) ψ.source := by
    simpa only [Ω, v, Opens.coe_mk, inter_comm] using hmap
  have htrace (s : ℝ) (hs : (s : ℂ) ∈ Ω) : ψ (v s) ∈ boundaryPlane (finrank ℝ F) := by
    have hz : (s : ℂ) ∈ boundaryHalfPlane ∩ ball x₀ r :=
      ⟨by simp [boundaryHalfPlane], hs⟩
    apply (hψL (hmap hz)).2
    by_cases hne : (s : ℂ) = x₀
    · simpa [v, hne] using hq
    · rw [Function.update_of_ne hne]
      exact huL s ⟨ball_subset_ball hr.2.le hz.2, hne⟩ (by simp)
  have hw' : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ boundaryHalfPlane)
      (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0 (ψ ∘ v) := by
    simpa only [Ω, v, Opens.coe_mk, inter_comm] using hw
  have hreg := contMDiffOn_boundary_of_adaptedChart ψ hp hpTop.ne hmap' htrace hstd hw'
  exact ⟨q, hq, hlim', hc, r, hr,
    by simpa only [Ω, v, Opens.coe_mk, inter_comm] using hreg⟩

/-- A finite-area boundary puncture on a compact symplectic target with compact
Lagrangian boundary has a smooth filling on a smaller half-disc. Closedness supplies
the relative primitive and the puncture limit; boundary ellipticity supplies smoothness. -/
theorem exists_smooth_lagrangian_boundary_filling_of_isClosed
    [T2Space M] [CompactSpace M] [CompactSpace N]
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R)) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧
      ∃ r ∈ Ioo 0 R,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Function.update u x₀ q)
          (boundaryHalfPlane ∩ ball x₀ r) ∧
        ∀ z ∈ boundaryHalfPlane ∩ ball x₀ r,
          mfderivWithin 𝓘(ℝ, ℂ) I (Function.update u x₀ q) boundaryHalfPlane z Complex.I =
            J (Function.update u x₀ q z)
              (mfderivWithin 𝓘(ℝ, ℂ) I (Function.update u x₀ q) boundaryHalfPlane z (1 : ℂ)) := by
  obtain ⟨q, hq, hlim, -⟩ := exists_continuousOn_update_lagrangian_boundary_of_isClosed
    hω hclosed hJ hL hx₀ hR hu hCR huL henergy
  exact exists_smooth_lagrangian_boundary_filling_of_tendsto hω hJ hL hx₀ hR hq hlim
    hu hCR huL henergy

end JainFirst
