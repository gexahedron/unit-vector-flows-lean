module

public import JainFirst.DiscGaugeSmoothing
public import JainFirst.DiscRotatingLine
public import JainFirst.DiscSmoothApproximation
import JainFirst.DiscRealMultiplication
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.Topology.Circle.Loop

/-!
# Smooth fields are dense in the totally real boundary-value Sobolev space of the disc

Part of the linear gluing formula of Seidel, *Fukaya categories and Picard–Lefschetz theory*,
§11c, equation (11.9), proved by excision: the excision maps are given by a formula on smooth
fields and extended by continuity. The disc operator lives in the setting of McDuff–Salamon,
*J-holomorphic curves*, 2nd ed., Appendix C.1 (Theorem C.1.10: the space `W^{1,p}`, `p > 2`, on
the disc with the trace in a loop of totally real subspaces).

The density statement is the standard argument for totally real boundary conditions. Extend the
projection field `P` radially, `P̃ z = P (z / ‖z‖)`, and fix a smooth cutoff `χ` equal to `1` near
the circle and `0` near the origin. For `u` in the boundary space,
`u = χ P̃ u + χ (1 − P̃) u + (1 − χ) u`. The middle term has a continuous representative vanishing on
the circle, so it is a limit of test fields `w_k`. With globally smooth `u_k → u`, the fields
`v_k = χ P̃ u_k + (1 − χ) u_k + w_k` are smooth on `ℂ`, satisfy the boundary condition at every
circle point, and converge to `u`, because multiplication by the smooth field `χ P̃ + (1 − χ)` is
bounded on the graph norm (`DiscSobolev.realMultiplicationW1pL`).

Main results:
* `IsSmoothTotallyRealBoundary`: the smooth analogue of `DiscSobolev.IsC1TotallyRealBoundary`,
  with `IsSmoothTotallyRealBoundary.isC1TotallyRealBoundary` and the sufficient criteria
  `isSmoothTotallyRealBoundary_of_contDiffOn`, `isSmoothTotallyRealBoundary_of_contDiff`,
  `isSmoothTotallyRealBoundary_of_contDiffOn_of_apply`; positive control
  `isSmoothTotallyRealBoundary_rotatingLine` (the rotating lines of Maslov index `k`).
* `mem_closure_smoothBoundary`, `dense_smoothBoundary`, `closure_smoothBoundary`,
  `dense_smoothBoundarySubmodule`: density of the smooth boundary fields.
* `representativeL_eq_of_contDiff`, `mem_boundarySubmodule_of_contDiff`: a smooth representative
  is the continuous representative on the closed disc, so it gives the pointwise trace.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Unconditional.Polygon.Caps.Excision

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 170000

section Predicate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A smooth loop of maximal totally real planes, expressed by the projections onto the planes
along their imaginary images; the smoothness is taken on the unit circle. This is the smooth
analogue of `DiscSobolev.IsC1TotallyRealBoundary`. -/
@[expose]
def IsSmoothTotallyRealBoundary (Λ : Circle → Submodule ℝ E) : Prop :=
  ∃ P : ℂ → E →L[ℝ] E, ContDiffOn ℝ ∞ P (sphere 0 1) ∧
    ∀ z : Circle, ∃ h : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) (Λ z),
      (P z.val).toLinearMap = (Λ z).projection
        ((Λ z).map ((LinearMap.lsmul ℂ E I).restrictScalars ℝ)) h.isCompl

/-- A smooth totally real boundary is in particular C¹. -/
theorem IsSmoothTotallyRealBoundary.isC1TotallyRealBoundary {Λ : Circle → Submodule ℝ E}
    (hΛ : IsSmoothTotallyRealBoundary Λ) : IsC1TotallyRealBoundary Λ := by
  obtain ⟨P, hP, hproj⟩ := hΛ
  exact ⟨P, hP.of_le (by exact_mod_cast le_top), hproj⟩

/-- A projection field that is smooth on some set containing the unit circle gives a smooth
totally real boundary. -/
theorem isSmoothTotallyRealBoundary_of_contDiffOn {Λ : Circle → Submodule ℝ E}
    {P : ℂ → E →L[ℝ] E} {U : Set ℂ} (hP : ContDiffOn ℝ ∞ P U) (hU : sphere (0 : ℂ) 1 ⊆ U)
    (hproj : ∀ z : Circle, ∃ h : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) (Λ z),
      (P z.val).toLinearMap = (Λ z).projection
        ((Λ z).map ((LinearMap.lsmul ℂ E I).restrictScalars ℝ)) h.isCompl) :
    IsSmoothTotallyRealBoundary Λ :=
  ⟨P, hP.mono hU, hproj⟩

/-- A globally smooth projection field gives a smooth totally real boundary. -/
theorem isSmoothTotallyRealBoundary_of_contDiff {Λ : Circle → Submodule ℝ E}
    {P : ℂ → E →L[ℝ] E} (hP : ContDiff ℝ ∞ P)
    (hproj : ∀ z : Circle, ∃ h : IsMaximalTotallyReal
      ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) (Λ z),
      (P z.val).toLinearMap = (Λ z).projection
        ((Λ z).map ((LinearMap.lsmul ℂ E I).restrictScalars ℝ)) h.isCompl) :
    IsSmoothTotallyRealBoundary Λ :=
  isSmoothTotallyRealBoundary_of_contDiffOn hP.contDiffOn (subset_univ _) hproj

/-- A real endomorphism fixing a maximal totally real plane `L` and killing `I • L` is the
projection onto `L` along `I • L`. -/
theorem toLinearMap_eq_projection_of_apply {L : Submodule ℝ E}
    (hL : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) L) {T : E →L[ℝ] E}
    (hfix : ∀ x ∈ L, T x = x) (hkill : ∀ x ∈ L, T (I • x) = 0) :
    T.toLinearMap = L.projection (L.map ((LinearMap.lsmul ℂ E I).restrictScalars ℝ))
      hL.isCompl := by
  apply LinearMap.ext
  intro v
  obtain ⟨⟨a, b⟩, hab, -⟩ := hL.existsUnique_add v
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.1 b.2
  rw [← hab, map_add, map_add, Submodule.projection_apply_of_mem_left hL.isCompl a.2,
    Submodule.projection_apply_of_mem_right hL.isCompl b.2, add_zero, ← he]
  change T a + T (I • w) = a.1
  rw [hfix _ a.2, hkill _ hw, add_zero]

/-- The pointwise form of the criterion: a projection field smooth on a set containing the circle
that fixes `Λ z` and kills `I • Λ z` at every circle point, with `Λ z` maximal totally real. -/
theorem isSmoothTotallyRealBoundary_of_contDiffOn_of_apply {Λ : Circle → Submodule ℝ E}
    {P : ℂ → E →L[ℝ] E} {U : Set ℂ} (hP : ContDiffOn ℝ ∞ P U) (hU : sphere (0 : ℂ) 1 ⊆ U)
    (hmax : ∀ z : Circle,
      IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) (Λ z))
    (hfix : ∀ z : Circle, ∀ x ∈ Λ z, P z x = x)
    (hkill : ∀ z : Circle, ∀ x ∈ Λ z, P z (I • x) = 0) :
    IsSmoothTotallyRealBoundary Λ :=
  isSmoothTotallyRealBoundary_of_contDiffOn hP hU fun z ↦
    ⟨hmax z, toLinearMap_eq_projection_of_apply (hmax z) (hfix z) (hkill z)⟩

end Predicate

section Control

/-- Positive control: the rotating real lines `rotatingLine k` of Maslov index `k` form a smooth
totally real boundary, with projection `v ↦ (v + z ^ k conj v) / 2` smooth off the origin. -/
theorem isSmoothTotallyRealBoundary_rotatingLine (k : ℤ) :
    IsSmoothTotallyRealBoundary (rotatingLine k) := by
  let P (z : ℂ) : ℂ →L[ℝ] ℂ := (1 / 2 : ℝ) •
    (ContinuousLinearMap.id ℝ ℂ + z ^ k • Complex.conjCLE.toContinuousLinearMap)
  have hP : ContDiffOn ℝ ∞ P ({0}ᶜ : Set ℂ) := by
    have hd : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ k) ({0}ᶜ : Set ℂ) :=
      fun _ hw ↦ (differentiableAt_zpow.2 (Or.inl hw)).differentiableWithinAt
    have hk : ContDiffOn ℂ ∞ (fun w : ℂ ↦ w ^ k) ({0}ᶜ : Set ℂ) :=
      hd.contDiffOn isOpen_compl_singleton
    exact (contDiffOn_const.add ((hk.restrict_scalars ℝ).smul contDiffOn_const)).const_smul _
  have hPapply (z v : ℂ) : P z v = (1 / 2 : ℝ) • (v + z ^ k * (starRingEnd ℂ) v) := by
    simp [P, smul_eq_mul]
  refine isSmoothTotallyRealBoundary_of_contDiffOn_of_apply hP (fun z hz h0 ↦ ?_)
    (fun z ↦ ?_) (fun z x hx ↦ ?_) (fun z x hx ↦ ?_)
  · rw [mem_singleton_iff] at h0
    simp [h0] at hz
  · obtain ⟨t, ht⟩ := unitToCircle_surjective z
    have he : Circle.expLoop t = z := by
      rw [Circle.expLoop_apply, ← unitToCircle_apply, ht]
    rw [← he, rotatingLine_expLoop]
    exact (rotatingLoop k).isMaximalTotallyReal t
  · rw [hPapply, ← mem_rotatingLine.1 hx]
    module
  · rw [hPapply, smul_eq_mul I x, map_mul, conj_I, mul_left_comm ((z : ℂ) ^ k) _, ← mem_rotatingLine.1 hx,
      neg_mul, add_neg_cancel, smul_zero]

end Control

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cutoff bump at the origin: `1` on `|z| ≤ 1/3`, `0` on `|z| ≥ 2/3`. -/
private def cutoffBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 3, 2 / 3, by norm_num, by norm_num⟩

private def radialPoint (z : ℂ) : ℂ := ‖z‖⁻¹ • z

private theorem radialPoint_mem {z : ℂ} (hz : z ≠ 0) : radialPoint z ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, radialPoint, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]

private theorem radialPoint_eq {z : ℂ} (hz : z ∈ sphere 0 1) : radialPoint z = z := by
  simp [radialPoint, mem_sphere_zero_iff_norm.1 hz]

/-- The field `χ P̃ + (1 − χ)`, with `χ = 1 - cutoffBump` and `P̃ z = P (z / ‖z‖)`. -/
private def extendedField (P : ℂ → E →L[ℝ] E) (z : ℂ) : E →L[ℝ] E :=
  (1 - cutoffBump z) • P (radialPoint z) + cutoffBump z • ContinuousLinearMap.id ℝ E

private theorem extendedField_eq {P : ℂ → E →L[ℝ] E} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    extendedField P z = P z := by
  have h := cutoffBump.zero_of_le_dist (x := z) (by
    rw [dist_zero_right, mem_sphere_zero_iff_norm.1 hz]
    norm_num [cutoffBump])
  simp [extendedField, radialPoint_eq hz, h]

private theorem contDiff_extendedField {P : ℂ → E →L[ℝ] E}
    (hP : ContDiffOn ℝ ∞ P (sphere 0 1)) : ContDiff ℝ ∞ (extendedField P) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := ContinuousLinearMap.id ℝ E)).congr_of_eventuallyEq ?_
    filter_upwards [cutoffBump.eventuallyEq_one] with w hw
    simp [extendedField, hw]
  · have hrad : ContDiffOn ℝ ∞ radialPoint ({0}ᶜ : Set ℂ) := by
      intro w hw
      have hw' : w ≠ 0 := hw
      exact (((contDiffAt_norm ℝ hw').inv (norm_ne_zero_iff.2 hw')).smul
        contDiffAt_id).contDiffWithinAt
    have hc := hP.comp hrad (fun _ hw ↦ radialPoint_mem hw)
    exact ((contDiffAt_const.sub cutoffBump.contDiffAt).smul
      ((hc z hz).contDiffAt (isOpen_compl_singleton.mem_nhds hz))).add
      (cutoffBump.contDiffAt.smul contDiffAt_const)

end Extension

section Density

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- A smooth representative of a disc Sobolev field is its continuous representative on the
whole closed disc; in particular it gives the pointwise boundary values. -/
theorem representativeL_eq_of_contDiff (hp : 2 < p) {v : DiscW1p E p} {f : ℂ → E}
    (hf : ContDiff ℝ ∞ f) (hv : valueL v =ᵐ[discMeasure] f) (z : closedBall (0 : ℂ) 1) :
    representativeL hp v z = f z :=
  representativeL_eq_of_ae_eq hp v hf.continuous.continuousOn hv z

/-- The trace of a field with a smooth representative is the value of that representative. -/
theorem representativeL_circleInclusion_eq_of_contDiff (hp : 2 < p) {v : DiscW1p E p}
    {f : ℂ → E} (hf : ContDiff ℝ ∞ f) (hv : valueL v =ᵐ[discMeasure] f) (z : Circle) :
    representativeL hp v (circleInclusion z) = f z :=
  representativeL_eq_of_contDiff hp hf hv (circleInclusion z)

/-- A field with a continuous representative on the closed disc that takes values in `Λ z` at
every circle point lies in the boundary submodule. -/
theorem mem_boundarySubmodule_of_continuousOn (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    {v : DiscW1p E p} {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1))
    (hv : valueL v =ᵐ[discMeasure] f) (hΛ : ∀ z : Circle, f z ∈ Λ z) :
    v ∈ boundarySubmodule hp id Λ := by
  refine (mem_boundarySubmodule hp id Λ).2 fun z ↦ ?_
  rw [representativeL_eq_of_ae_eq hp v hf hv]
  exact hΛ z

/-- A field with a smooth representative that takes values in `Λ z` at every circle point lies in
the boundary submodule. -/
theorem mem_boundarySubmodule_of_contDiff (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    {v : DiscW1p E p} {f : ℂ → E} (hf : ContDiff ℝ ∞ f)
    (hv : valueL v =ᵐ[discMeasure] f) (hΛ : ∀ z : Circle, f z ∈ Λ z) :
    v ∈ boundarySubmodule hp id Λ :=
  mem_boundarySubmodule_of_continuousOn hp hf.continuous.continuousOn hv hΛ

/-- **Density of smooth boundary fields.** Every field of the totally real boundary-value space
is a graph-norm limit of fields of that space with a representative smooth on all of `ℂ` taking
values in `Λ z` at every point `z` of the circle. -/
theorem mem_closure_smoothBoundary (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    (hΛ : IsSmoothTotallyRealBoundary Λ) {u : DiscW1p E p}
    (hu : u ∈ boundarySubmodule hp id Λ) :
    u ∈ closure {v : DiscW1p E p | v ∈ boundarySubmodule hp id Λ ∧ ∃ f : ℂ → E,
      ContDiff ℝ ∞ f ∧ valueL v =ᵐ[discMeasure] f ∧ ∀ z : Circle, f z ∈ Λ z} := by
  obtain ⟨P, hP, hproj⟩ := hΛ
  have hA := contDiff_extendedField hP
  let M : DiscW1p E p →L[ℝ] DiscW1p E p := realMultiplicationW1pL (q := p) hA
  have hM (a : DiscW1p E p) :
      valueL (M a) =ᵐ[discMeasure] fun z ↦ extendedField P z (valueL a z) :=
    valueL_realMultiplicationW1pL_ae hp hA a
  -- The middle term `χ (1 - P̃) u = u - (χ P̃ + (1 - χ)) u` vanishes on the circle.
  obtain ⟨g, hg, hug, hrep⟩ := exists_continuousOn_representative hp u
  have hw : u - M u ∈
      closure (smoothRepresentedSubmodule (E := E) (p := p) disc : Set (DiscW1p E p)) := by
    refine mem_closure_smoothRepresentedSubmodule_interior ENNReal.coe_ne_top (u - M u)
      (f := fun z ↦ g z - extendedField P z (g z))
      (hg.sub (hA.continuous.continuousOn.clm_apply hg)) ?_ ?_
    · rw [map_sub]
      filter_upwards [Lp.coeFn_sub (valueL u) (valueL (M u)), hug, hM u] with z h1 h2 h3
      rw [h1, Pi.sub_apply, h3, h2]
    · intro z hz
      have hmem : g z ∈ Λ ⟨z, hz⟩ := by
        have h := (mem_boundarySubmodule hp id Λ).1 hu ⟨z, hz⟩
        rwa [hrep] at h
      obtain ⟨h, hPz⟩ := hproj ⟨z, hz⟩
      have hfix : P z (g z) = g z := (LinearMap.congr_fun hPz (g z)).trans
        (Submodule.projection_apply_of_mem_left h.isCompl hmem)
      rw [extendedField_eq hz, hfix, sub_self]
  have hu' : u ∈ closure (smoothRepresentedSubmodule (E := E) (p := p) univ :
      Set (DiscW1p E p)) :=
    dense_smoothRepresentedSubmodule ENNReal.coe_ne_top u
  rw [show u = M u + (u - M u) from (add_sub_cancel _ _).symm]
  refine map_mem_closure₂ (f := fun a b ↦ M a + b)
    ((M.continuous.comp continuous_fst).add continuous_snd) hu' hw ?_
  intro a ha b hb
  obtain ⟨f, hf, -, haf⟩ := mem_smoothRepresentedSubmodule.mp ha
  obtain ⟨k, hk, hkU, hbk⟩ := mem_smoothRepresentedSubmodule.mp hb
  have hsmooth : ContDiff ℝ ∞ (fun z ↦ extendedField P z (f z) + k z) :=
    (hA.clm_apply hf).add hk
  have hval : valueL (M a + b) =ᵐ[discMeasure] fun z ↦ extendedField P z (f z) + k z := by
    rw [map_add]
    filter_upwards [Lp.coeFn_add (valueL (M a)) (valueL b), hM a, haf, hbk] with z h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, h3, h4]
  have hcircle (z : Circle) : extendedField P z (f z) + k z ∈ Λ z := by
    have hk0 : k z = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hz ↦ ?_
      have h : (z : ℂ) ∈ ball (0 : ℂ) 1 := hkU hz
      rw [mem_ball_zero_iff] at h
      exact (lt_irrefl _) ((mem_sphere_zero_iff_norm.1 z.2).symm.trans_lt h)
    obtain ⟨h, hPz⟩ := hproj z
    rw [hk0, add_zero, extendedField_eq z.2]
    change (P z.val).toLinearMap (f z) ∈ Λ z
    rw [hPz]
    exact Submodule.projection_apply_mem h.isCompl _
  exact ⟨mem_boundarySubmodule_of_contDiff hp hsmooth hval hcircle, _, hsmooth, hval, hcircle⟩

/-- The closure of the smooth boundary fields is the whole boundary-value space. -/
theorem closure_smoothBoundary (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    (hΛ : IsSmoothTotallyRealBoundary Λ) :
    closure {v : DiscW1p E p | v ∈ boundarySubmodule hp id Λ ∧ ∃ f : ℂ → E,
      ContDiff ℝ ∞ f ∧ valueL v =ᵐ[discMeasure] f ∧ ∀ z : Circle, f z ∈ Λ z} =
      (boundarySubmodule hp id Λ : Set (DiscW1p E p)) :=
  Subset.antisymm
    ((isClosed_boundarySubmodule hp id Λ).closure_subset_iff.2 fun _ hv ↦ hv.1)
    fun _ hu ↦ mem_closure_smoothBoundary hp hΛ hu

/-- **Density inside the boundary-value space.** The fields with a representative smooth on all
of `ℂ` and taking values in `Λ z` at every circle point are dense in the subtype
`boundarySubmodule hp id Λ`. -/
theorem dense_smoothBoundary (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    (hΛ : IsSmoothTotallyRealBoundary Λ) :
    Dense {v : boundarySubmodule hp id Λ | ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧
      valueL (v : DiscW1p E p) =ᵐ[discMeasure] f ∧ ∀ z : Circle, f z ∈ Λ z} := by
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro u
  refine closure_mono ?_ (mem_closure_smoothBoundary hp hΛ u.2)
  rintro v ⟨hv, hf⟩
  exact ⟨⟨v, hv⟩, hf, rfl⟩

/-- The smooth boundary fields as a real submodule of the boundary-value space. -/
def smoothBoundarySubmodule (hp : 2 < p) (Λ : Circle → Submodule ℝ E) :
    Submodule ℝ (boundarySubmodule hp id Λ) where
  carrier := {v | ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧
    valueL (v : DiscW1p E p) =ᵐ[discMeasure] f ∧ ∀ z : Circle, f z ∈ Λ z}
  add_mem' := by
    rintro u v ⟨f, hf, hu, hfΛ⟩ ⟨g, hg, hv, hgΛ⟩
    refine ⟨f + g, hf.add hg, ?_, fun z ↦ (Λ z).add_mem (hfΛ z) (hgΛ z)⟩
    rw [Submodule.coe_add, map_add]
    filter_upwards [Lp.coeFn_add (valueL (u : DiscW1p E p)) (valueL (v : DiscW1p E p)), hu, hv]
      with z hz huz hvz
    rw [hz, Pi.add_apply, huz, hvz, Pi.add_apply]
  zero_mem' := ⟨0, contDiff_const, by
    simpa only [Submodule.coe_zero, map_zero] using Lp.coeFn_zero E p discMeasure,
    fun z ↦ (Λ z).zero_mem⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu, hfΛ⟩
    refine ⟨c • f, hf.const_smul c, ?_, fun z ↦ (Λ z).smul_mem c (hfΛ z)⟩
    rw [Submodule.coe_smul, map_smul]
    filter_upwards [Lp.coeFn_smul c (valueL (u : DiscW1p E p)), hu] with z hz huz
    rw [hz, Pi.smul_apply, huz, Pi.smul_apply]

/-- Membership in the smooth boundary submodule is the existence of a smooth representative with
the pointwise boundary condition. -/
theorem mem_smoothBoundarySubmodule (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    {v : boundarySubmodule hp id Λ} :
    v ∈ smoothBoundarySubmodule hp Λ ↔ ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧
      valueL (v : DiscW1p E p) =ᵐ[discMeasure] f ∧ ∀ z : Circle, f z ∈ Λ z :=
  Iff.rfl

/-- The smooth boundary submodule is dense in the boundary-value space. -/
theorem dense_smoothBoundarySubmodule (hp : 2 < p) {Λ : Circle → Submodule ℝ E}
    (hΛ : IsSmoothTotallyRealBoundary Λ) :
    Dense (smoothBoundarySubmodule hp Λ : Set (boundarySubmodule hp id Λ)) :=
  dense_smoothBoundary hp hΛ

end Density

end JainFirst.Unconditional.Polygon.Caps.Excision
