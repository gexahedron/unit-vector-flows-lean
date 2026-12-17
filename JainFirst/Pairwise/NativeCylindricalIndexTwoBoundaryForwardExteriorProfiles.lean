module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotentDecay
public import JainFirst.Pairwise.TrineSpatialGluingSplicedProfiles

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the **original** translated exterior projector jets in
the global supremum norm, using their two genuine tail limits. This is
the exterior input for the exact length-dependent weighted source gauge. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option maxHeartbeats 2600000

/-- Two genuine limits and a continuous finite body give the joint
bounded translation family without requiring any compactness of the
cylindrical target. Applied once to the projection and once to its
actual derivative. -/
theorem exists_cylindrical_boundedTranslatedProfile {V : Type}
    [NormedAddCommGroup V] (f : ℝ → V) (hf : Continuous f)
    {lo hi : V} (hLo : Tendsto f atBot (𝓝 lo)) (hHi : Tendsto f atTop (𝓝 hi)) :
    ∃ tr : ℝ → ℝ →ᵇ V, Continuous tr ∧ ∀ a s, tr a s = f (s+a) := by
  obtain ⟨L,hL⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hLo 1 one_pos)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hHi 1 one_pos)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hf : IsCompact (f '' Icc L R)).isBounded.exists_norm_le
  let B := max K (1+max ‖lo‖ ‖hi‖)
  have hB (s : ℝ) : ‖f s‖ ≤ B := by
    by_cases h : s ≤ L
    · have h₀ : ‖f s‖ ≤ dist (f s) lo + ‖lo‖ := by
        calc
          ‖f s‖ = ‖f s - lo + lo‖ := by rw [sub_add_cancel]
          _ ≤ ‖f s - lo‖ + ‖lo‖ := norm_add_le _ _
          _ = dist (f s) lo + ‖lo‖ := by rw [dist_eq_norm]
      exact h₀.trans ((add_le_add (hL s h).le (le_max_left _ _)).trans (le_max_right _ _))
    by_cases h' : R ≤ s
    · have h₀ : ‖f s‖ ≤ dist (f s) hi + ‖hi‖ := by
        calc
          ‖f s‖ = ‖f s - hi + hi‖ := by rw [sub_add_cancel]
          _ ≤ ‖f s - hi‖ + ‖hi‖ := norm_add_le _ _
          _ = dist (f s) hi + ‖hi‖ := by rw [dist_eq_norm]
      exact h₀.trans ((add_le_add (hR s h').le (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hK (f s) (mem_image_of_mem f ⟨(lt_of_not_ge h).le,(lt_of_not_ge h').le⟩)).trans
        (le_max_left _ _)
  let tr (a : ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup (fun s ↦ f (s+a))
    (hf.comp (continuous_id.add continuous_const)) B (fun s ↦ hB (s+a))
  have hUnif {ε : ℝ} (hε : 0 < ε) : ∃ η > (0 : ℝ), ∀ s t : ℝ, dist s t < η →
      dist (f s) (f t) ≤ ε/2 := by
    obtain ⟨L,hL⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hLo (ε/4) (by positivity))
    obtain ⟨R,hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hHi (ε/4) (by positivity))
    obtain ⟨η,hη,hC⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (hf.continuousOn : ContinuousOn f (Icc (L-2) (R+2))))
      (ε/2) (half_pos hε)
    refine ⟨min η 1,lt_min hη one_pos,fun s t hst ↦ ?_⟩
    have hsep : |s-t| < 1 := by rw [← Real.dist_eq]; exact hst.trans_le (min_le_right _ _)
    have hnear := abs_lt.mp hsep
    by_cases hLow : s ≤ L-1
    · have hs : s ≤ L := by linarith
      have ht : t ≤ L := by linarith [hnear.1]
      calc
        _ ≤ dist (f s) lo + dist (f t) lo := dist_triangle_right _ _ _
        _ ≤ ε/2 := by linarith [hL s hs,hL t ht]
    by_cases hHigh : R+1 ≤ s
    · have hs : R ≤ s := by linarith
      have ht : R ≤ t := by linarith [hnear.2]
      calc
        _ ≤ dist (f s) hi + dist (f t) hi := dist_triangle_right _ _ _
        _ ≤ ε/2 := by linarith [hR s hs,hR t ht]
    · have hs : s ∈ Icc (L-2) (R+2) := ⟨by linarith [lt_of_not_ge hLow],by linarith [lt_of_not_ge hHigh]⟩
      have ht : t ∈ Icc (L-2) (R+2) := ⟨by linarith [lt_of_not_ge hLow,hnear.2],
        by linarith [lt_of_not_ge hHigh,hnear.1]⟩
      exact (hC s hs t ht (hst.trans_le (min_le_left _ _))).le
  refine ⟨tr,?_ ,fun _ _ ↦ rfl⟩
  apply Metric.continuous_iff.2
  intro a ε hε
  obtain ⟨η,hη,hSlip⟩ := hUnif hε
  refine ⟨η,hη,fun b hb ↦ ?_⟩
  have hBd : dist (tr b) (tr a) ≤ ε/2 :=
    (BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun s ↦ by
      change dist (f (s+b)) (f (s+a)) ≤ ε/2
      apply hSlip
      simpa only [dist_add_left] using hb
  exact hBd.trans_lt (half_lt_self hε)


/-- For the actual exterior projector, whose limits and derivative tail
are supplied by `exists_cobordismFixedBoundary_traceProjection_exp_limit`,
package the value/derivative profiles needed to assemble the source gauge.
The output identifies both fields pointwise with the original translated
projection, not a homotopic proxy. -/
theorem exists_cylindrical_originalTraceTranslatedProfiles {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ℝ → (V →L[ℝ] V)) (hp : ContDiff ℝ ∞ p) (pLo pHi : (V →L[ℝ] V))
    (hLo : Tendsto p atBot (𝓝 pLo)) (hHi : Tendsto p atTop (𝓝 pHi))
    (hDLo : Tendsto (deriv p) atBot (𝓝 0)) (hDHi : Tendsto (deriv p) atTop (𝓝 0)) :
    ∃ l dl : ℝ → ℝ →ᵇ (V →L[ℝ] V), Continuous l ∧ Continuous dl ∧
      (∀ a s, l a s = p (s+a)) ∧ (∀ a, ContDiff ℝ ∞ (l a)) ∧
      ∀ a s, HasDerivAt (l a) (dl a s) s := by
  obtain ⟨l,hL,hRead⟩ := exists_cylindrical_boundedTranslatedProfile p hp.continuous hLo hHi
  obtain ⟨dl,hDL,hDRead⟩ := exists_cylindrical_boundedTranslatedProfile (deriv p)
    (hp.continuous_deriv (by simp)) hDLo hDHi
  refine ⟨l,dl,hL,hDL,hRead,?_,?_⟩
  · intro a
    have hEq : (l a : ℝ → (V →L[ℝ] V)) = (fun s ↦ p (s+a)) := funext (hRead a)
    rw [hEq]
    exact hp.comp (contDiff_id.add contDiff_const)
  · intro a s
    have hEq : (l a : ℝ → (V →L[ℝ] V)) = (fun s ↦ p (s+a)) := funext (hRead a)
    rw [hEq,hDRead]
    have hShift : HasDerivAt (fun r : ℝ ↦ r+a) 1 s := by simpa using (hasDerivAt_id s).add_const a
    have hd := ((hp.differentiable (by simp) (s+a)).hasDerivAt).scomp s hShift
    simpa only [Function.comp_def,one_smul] using hd

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_boundedTranslatedProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_boundedTranslatedProfile

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_originalTraceTranslatedProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_originalTraceTranslatedProfiles
