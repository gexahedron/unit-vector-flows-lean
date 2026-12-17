module

public import JainFirst.Floer.V4.PairExistence.SphereStripTransportTailC1
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.V4.PairExistence.SphereStripTransportTailC1
public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.Ends
import JainFirst.StripLevelsMatching

/-! Bounded first derivatives of a certified physical rotation frame on a
continuation strip with genuine, potentially nonconstant chord paths.
The exact tail formula is differentiated on its compact non-antipodal sample
range; a constant end is not assumed. -/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Q" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))


/-- Uniform first derivative of the exact transport. The map-side bound is
the direct output of the retained continuation end-jet theorem. -/
theorem SphereStripCertifiedTails.exists_globalFirstJetBound
    {u : C(Q, UnitSphere)} {R : C(Q, M₃)} (hCert : SphereStripCertifiedTails u R)
    (hu : ContDiffOn ℝ ∞ (rawSphere ∘ stripMap u) S)
    (hR : ContDiffOn ℝ ∞ (stripMap R) S) {B : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ z ∈ S, ‖fderivWithin ℝ (rawSphere ∘ stripMap u) S z‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ S, ‖fderivWithin ℝ (stripMap R) S z‖ ≤ C := by
  suffices hTail : ∀ positive : Bool, ∃ C : ℝ, ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖fderivWithin ℝ (stripMap R) S (s,t)‖ ≤ C by
    exact exists_closedStrip_fderivWithin_bound_of_tails (hR.of_le (by simp))
      (hTail false) (hTail true)
  intro positive
  obtain ⟨n, p, A, r, hr, hdata⟩ := hCert positive
  let g := tailRotation n (rawSphere p) A
  let l (i : Fin (n + 2)) := sphereTransportSubdivision n i
  let F := fun z (i : Fin (n + 2)) ↦ rawSphere (stripMap u (stripAffineSample (l i : ℝ) z))
  let region : Set Point := {z | if positive then r < (stripParameter z.1 : ℝ) else
    (stripParameter z.1 : ℝ) < r}
  have hreg : IsOpen region := by
    have hcont : Continuous (fun z : Point ↦ (stripParameter z.1 : ℝ)) :=
      (contDiff_stripParameter_val (n := ∞)).continuous.comp continuous_fst
    cases positive
    · exact isOpen_lt hcont continuous_const
    · exact isOpen_lt continuous_const hcont
  have hfar : ∀ᶠ s in tail positive, ∀ t ∈ Width, (s, t) ∈ region := by
    have hcont : Continuous (fun q : ChordInterval ↦ (q : ℝ)) := continuous_subtype_val
    cases positive
    · have h := (hcont.continuousAt.tendsto.comp stripParameter_tendsto_atBot).eventually
        (gt_mem_nhds (show (chordStart : ℝ) < r from hr))
      exact h.mono fun s hs t ht ↦ hs
    · have h := (hcont.continuousAt.tendsto.comp stripParameter_tendsto_atTop).eventually
        (lt_mem_nhds (show r < (chordFinish : ℝ) from hr))
      exact h.mono fun s hs t ht ↦ hs
  have hEq : EqOn (stripMap R) (g ∘ F) (region ∩ S) := by
    intro z hz
    let q : Q := (stripParameter z.1, chordParameter z.2)
    have hq : if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r := by
      have hz' : if positive then r < (q.1 : ℝ) else (q.1 : ℝ) < r := hz.1
      cases positive <;> exact hz'.le
    let y (j : ℕ) := rawSphere (u (q.1, chordIntervalLerp stripTransportMidpoint
      (sphereTransportSubdivision n j) q.2))
    have hy (j : ℕ) (hj : j ≤ n + 1) : F z (sampleIndex n j) = y j := by
      let l₀ := sphereTransportSubdivision n j
      have hl : l (sampleIndex n j) = l₀ := by
        change sphereTransportSubdivision n (min j (n + 1)) = sphereTransportSubdivision n j
        rw [min_eq_left hj]
      have ht : q.2 = ⟨z.2, hz.2⟩ := chordParameter_eq_of_mem hz.2
      have hc : (stripAffineSample (l₀ : ℝ) z).2 ∈ Width :=
        (chordIntervalLerp stripTransportMidpoint l₀ (⟨z.2, hz.2⟩ : ChordInterval)).property
      unfold F
      rw [hl]
      change rawSphere (u (q.1, chordParameter (stripAffineSample (l₀ : ℝ) z).2)) = y j
      rw [chordParameter_eq_of_mem hc]
      unfold y
      rw [ht]
      rfl
    have hm : y 0 = rawSphere (u (q.1, stripTransportMidpoint)) := by
      unfold y
      rw [sphereTransportSubdivision_zero, chordIntervalLerp_start]
    change R q = sphereTransportMatrix (fun j ↦ F z (sampleIndex n j)) (n + 1) *
      (spherePairRotationMatrix (rawSphere p) (F z (sampleIndex n 0)) * A)
    rw [sphereTransportMatrix_congr_through _ _ _ hy, hy 0 (Nat.zero_le _), hm]
    exact (hdata q hq).1

  let X (q : Q) (j : Fin (n + 2)) :=
    rawSphere (u (q.1, chordIntervalLerp stripTransportMidpoint (l j) q.2))
  have hX : Continuous X := by
    apply continuous_pi
    intro j
    exact continuous_raw.comp (u.continuous.comp
      (continuous_fst.prodMk (continuous_chordIntervalLerp continuous_const
        continuous_const continuous_snd)))
  let Z : Set Q := {q | if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r}
  have hZ : IsClosed Z := by
    have hc : Continuous (fun q : Q ↦ (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    cases positive
    · exact isClosed_le hc continuous_const
    · exact isClosed_le continuous_const hc
  let K := X '' Z
  have hK : IsCompact K := hZ.isCompact.image hX
  have hGc (q : Q) (hq : q ∈ Z) : ContDiffAt ℝ 1 g (X q) := by
    let x := X q
    let v (j : ℕ) := x (sampleIndex n j)
    have hV (j : ℕ) : ContDiff ℝ 1
        (fun a : Fin (n + 2) → R³ ↦ a (sampleIndex n j)) := contDiff_apply ℝ _ _
    have hmatch (j : ℕ) (hj : j ≤ n + 1) : v j =
        rawSphere (u (q.1, chordIntervalLerp stripTransportMidpoint
          (sphereTransportSubdivision n j) q.2)) := by
      change rawSphere (u (q.1, chordIntervalLerp stripTransportMidpoint
        (sphereTransportSubdivision n (min j (n + 1))) q.2)) = _
      rw [min_eq_left hj]
    have h₀ : (rawSphere p + v 0) ⬝ᵥ (rawSphere p + v 0) ≠ 0 := by
      rw [hmatch 0 (Nat.zero_le _), sphereTransportSubdivision_zero, chordIntervalLerp_start]
      exact (hdata q hq).2.1
    have hPairs (j : ℕ) (hj : j < n + 1) :
        (v j + v (j + 1)) ⬝ᵥ (v j + v (j + 1)) ≠ 0 := by
      rw [hmatch j hj.le, hmatch (j + 1) (by omega)]
      exact (hdata q hq).2.2 j hj
    have hFin (k : ℕ) (hk : k ≤ n + 1) : ContDiffAt ℝ 1
        (fun a : Fin (n + 2) → R³ ↦ sphereTransportMatrix (fun j ↦ a (sampleIndex n j)) k) x := by
      induction k with
      | zero => exact contDiffAt_const
      | succ k ih =>
        exact ((contDiffAt_spherePairRotationMatrix (hPairs k (by omega))).comp₂
          (hV k).contDiffAt (hV (k + 1)).contDiffAt).mul (ih (by omega))
    let pair (a : Fin (n + 2) → R³) : R³ × R³ := (rawSphere p, a (sampleIndex n 0))
    have hPair : ContDiffAt ℝ 1 pair x := contDiffAt_const.prodMk (hV 0).contDiffAt
    have hRot : ContDiffAt ℝ 1 (fun a : R³ × R³ ↦ spherePairRotationMatrix a.1 a.2) (pair x) :=
      contDiffAt_spherePairRotationMatrix (x := rawSphere p) (y := v 0) h₀
    have hFirst : ContDiffAt ℝ 1
        (fun a : Fin (n + 2) → R³ ↦ spherePairRotationMatrix (rawSphere p) (a (sampleIndex n 0))) x :=
      hRot.comp x hPair
    change ContDiffAt ℝ 1 (tailRotation n (rawSphere p) A) x
    exact (hFin (n + 1) le_rfl).mul (hFirst.mul contDiffAt_const)
  have hDeriv : ContinuousOn (fderiv ℝ g) K := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact (hGc q hq).continuousAt_fderiv (by norm_num) |>.continuousWithinAt
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hDeriv
  have hRawV : ∃ K₀ ≥ 0, ∀ z ∈ S, ‖(rawSphere ∘ stripMap u) z‖ ≤ K₀ := by
    obtain ⟨K₀, hK₀⟩ := (isCompact_range u.continuous).exists_bound_of_continuousOn
      continuous_raw.continuousOn
    exact ⟨max K₀ 0, le_max_right _ _, fun z _ ↦
      (hK₀ _ (mem_range_self (stripParameter z.1, chordParameter z.2))).trans (le_max_left _ _)⟩
  obtain ⟨K₀, hK₀, hVal⟩ := hRawV
  let C₀ := K₀ + B
  have hSamples := closedStrip_tail_C1_affineSamples (V := R³) (f := rawSphere ∘ stripMap u)
    (a := 0) (ℓ := tail positive) (ρ := fun _ ↦ (1 : ℝ)) (C := C₀)
    (fun j ↦ (l j : ℝ)) (fun j ↦ (l j).property)
    (Eventually.of_forall fun s t ht ↦
      ⟨((hu.differentiableOn (by simp)) (s,t) ht), by
        simpa only [sub_zero, mul_one] using add_le_add (hVal (s,t) ht) (hB (s,t) ht)⟩)
    (Eventually.of_forall fun _ ↦ by
      change 0 ≤ (K₀ + B) * (1 : ℝ)
      positivity)
  refine ⟨max D 0 * (2 * C₀), ?_⟩
  filter_upwards [hfar, hSamples] with s hfar hSamples
  intro t ht
  let z : Point := (s, t)
  let q : Q := (stripParameter s, chordParameter t)
  have hAt : z ∈ region ∩ S := ⟨hfar t ht, ht⟩
  have hq : q ∈ Z := by
    have h : if positive then r < (q.1 : ℝ) else (q.1 : ℝ) < r := hAt.1
    change if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r
    cases positive <;> exact h.le
  have hXeq : F z = X q := by
    funext j
    have hc : (stripAffineSample (l j : ℝ) z).2 ∈ Width :=
      (stripAffineSample_mapsTo (l j).property ht)
    have hwt : q.2 = ⟨t, ht⟩ := chordParameter_eq_of_mem ht
    change rawSphere (u (q.1, chordParameter (stripAffineSample (l j : ℝ) z).2)) =
      rawSphere (u (q.1, chordIntervalLerp stripTransportMidpoint (l j) q.2))
    rw [chordParameter_eq_of_mem hc, hwt]
    rfl
  have he : stripMap R =ᶠ[𝓝[S] z] g ∘ F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hreg.mem_nhds hAt.1), self_mem_nhdsWithin]
      with w hw h
    exact hEq ⟨hw, h⟩
  have hg : DifferentiableAt ℝ g (F z) := by
    rw [hXeq]
    exact (hGc q hq).differentiableAt one_ne_zero
  have hF := (hSamples t ht).1
  have hEqD := (hg.hasFDerivAt.comp_hasFDerivWithinAt z hF.hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_closedStrip z ht)
  rw [he.fderivWithin_eq_of_mem ht, hEqD]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (le_max_right _ _)
  · rw [hXeq]
    exact (hD _ ⟨q, hq, rfl⟩).trans (le_max_left _ _)
  · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (by simpa only [mul_one] using (hSamples t ht).2)

end JainFirst.Floer.V4
