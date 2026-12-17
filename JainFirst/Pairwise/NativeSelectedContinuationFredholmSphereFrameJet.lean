module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFullChordJet
public import JainFirst.Floer.V4.PairExistence.SphereStripTransportTailC1
import all JainFirst.Floer.V4.PairExistence.SphereStripTransportTailC1
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Native.StripAnalysis.TailC1Composition

/-! The certified finite rotation product approaches its full, potentially
moving chord frame. This differs from the constant-end result: each
transverse sample is read from the complete limiting chord. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Q" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "collar" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

/-- The good domain of the same finite matrix product used in the original
certified tube. On the compactified collar all denominators are nonzero. -/
private def fullChordTailDomain (n : ℕ) (p : R³) : Set (Fin (n + 2) → R³) :=
  {x | (p + x (sampleIndex n 0)) ⬝ᵥ (p + x (sampleIndex n 0)) ≠ 0 ∧
       ∀ j < n + 1,
          (x (sampleIndex n j) + x (sampleIndex n (j + 1))) ⬝ᵥ
            (x (sampleIndex n j) + x (sampleIndex n (j + 1))) ≠ 0}

private theorem isOpen_fullChordTailDomain (n : ℕ) (p : R³) :
    IsOpen (fullChordTailDomain n p) := by
  let d (j : Fin (n+1)) (x : Fin (n + 2) → R³) :=
    (x (sampleIndex n j) + x (sampleIndex n (j + 1))) ⬝ᵥ
      (x (sampleIndex n j) + x (sampleIndex n (j + 1)))
  have h0 : Continuous (fun x : Fin (n + 2) → R³ ↦
      (p + x (sampleIndex n 0)) ⬝ᵥ (p + x (sampleIndex n 0))) := by
    simp only [vec3_dotProduct]
    fun_prop
  have hd (j : Fin (n + 1)) : Continuous (d j) := by
    simp only [d, vec3_dotProduct]
    fun_prop
  have hD : fullChordTailDomain n p =
      {x | (p + x (sampleIndex n 0)) ⬝ᵥ (p + x (sampleIndex n 0)) ≠ 0} ∩
        ⋂ j : Fin (n + 1), {x | d j x ≠ 0} := by
    ext x
    simp only [fullChordTailDomain, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right (fun _ ↦ ⟨fun h j ↦ h j j.isLt, fun h j hj ↦ h ⟨j,hj⟩⟩)
  rw [hD]
  exact (isOpen_ne_fun h0 continuous_const).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun (hd j) continuous_const)

private theorem contDiffOn_fullChordTailRotation (n : ℕ) (p : R³) (A : M₃) :
    ContDiffOn ℝ ∞ (tailRotation n p A) (fullChordTailDomain n p) := by
  let U := fullChordTailDomain n p
  have hEval (j : ℕ) : ContDiff ℝ ∞ (fun x : Fin (n + 2) → R³ ↦ x (sampleIndex n j)) :=
    contDiff_apply ℝ _ _
  have hStep (j : ℕ) (hj : j < n + 1) : ContDiffOn ℝ ∞
      (fun x : Fin (n + 2) → R³ ↦ spherePairRotationMatrix (x (sampleIndex n j)) (x (sampleIndex n (j+1)))) U :=
    contDiffOn_spherePairRotationMatrix.comp ((hEval j).prodMk (hEval (j+1))).contDiffOn
      (fun x hx ↦ hx.2 j hj)
  have hProd (k : ℕ) (hk : k ≤ n + 1) :
      ContDiffOn ℝ ∞ (fun x : Fin (n + 2) → R³ ↦
        sphereTransportMatrix (fun j ↦ x (sampleIndex n j)) k) U := by
    induction k with
    | zero => exact contDiffOn_const
    | succ k ih => exact (hStep k (Nat.lt_of_succ_le hk)).mul (ih (Nat.le_of_succ_le hk))
  have hInit : ContDiffOn ℝ ∞
      (fun x : Fin (n + 2) → R³ ↦ spherePairRotationMatrix p (x (sampleIndex n 0))) U :=
    contDiffOn_spherePairRotationMatrix.comp (contDiff_const.prodMk (hEval 0)).contDiffOn
      (fun x hx ↦ hx.1)
  exact (hProd _ le_rfl).mul (hInit.mul contDiffOn_const)

/-- Actual certified frame and its true full limiting frame have the same
relative first-jet decay as the original whole chord, without assuming
that the chord or the limiting frame is constant across the width. -/
theorem SphereStripCertifiedTails.fullChordJet
    {u : C(Q, UnitSphere)} {R : C(Q, M₃)} (hR : SphereStripCertifiedTails u R)
    (positive : Bool) {ρ : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (rawSphere ∘ stripMap u) S)
    (ha : ContDiffOn ℝ ∞ (fun z : Point ↦ rawSphere (u (side positive, chordParameter z.2))) S)
    (hRaw : FullChordJet (rawSphere ∘ stripMap u)
      (fun z : Point ↦ rawSphere (u (side positive, chordParameter z.2))) (collar positive) ρ) :
    ∀ B ≥ (0 : ℝ), (∀ z ∈ S, ‖fderivWithin ℝ
        (fun w : Point ↦ rawSphere (u (side positive, chordParameter w.2))) S z‖ ≤ B) →
      ContDiffOn ℝ ∞ (fun w : Point ↦ R (side positive, chordParameter w.2)) S ∧
        FullChordJet (stripMap R) (fun w : Point ↦ R (side positive, chordParameter w.2)) (collar positive) ρ := by
  intro B hB hBound
  obtain ⟨n, p, A, r, hr, hdata⟩ := hR positive
  let q₀ := side positive
  let g := tailRotation n (rawSphere p) A
  let l (i : Fin (n + 2)) := sphereTransportSubdivision n i
  let F := fun z (i : Fin (n + 2)) ↦ rawSphere (stripMap u (stripAffineSample (l i : ℝ) z))
  let Fa := fun z (i : Fin (n + 2)) ↦ rawSphere (u (q₀, chordParameter (stripAffineSample (l i : ℝ) z).2))
  let region : Set Point := {z | if positive then r < (stripParameter z.1 : ℝ) else
    (stripParameter z.1 : ℝ) < r}
  have hreg : IsOpen region := by
    have hcont : Continuous (fun z : Point ↦ (stripParameter z.1 : ℝ)) :=
      (contDiff_stripParameter_val (n := ∞)).continuous.comp continuous_fst
    cases positive
    · exact isOpen_lt hcont continuous_const
    · exact isOpen_lt continuous_const hcont
  have hfar : ∀ᶠ s in collar positive, ∀ t ∈ Width, (s, t) ∈ region := by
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

  let sample (q : Q) (j : Fin (n + 2)) :=
    rawSphere (u (q.1, chordIntervalLerp stripTransportMidpoint (l j) q.2))
  have hsample : Continuous sample := continuous_pi fun j ↦
    continuous_raw.comp (u.continuous.comp (continuous_fst.prodMk
      (continuous_chordIntervalLerp continuous_const continuous_const continuous_snd)))
  let C : Set Q := {q | if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r}
  have hC : IsCompact C := IsClosed.isCompact (by
    have hc : Continuous (fun q : Q ↦ (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    cases positive
    · exact isClosed_le hc continuous_const
    · exact isClosed_le continuous_const hc)
  let K := sample '' C
  have hK : IsCompact K := hC.image hsample
  have hi (j : ℕ) (hj : j ≤ n + 1) : l (sampleIndex n j) = sphereTransportSubdivision n j := by
    change sphereTransportSubdivision n (min j (n + 1)) = _
    rw [min_eq_left hj]
  have hSampleRead (q : Q) (j : ℕ) (hj : j ≤ n + 1) :
      sample q (sampleIndex n j) = rawSphere
        (u (q.1, chordIntervalLerp stripTransportMidpoint (sphereTransportSubdivision n j) q.2)) := by
    rw [show sample q (sampleIndex n j) = rawSphere
      (u (q.1, chordIntervalLerp stripTransportMidpoint (l (sampleIndex n j)) q.2)) from rfl, hi j hj]
  have hSample0 (q : Q) : sample q (sampleIndex n 0) = rawSphere (u (q.1, stripTransportMidpoint)) := by
    rw [hSampleRead q 0 (Nat.zero_le _), sphereTransportSubdivision_zero, chordIntervalLerp_start]
  have hIncl : K ⊆ fullChordTailDomain n (rawSphere p) := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [hSample0]
      exact (hdata q hq).2.1
    · rw [hSampleRead q j (Nat.le_of_lt hj), hSampleRead q (j+1) (Nat.succ_le_of_lt hj)]
      exact (hdata q hq).2.2 j hj
  obtain ⟨G, hG, V, hV, hKV, hGg⟩ :=
    exists_smoothReadout_eq_near_compact hK (isOpen_fullChordTailDomain n _) hIncl g
      (contDiffOn_fullChordTailRotation n _ A)
  have hFace : ∀ t : ChordInterval, (q₀,t) ∈ C := by
    intro t
    cases positive <;> exact hr.le
  have hBridge (q : ChordInterval) (t : ℝ) (ht : t ∈ Width) (j : Fin (n + 2)) :
      sample (q, chordParameter t) j = rawSphere (u (q, chordParameter (stripAffineSample (l j : ℝ) (0,t)).2)) := by
    have hq : (stripAffineSample (l j : ℝ) ((0 : ℝ),t)).2 ∈ Width :=
      stripAffineSample_mapsTo (l j).property (show ((0 : ℝ),t) ∈ S from ht)
    simp only [sample, chordParameter_eq_of_mem ht, chordParameter_eq_of_mem hq]
    rfl
  have hAF (z : Point) (hz : z ∈ S) : Fa z = sample (q₀, chordParameter z.2) := by
    funext j
    exact (hBridge q₀ z.2 hz j).symm
  have hFF (z : Point) (hz : z ∈ S) : F z = sample (stripParameter z.1, chordParameter z.2) := by
    funext j
    exact (hBridge (stripParameter z.1) z.2 hz j).symm
  have hEqA (z : Point) (hz : z ∈ S) : R (q₀, chordParameter z.2) = g (Fa z) := by
    rw [hAF z hz]
    let q := (q₀, chordParameter z.2)
    change R q = g (sample q)
    rw [show g (sample q) = sphereTransportMatrix (fun j ↦ sample q (sampleIndex n j)) (n+1) *
        (spherePairRotationMatrix (rawSphere p) (sample q (sampleIndex n 0)) * A) from rfl,
      sphereTransportMatrix_congr_through _ _ _ (hSampleRead q), hSample0 q]
    exact (hdata q (hFace _)).1
  have hFa (z : Point) (hz : z ∈ S) : Fa z ∈ V := by
    rw [hAF z hz]
    exact hKV ⟨_, hFace _, rfl⟩
  have hF (z : Point) (hz : z ∈ region ∩ S) : F z ∈ V := by
    rw [hFF z hz.2]
    apply hKV
    refine ⟨_, ?_, rfl⟩
    have h : if positive then r < (stripParameter z.1 : ℝ) else (stripParameter z.1 : ℝ) < r := hz.1
    cases positive <;> exact h.le
  have hDiff (f : Point → R³) (hf : DifferentiableOn ℝ f S) :
      DifferentiableOn ℝ (fun z j ↦ f (stripAffineSample (l j : ℝ) z)) S := by
    intro z hz
    refine (hasFDerivWithinAt_pi.2 (fun j ↦
      (hf _ (stripAffineSample_mapsTo (l j).property hz)).hasFDerivWithinAt.comp z
        (hasFDerivAt_stripAffineSample (l j : ℝ) z).hasFDerivWithinAt
        (stripAffineSample_mapsTo (l j).property))).differentiableWithinAt
  have hB' (z : Point) (hz : z ∈ S) : ‖fderivWithin ℝ Fa S z‖ ≤ B := by
    let L (j : Fin (n + 2)) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((l j : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let e : Point → R³ := fun z ↦ rawSphere (u (q₀, chordParameter z.2))
    have hDer : HasFDerivWithinAt Fa (ContinuousLinearMap.pi (fun j ↦
        (fderivWithin ℝ e S (stripAffineSample (l j : ℝ) z)).comp (L j))) S z := by
      apply hasFDerivWithinAt_pi.2
      intro j
      exact (ha.differentiableOn (by simp) _ (stripAffineSample_mapsTo (l j).property hz)).hasFDerivWithinAt.comp z
        (hasFDerivAt_stripAffineSample (l j : ℝ) z).hasFDerivWithinAt
        (stripAffineSample_mapsTo (l j).property)
    rw [hDer.fderivWithin (uniqueDiffOn_closedStrip z hz)]
    apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro x
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg x))).2
    intro j
    have hL : ‖L j x‖ ≤ ‖x‖ := by
      change max ‖x.1‖ ‖(l j : ℝ) * x.2‖ ≤ max ‖x.1‖ ‖x.2‖
      rw [norm_mul, Real.norm_of_nonneg (l j).property.1]
      exact max_le (le_max_left _ _)
        ((mul_le_of_le_one_left (norm_nonneg _) (l j).property.2).trans (le_max_right _ _))
    exact ((fderivWithin ℝ e S (stripAffineSample (l j : ℝ) z)).le_opNorm _).trans
      (mul_le_mul (hBound _ (stripAffineSample_mapsTo (l j).property hz)) hL (norm_nonneg _) hB)
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hsample).exists_bound_of_continuousOn (f := id) continuousOn_id
  have hb (z : Point) (hz : z ∈ S) :
      F z ∈ closedBall (0 : Fin (n + 2) → R³) C₀ ∧ Fa z ∈ closedBall (0 : Fin (n + 2) → R³) C₀ := by
    rw [hAF z hz, hFF z hz]
    exact ⟨mem_closedBall_zero_iff.mpr (hC₀ _ (mem_range_self _)),
      mem_closedBall_zero_iff.mpr (hC₀ _ (mem_range_self _))⟩
  have hTail := (hRaw.affineSamples (hu.differentiableOn (by simp)) (ha.differentiableOn (by simp))
      (fun j ↦ (l j : ℝ)) (fun j ↦ (l j).property)).comp
      (hDiff _ (hu.differentiableOn (by simp))) (hDiff _ (ha.differentiableOn (by simp))) G hG hB
      (fun z hz ↦ (hb z hz).1) (fun z hz ↦ (hb z hz).2) hB'
  have hFaSmooth : ContDiffOn ℝ ∞ Fa S := by
    apply contDiffOn_pi.2
    intro j
    have hAff : ContDiff ℝ ∞ (stripAffineSample (l j : ℝ)) :=
      contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.const_smul (l j : ℝ)))
    exact ha.comp hAff.contDiffOn (stripAffineSample_mapsTo (l j).property)
  refine ⟨(hG.comp_contDiffOn hFaSmooth).congr (fun z hz ↦
    (hEqA z hz).trans (hGg (hFa z hz)).symm), ?_⟩
  apply hTail.congr
  · filter_upwards [hfar] with s hs t ht
    have h : (s,t) ∈ region ∩ S := ⟨hs t ht, ht⟩
    refine ⟨(hGg (hF _ h)).trans (hEq h).symm, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hreg.mem_nhds h.1), self_mem_nhdsWithin]
      with z hZ hz
    exact (hGg (hF z ⟨hZ,hz⟩)).trans (hEq ⟨hZ,hz⟩).symm
  · refine Eventually.of_forall fun s t ht ↦ ⟨(hGg (hFa _ ht)).trans (hEqA _ ht).symm, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hGg (hFa _ hz)).trans (hEqA _ hz).symm

end JainFirst.Floer.V4
