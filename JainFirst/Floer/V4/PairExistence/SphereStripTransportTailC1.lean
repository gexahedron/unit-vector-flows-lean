module

public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.Ends
import JainFirst.StripLevelsMatching

/-!
# First-derivative decay of the certified spatial rotation

The actual rotation is a smooth function of finitely many affine samples on
each tail. The certificate supplies the nonzero denominator at the actual
limiting midpoint, so the finite product retains the original end rate.
-/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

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

private theorem sphereTransportMatrix_congr_through (x y : ℕ → R³) (n : ℕ)
    (h : ∀ j ≤ n, x j = y j) : sphereTransportMatrix x n = sphereTransportMatrix y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sphereTransportMatrix, sphereTransportMatrix, h n n.le_succ, h (n + 1) le_rfl,
      ih (fun j hj ↦ h j (hj.trans n.le_succ))]

private def sampleIndex (n j : ℕ) : Fin (n + 2) := ⟨min j (n + 1), by omega⟩

private def tailRotation (n : ℕ) (p : R³) (A : M₃) (x : Fin (n + 2) → R³) : M₃ :=
  sphereTransportMatrix (fun j ↦ x (sampleIndex n j)) (n + 1) *
    (spherePairRotationMatrix p (x (sampleIndex n 0)) * A)

private theorem contDiffAt_spherePairRotationMatrix {x y : R³}
    (h : (x + y) ⬝ᵥ (x + y) ≠ 0) :
    ContDiffAt ℝ 1 (fun p : R³ × R³ ↦ spherePairRotationMatrix p.1 p.2) (x, y) := by
  have hd : Continuous fun p : R³ × R³ ↦ (p.1 + p.2) ⬝ᵥ (p.1 + p.2) := by
    simp only [vec3_dotProduct]
    fun_prop
  exact (contDiffOn_spherePairRotationMatrix (n := 1) _ h).contDiffAt
    ((isOpen_ne_fun hd continuous_const).mem_nhds h)

private theorem contDiffAt_tailRotation (n : ℕ) (p : R³) (A : M₃) (a : UnitSphere)
    (h : (p + ofLp (a : Vec3)) ⬝ᵥ (p + ofLp (a : Vec3)) ≠ 0) :
    ContDiffAt ℝ 1 (tailRotation n p A) (fun _ ↦ ofLp (a : Vec3)) := by
  let x₀ : Fin (n + 2) → R³ := fun _ ↦ ofLp (a : Vec3)
  have hstep : (ofLp (a : Vec3) + ofLp (a : Vec3)) ⬝ᵥ
      (ofLp (a : Vec3) + ofLp (a : Vec3)) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (x := a) (y := a) (by simp)
  have heval (j : ℕ) : ContDiff ℝ 1 (fun x : Fin (n + 2) → R³ ↦ x (sampleIndex n j)) :=
    contDiff_apply ℝ _ _
  have hPair (j : ℕ) : ContDiffAt ℝ 1 (fun x : Fin (n + 2) → R³ ↦
      spherePairRotationMatrix (x (sampleIndex n j)) (x (sampleIndex n (j + 1)))) x₀ := by
    have hp : ContDiffAt ℝ 1 (fun a : R³ × R³ ↦ spherePairRotationMatrix a.1 a.2)
        (x₀ (sampleIndex n j), x₀ (sampleIndex n (j + 1))) :=
      contDiffAt_spherePairRotationMatrix hstep
    exact hp.comp₂ (heval j).contDiffAt (heval (j + 1)).contDiffAt
  have hpath (k : ℕ) : ContDiffAt ℝ 1 (fun x : Fin (n + 2) → R³ ↦
      sphereTransportMatrix (fun j ↦ x (sampleIndex n j)) k) x₀ := by
    induction k with
    | zero => exact contDiffAt_const
    | succ k ih => exact (hPair k).mul ih
  have h₀ : ContDiffAt ℝ 1 (fun x : Fin (n + 2) → R³ ↦
      spherePairRotationMatrix p (x (sampleIndex n 0))) x₀ := by
    have hp : ContDiffAt ℝ 1 (fun _ : Fin (n + 2) → R³ ↦ p) x₀ := contDiffAt_const
    exact (contDiffAt_spherePairRotationMatrix h).comp₂ hp (heval 0).contDiffAt
  exact (hpath (n + 1)).mul (h₀.mul contDiffAt_const)

/-- The actual certified frame converges to its genuine limiting matrix
on the full width, with exponential first-derivative decay at the very
same rate as the raw sphere coordinate. -/
theorem SphereStripCertifiedTails.exists_end_C1
    {u : C(Q, UnitSphere)} {R : C(Q, M₃)} (hR : SphereStripCertifiedTails u R)
    (positive : Bool) {a : UnitSphere} (ha : ∀ t, u (side positive, t) = a)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail positive) (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hRaw : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (rawSphere ∘ stripMap u) S (s, t) ∧
      ‖rawSphere (stripMap u (s, t)) - rawSphere a‖ + ‖fderivWithin ℝ (rawSphere ∘ stripMap u) S (s, t)‖ ≤ C * ρ s) :
    ∃ B > 0, (∀ t, R (side positive, t) = R (side positive, stripTransportMidpoint)) ∧
      ∀ᶠ s in tail positive, ∀ t ∈ Width,
        ‖stripMap R (s, t) - R (side positive, stripTransportMidpoint)‖ +
          ‖fderivWithin ℝ (stripMap R) S (s, t)‖ ≤ B * ρ s := by
  obtain ⟨n, p, A, r, hr, hdata⟩ := hR positive
  let q₀ := side positive
  let x₀ : Fin (n + 2) → R³ := fun _ ↦ rawSphere a
  let g := tailRotation n (rawSphere p) A
  let l (i : Fin (n + 2)) := sphereTransportSubdivision n i
  let F := fun z (i : Fin (n + 2)) ↦ rawSphere (stripMap u (stripAffineSample (l i : ℝ) z))
  have hr₀ : if positive then r ≤ (q₀ : ℝ) else (q₀ : ℝ) ≤ r := by
    cases positive <;> exact hr.le
  have hden : (rawSphere p + rawSphere a) ⬝ᵥ (rawSphere p + rawSphere a) ≠ 0 := by
    simpa only [q₀, ha] using (hdata (q₀, stripTransportMidpoint) hr₀).2.1
  have hEnd (t : ChordInterval) : R (q₀, t) = g x₀ := by
    simpa only [g, tailRotation, x₀, q₀, ha] using (hdata (q₀, t) hr₀).1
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
  have hNonneg : ∀ᶠ s in tail positive, 0 ≤ C * ρ s := by
    filter_upwards [hRaw] with s hs
    exact (by positivity : 0 ≤ ‖rawSphere (stripMap u (s, 0)) - rawSphere a‖ +
      ‖fderivWithin ℝ (rawSphere ∘ stripMap u) S (s, 0)‖).trans (hs 0 (by simp)).2
  have hSample := closedStrip_tail_C1_affineSamples (fun i ↦ (l i : ℝ))
    (fun i ↦ (l i).property) hRaw hNonneg
  obtain ⟨B, hB, hdec⟩ := exists_closedStrip_tail_C1_comp g (contDiffAt_tailRotation n (rawSphere p) A a hden)
    hρ (mul_pos (by norm_num) hC) hSample
  refine ⟨B, hB, fun t ↦ (hEnd t).trans (hEnd _).symm, ?_⟩
  filter_upwards [hdec, hfar] with s hdec hfar
  intro t ht
  have hAt : (s, t) ∈ region ∩ S := ⟨hfar t ht, ht⟩
  have he : stripMap R =ᶠ[𝓝[S] (s, t)] g ∘ F := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hreg.mem_nhds hAt.1), self_mem_nhdsWithin]
      with z hside hz
    exact hEq ⟨hside, hz⟩
  rw [hEq hAt, he.fderivWithin_eq_of_mem ht, hEnd]
  exact hdec t ht

end JainFirst.Floer.V4
