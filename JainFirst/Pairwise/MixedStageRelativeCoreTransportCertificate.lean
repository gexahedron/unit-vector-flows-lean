module

public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.SpherePairRotation
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Certifying the actual centre transport already returned by Fredholmness

A sphere transport remembers its exact finite tail formula, but not the
non-antipodal certificate of that formula. At a constant chord end one
can shrink the same formula. If the stored initial point is antipodal
to the limiting midpoint, the totalized first rotation has determinant
minus one. Special orthogonality then forces that midpoint to be
constant near the end, and the same formula can be based there instead.

No new transport is chosen. In particular this certificate applies to
the literal transport already retained by the actual nonlinear section.
-/

public noncomputable section

open Function Matrix Metric Set TauCeti WithLp

namespace JainFirst.Floer.V4

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Q" => ChordInterval × ChordInterval
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "onTail" d:max r:max q:max =>
  (ite (d = true) (r ≤ ((q : Q).1 : ℝ)) (((q : Q).1 : ℝ) ≤ r))
local notation "raw" => (fun x : UnitSphere ↦ ofLp (x : Vec3))
local notation "den" p:max y:max => ((raw p + raw y) ⬝ᵥ (raw p + raw y))

private theorem retainedTransport_pair_det (p y : UnitSphere) :
    (spherePairRotationMatrix (raw p) (raw y)).det = if den p y = 0 then -1 else 1 := by
  by_cases h : den p y = 0
  · have hsum : raw p + raw y = 0 := dotProduct_self_eq_zero.mp h
    have hI : reflectionMatrix (0 : R³) (2 / ((0 : R³) ⬝ᵥ 0)) = 1 := by
      ext i j
      simp [reflectionMatrix_apply, Matrix.one_apply]
    have hc : (2 : ℝ) * (raw p ⬝ᵥ raw p) = 2 := by rw [unitSphere_dotProduct_self, mul_one]
    rw [ite_eq_left h, spherePairRotationMatrix, hsum, hI, one_mul, det_reflectionMatrix hc]
  · rw [ite_eq_right h]
    exact (Matrix.mem_specialOrthogonalGroup_iff.mp
      (spherePairRotationMatrix_mem_specialOrthogonal (unitSphere_dotProduct_self p) h)).2

private theorem retainedTransport_same_antipode {p a y : UnitSphere} (ha : den p a = 0) (hy : den p y = 0) :
    raw y = raw a :=
  add_left_cancel ((dotProduct_self_eq_zero.mp hy).trans (dotProduct_self_eq_zero.mp ha).symm)

private theorem retainedTransport_shrink {u : C(Q, UnitSphere)} (d : Bool) (a : UnitSphere)
    (ha : ∀ t, u (side d,t) = a) {r : ℝ} (hr : if d then r < 1 else 0 < r) :
    ∃ r' : ℝ, (if d then r' < 1 else 0 < r') ∧
      ∀ q : Q, onTail d r' q → onTail d r q ∧ dist (u q) a < (1/3 : ℝ) := by
  let : CompactSpace ChordInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  have hu : UniformContinuous (u : Q → UnitSphere) := CompactSpace.uniformContinuous_of_continuous u.continuous
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuous_iff.mp hu (1/3 : ℝ) (by norm_num)
  cases d
  · let r' := min r (η / 2)
    have h₀ : 0 < r := hr
    refine ⟨r',lt_min h₀ (half_pos hη),fun q hq ↦ ?_⟩
    change (q.1 : ℝ) ≤ r' at hq
    refine ⟨hq.trans (min_le_left _ _),?_⟩
    have hD : dist q (chordStart,q.2) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change |(q.1 : ℝ) - 0| < η
      rw [sub_zero, abs_of_nonneg q.1.property.1]
      exact (hq.trans (min_le_right _ _)).trans_lt (half_lt_self hη)
    have hEnd : u (chordStart,q.2) = a := ha q.2
    simpa only [hEnd] using hclose hD
  · let r' := max r (1 - η / 2)
    have h₁ : r < 1 := hr
    refine ⟨r',max_lt h₁ (by linarith),fun q hq ↦ ?_⟩
    change r' ≤ (q.1 : ℝ) at hq
    refine ⟨(le_max_left _ _).trans hq,?_⟩
    have hD : dist q (chordFinish,q.2) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change |(q.1 : ℝ) - 1| < η
      rw [abs_of_nonpos (sub_nonpos.mpr q.1.property.2)]
      have h := (le_max_right r (1 - η / 2)).trans hq
      linarith
    have hEnd : u (chordFinish,q.2) = a := ha q.2
    simpa only [hEnd] using hclose hD

/-- At each constant compactified chord, retain a nonsingular finite
tail formula for this very sphere transport. -/
theorem SphereStripTransport.certifiedTails_of_constantEnds
    {u : C(Q, UnitSphere)} (T : SphereStripTransport u) (a : Bool → UnitSphere)
    (ha : ∀ d t, u (side d,t) = a d) : SphereStripCertifiedTails u T.matrix := by
  intro d
  obtain ⟨n,p,A,r,hr,hOld⟩ := T.tailFormula d
  obtain ⟨r',hr',hShrink⟩ := retainedTransport_shrink d (a d) (ha d) hr
  let x (q : Q) (j : ℕ) := u (q.1,chordIntervalLerp mid (sphereTransportSubdivision n j) q.2)
  let y (q : Q) := u (q.1,mid)
  let V (q : Q) := sphereTransportMatrix (fun j ↦ raw (x q j)) (n + 1)
  have hVert (q : Q) (hq : onTail d r' q) (j : ℕ) :
      den (x q j) (x q (j+1)) ≠ 0 := by
    have h₁ : dist (x q j) (a d) < (1/3 : ℝ) := (hShrink (q.1,chordIntervalLerp mid (sphereTransportSubdivision n j) q.2) hq).2
    have h₂ : dist (x q (j+1)) (a d) < (1/3 : ℝ) :=
      (hShrink (q.1,chordIntervalLerp mid (sphereTransportSubdivision n (j+1)) q.2) hq).2
    apply rotationPairDenominator_ne_zero_of_dist_lt
    linarith [dist_triangle_right (x q j) (x q (j+1)) (a d)]
  have hFormula (q : Q) (hq : onTail d r' q) :
      T.matrix q = V q * (spherePairRotationMatrix (raw p) (raw (y q)) * A) :=
    hOld q (hShrink q hq).1
  have hDet (q : Q) (hq : onTail d r' q) :
      (spherePairRotationMatrix (raw p) (raw (y q))).det * A.det = 1 := by
    have hV : (V q).det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp
      (sphereTransportMatrix_mem_specialOrthogonal _ _ (fun j _ ↦ unitSphere_dotProduct_self (x q j))
        (fun j _ ↦ hVert q hq j))).2
    have hq' := (Matrix.mem_specialOrthogonalGroup_iff.mp (T.orthogonal q)).2
    rwa [hFormula q hq, Matrix.det_mul, hV, one_mul, Matrix.det_mul] at hq'
  have hEnd : onTail d r' (side d,mid) := by
    cases d <;> exact hr'.le
  have hDetEnd : (spherePairRotationMatrix (raw p) (raw (a d))).det * A.det = 1 := by
    simpa only [y, ha d] using hDet (side d,mid) hEnd
  have hA : A.det ≠ 0 := by
    intro he
    rw [he, mul_zero] at hDetEnd
    exact zero_ne_one hDetEnd
  have hD (q : Q) (hq : onTail d r' q) :
      (if den p (y q) = 0 then (-1 : ℝ) else 1) = if den p (a d) = 0 then -1 else 1 := by
    have h := mul_right_cancel₀ hA ((hDet q hq).trans hDetEnd.symm)
    simpa only [retainedTransport_pair_det] using h
  by_cases hap : den p (a d) = 0
  · refine ⟨n,a d,spherePairRotationMatrix (raw p) (raw (a d)) * A,r',hr',fun q hq ↦ ?_⟩
    have hyp : den p (y q) = 0 := by
      by_contra hv
      have hh := hD q hq
      rw [ite_eq_right hv, ite_eq_left hap] at hh
      norm_num at hh
    have hy := retainedTransport_same_antipode hap hyp
    refine ⟨?_,?_,fun j _ ↦ hVert q hq j⟩
    · change T.matrix q = V q * (spherePairRotationMatrix (raw (a d)) (raw (y q)) *
        (spherePairRotationMatrix (raw p) (raw (a d)) * A))
      rw [hFormula q hq, hy, spherePairRotationMatrix_self (unitSphere_dotProduct_self (a d)), one_mul]
    · change den (a d) (y q) ≠ 0
      rw [hy]
      exact rotationPairDenominator_ne_zero_of_dist_lt (x := a d) (y := a d) (by simp)
  · refine ⟨n,p,A,r',hr',fun q hq ↦ ⟨hFormula q hq,?_,fun j _ ↦ hVert q hq j⟩⟩
    change den p (y q) ≠ 0
    intro hv
    have hh := hD q hq
    rw [ite_eq_left hv, ite_eq_right hap] at hh
    norm_num at hh

/-- Certify the same product frame mentioned by an existing spatial
Fredholm witness, not a second choice of transport. -/
theorem StripProductTransport.certifiedTails_of_constantEnds
    {D : Type} [Fintype D] {u : C(Q,D → UnitSphere)} (T : StripProductTransport u)
    (a : Bool → D → UnitSphere) (ha : ∀ d t, u (side d,t) = a d) :
    ∀ i, SphereStripCertifiedTails (stripSphereCoordinate u i) (T.coords i).matrix :=
  fun i ↦ (T.coords i).certifiedTails_of_constantEnds (fun d ↦ a d i)
    (fun d t ↦ congrFun (ha d t) i)

end JainFirst.Floer.V4
