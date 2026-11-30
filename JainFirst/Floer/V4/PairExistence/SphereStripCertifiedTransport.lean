module

public import JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.CompactStripPlateau

/-!
# Certified finite tail formulas for selected strip rotations

Keep the non-antipodal denominators proved by the compact subdivisions
and by the longitudinal plateau construction. These conditions include
the limiting chord points in the compact square.
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-- The exact tail formula with all normalizing denominators certified. -/
def SphereStripCertifiedTails (u : C(Q, UnitSphere)) (R : C(Q, M₃)) : Prop :=
  ∀ positive : Bool, ∃ (n : ℕ) (p : UnitSphere) (A : M₃) (r : ℝ),
    (if positive then r < 1 else 0 < r) ∧ ∀ q : Q,
      (if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) →
      let x (j : ℕ) := ofLp (u (q.1, chordIntervalLerp stripTransportMidpoint
        (sphereTransportSubdivision n j) q.2) : Vec3)
      let y := ofLp (u (q.1, stripTransportMidpoint) : Vec3)
      R q = sphereTransportMatrix x (n + 1) * (spherePairRotationMatrix (ofLp (p : Vec3)) y * A) ∧
        (ofLp (p : Vec3) + y) ⬝ᵥ (ofLp (p : Vec3) + y) ≠ 0 ∧
        ∀ j < n + 1, (x j + x (j + 1)) ⬝ᵥ (x j + x (j + 1)) ≠ 0

/-- Choose the actual finite rotation product together with the
non-antipodal certificate on each entire compactified tail. -/
theorem exists_sphereStripTransport_certified (u : C(Q, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) closedStrip) :
    ∃ T : SphereStripTransport u, SphereStripCertifiedTails u T.matrix := by
  have hu' := raw_stripMap_contDiffOn u hu
  let midCurve : C(ChordInterval, UnitSphere) :=
    u.comp ⟨fun r ↦ (r, stripTransportMidpoint), continuous_id.prodMk continuous_const⟩
  obtain ⟨a, b, ha, hab, hb, hnear⟩ := compactizedCenter_close midCurve
  let c : C(ChordInterval, ChordInterval) :=
    ⟨chordIntervalPlateau a b ha hab hb, continuous_chordIntervalPlateau ha hab hb⟩
  let H := stripHorizontalHomotopy u c
  let V := stripVerticalHomotopy u
  obtain ⟨k, hk⟩ := exists_sphereTransportSubdivision H
  obtain ⟨l, hl⟩ := exists_sphereTransportSubdivision V
  let x (j : ℕ) (q : Q) := raw (H (sphereTransportSubdivision k j, q))
  let y (j : ℕ) (q : Q) := raw (V (sphereTransportSubdivision l j, q))
  let X (q : Q) := sphereTransportMatrix (fun j ↦ x j q) (k + 1)
  let Y (q : Q) := sphereTransportMatrix (fun j ↦ y j q) (l + 1)
  let v₀ (q : Q) := raw (midCurve (c q.1))
  let v₁ (q : Q) := raw (midCurve q.1)
  let Z (q : Q) := spherePairRotationMatrix (v₀ q) (v₁ q)
  have hxu (j : ℕ) (q : Q) : x j q ⬝ᵥ x j q = 1 := unitSphere_dotProduct_self _
  have hyu (j : ℕ) (q : Q) : y j q ⬝ᵥ y j q = 1 := unitSphere_dotProduct_self _
  have hxk (j : ℕ) (hj : j < k + 1) (q : Q) :
      (x j q + x (j + 1) q) ⬝ᵥ (x j q + x (j + 1) q) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (hk j hj q)
  have hyl (j : ℕ) (hj : j < l + 1) (q : Q) :
      (y j q + y (j + 1) q) ⬝ᵥ (y j q + y (j + 1) q) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (hl j hj q)
  have hden (q : Q) : (v₀ q + v₁ q) ⬝ᵥ (v₀ q + v₁ q) ≠ 0 :=
    rotationPairDenominator_ne_zero_of_dist_lt (hnear q.1)
  have hxc (j : ℕ) : Continuous (x j) :=
    continuous_raw.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hyc (j : ℕ) : Continuous (y j) :=
    continuous_raw.comp (V.continuous.comp (continuous_const.prodMk continuous_id))
  have hXc : Continuous X := continuous_sphereTransportMatrix x (k + 1) (fun j _ ↦ hxc j) hxk
  have hYc : Continuous Y := continuous_sphereTransportMatrix y (l + 1) (fun j _ ↦ hyc j) hyl
  have hv₀c : Continuous v₀ :=
    continuous_raw.comp (midCurve.continuous.comp (c.continuous.comp continuous_fst))
  have hv₁c : Continuous v₁ := continuous_raw.comp (midCurve.continuous.comp continuous_fst)
  have hZc : Continuous Z := (contDiffOn_spherePairRotationMatrix (n := 0)).continuousOn.comp_continuous
    (hv₀c.prodMk hv₁c) hden
  let R : C(Q, M₃) := ⟨fun q ↦ Y q * (Z q * X q), hYc.mul (hZc.mul hXc)⟩
  have hCertified : SphereStripCertifiedTails u R := by
    intro positive
    let q₀ : Q := (if positive then chordFinish else chordStart, stripTransportMidpoint)
    let r : ℝ := if positive then (1 + b) / 2 else a / 2
    refine ⟨l, midCurve (c q₀.1), X q₀, r, ?_, fun q hq ↦ ?_⟩
    · cases positive
      · exact div_pos ha (by norm_num)
      · change (1 + b) / 2 < (1 : ℝ)
        linarith
    · have hc : c q.1 = c q₀.1 := by
        apply Subtype.ext
        cases positive
        · change (q.1 : ℝ) ≤ a / 2 at hq
          change compactStripPlateau a b q.1 = compactStripPlateau a b (0 : ℝ)
          rw [compactStripPlateau_eq_lower ha hab hb hq,
            compactStripPlateau_eq_lower ha hab hb (by linarith : (0 : ℝ) ≤ a / 2)]
        · change (1 + b) / 2 ≤ (q.1 : ℝ) at hq
          change compactStripPlateau a b q.1 = compactStripPlateau a b (1 : ℝ)
          rw [compactStripPlateau_eq_upper ha hab hb hq,
            compactStripPlateau_eq_upper ha hab hb (by linarith : (1 + b) / 2 ≤ (1 : ℝ))]
      have hX : X q = X q₀ := by
        apply congrArg (fun f ↦ sphereTransportMatrix f (k + 1))
        funext j
        change raw (u (chordIntervalLerp stripTransportMidpoint (sphereTransportSubdivision k j)
          (c q.1), stripTransportMidpoint)) = raw (u (chordIntervalLerp stripTransportMidpoint
          (sphereTransportSubdivision k j) (c q₀.1), stripTransportMidpoint))
        rw [hc]
      have hv : v₀ q = raw (midCurve (c q₀.1)) := congrArg (raw ∘ midCurve) hc
      refine ⟨?_, ?_, fun j hj ↦ hyl j hj q⟩
      · change Y q * (spherePairRotationMatrix (v₀ q) (v₁ q) * X q) =
          Y q * (spherePairRotationMatrix (raw (midCurve (c q₀.1))) (v₁ q) * X q₀)
        rw [hv, hX]
      · change (raw (midCurve (c q₀.1)) + v₁ q) ⬝ᵥ
          (raw (midCurve (c q₀.1)) + v₁ q) ≠ 0
        rw [← hv]
        exact hden q

  refine ⟨⟨R, ?_, ?_, ?_, ?_⟩, hCertified⟩
  · intro q
    exact (SO₃).mul_mem
      (sphereTransportMatrix_mem_specialOrthogonal _ _ (fun j _ ↦ hyu j q) (fun j hj ↦ hyl j hj q))
      ((SO₃).mul_mem
        (spherePairRotationMatrix_mem_specialOrthogonal (unitSphere_dotProduct_self _) (hden q))
        (sphereTransportMatrix_mem_specialOrthogonal _ _ (fun j _ ↦ hxu j q) (fun j hj ↦ hxk j hj q)))
  · intro q
    have hx₀ : x 0 q = raw (u (stripTransportMidpoint, stripTransportMidpoint)) := by
      change raw (u (chordIntervalLerp stripTransportMidpoint (sphereTransportSubdivision k 0)
        (c q.1), stripTransportMidpoint)) = _
      rw [sphereTransportSubdivision_zero, chordIntervalLerp_start]
    have hx₁ : x (k + 1) q = v₀ q := by
      change raw (u (chordIntervalLerp stripTransportMidpoint (sphereTransportSubdivision k (k + 1))
        (c q.1), stripTransportMidpoint)) = raw (u (c q.1, stripTransportMidpoint))
      rw [sphereTransportSubdivision_last, chordIntervalLerp_finish]
    have hy₀ : y 0 q = v₁ q := by
      change raw (u (q.1, chordIntervalLerp stripTransportMidpoint (sphereTransportSubdivision l 0) q.2))
        = raw (u (q.1, stripTransportMidpoint))
      rw [sphereTransportSubdivision_zero, chordIntervalLerp_start]
    have hy₁ : y (l + 1) q = raw (u q) := by
      change raw (u (q.1, chordIntervalLerp stripTransportMidpoint
        (sphereTransportSubdivision l (l + 1)) q.2)) = raw (u q)
      rw [sphereTransportSubdivision_last, chordIntervalLerp_finish]
    change (Y q * (Z q * X q)) *ᵥ raw (u (stripTransportMidpoint, stripTransportMidpoint)) = raw (u q)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hx₀,
      sphereTransportMatrix_mulVec _ _ (fun j _ ↦ hxu j q) (fun j hj ↦ hxk j hj q), hx₁]
    have hZq : Z q *ᵥ v₀ q = v₁ q :=
      spherePairRotationMatrix_mulVec (unitSphere_dotProduct_self _)
        (unitSphere_dotProduct_self _) (hden q)
    have hYq : Y q *ᵥ y 0 q = y (l + 1) q :=
      sphereTransportMatrix_mulVec _ _ (fun j _ ↦ hyu j q) (fun j hj ↦ hyl j hj q)
    rw [hZq, ← hy₀, hYq, hy₁]
  · have hxs (j : ℕ) : ContDiffOn ℝ ∞ (fun z ↦ x j (finPoint z)) closedStrip :=
      horizontalSample_contDiffOn u hu' ha hab hb (sphereTransportSubdivision k j)
    have hys (j : ℕ) : ContDiffOn ℝ ∞ (fun z ↦ y j (finPoint z)) closedStrip :=
      verticalSample_contDiffOn u hu' (sphereTransportSubdivision l j)
    have hXs := contDiffOn_sphereTransportMatrix (fun j z ↦ x j (finPoint z)) (k + 1)
      (fun j _ ↦ hxs j) (fun j hj z _ ↦ hxk j hj (finPoint z))
    have hYs := contDiffOn_sphereTransportMatrix (fun j z ↦ y j (finPoint z)) (l + 1)
      (fun j _ ↦ hys j) (fun j hj z _ ↦ hyl j hj (finPoint z))
    have hv₀ := horizontalSample_contDiffOn u hu' ha hab hb chordFinish
    have hv₁ := verticalSample_contDiffOn u hu' chordStart
    have hv₀s : ContDiffOn ℝ ∞ (fun z ↦ v₀ (finPoint z)) closedStrip := by
      change ContDiffOn ℝ ∞ (fun z : Point ↦ raw (u (chordIntervalPlateau a b ha hab hb
        (stripParameter z.1), stripTransportMidpoint))) closedStrip
      simpa only [chordIntervalLerp_finish] using hv₀
    have hv₁s : ContDiffOn ℝ ∞ (fun z ↦ v₁ (finPoint z)) closedStrip := by
      change ContDiffOn ℝ ∞ (fun z : Point ↦ raw (u (stripParameter z.1, stripTransportMidpoint))) closedStrip
      simpa only [chordIntervalLerp_start] using hv₁
    have hZs := contDiffOn_spherePairRotationMatrix.comp (hv₀s.prodMk hv₁s) (fun z _ ↦ hden (finPoint z))
    exact hYs.mul (hZs.mul hXs)
  · intro positive
    obtain ⟨n, p, A, r, hr, h⟩ := hCertified positive
    exact ⟨n, p, A, r, hr, fun q hq ↦ (h q hq).1⟩

/-- The strong compact step selection on all coordinates of the exact
straightened strip. -/
theorem exists_stripProductTransport_certified {D : Type} [Fintype D]
    (u : C(Q, D → UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap u) closedStrip) :
    ∃ T : StripProductTransport u, ∀ d,
      SphereStripCertifiedTails (stripSphereCoordinate u d) (T.coords d).matrix := by
  classical
  have h (d : D) := exists_sphereStripTransport_certified (stripSphereCoordinate u d)
    ((contMDiff_apply : ContMDiff (sphereProductModel D) (𝓡 2) ∞
      (fun x : D → UnitSphere ↦ x d)).comp_contMDiffOn hu)
  exact ⟨⟨fun d ↦ (h d).choose⟩, fun d ↦ (h d).choose_spec⟩

/-- A PDE-independent native height-strip frame including the explicit
certificate needed for quantitative tail differentiation. -/
theorem exists_heightGraphStripProductTransport_certified
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (X Y : Option V2.Label)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (u : HeightGraphStripMap G X Y) :
    ∃ T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u), ∀ d,
      SphereStripCertifiedTails (stripSphereCoordinate (heightGraphStripStraightenedMap G X Y φ u) d)
        (T.coords d).matrix :=
  exists_stripProductTransport_certified _ (heightGraphStripStraightenedMap_smooth G X Y φ u)

end JainFirst.Floer.V4
