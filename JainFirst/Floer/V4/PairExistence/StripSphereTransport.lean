module

public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.CompactStripPlateau
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.StripParameterInverse
import all JainFirst.Floer.V4.PairExistence.CompactStripPlateau
import all JainFirst.Floer.Strip

/-!
# Smooth sphere transport on the compactified strip

The horizontal contraction takes place in the actual compact square, with
a smooth finite plateau near each end. One additional rotation carries
the plateau value to the actual stripTransportMidpoint value. A finite transverse
contraction carries this stripTransportMidpoint value to the point on the strip.
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Q" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-- The midpoint used as the fixed origin of strip transport. -/
abbrev stripTransportMidpoint : ChordInterval := ⟨1 / 2, by norm_num⟩
private abbrev raw (x : UnitSphere) : R³ := ofLp (x : Vec3)

private theorem continuous_raw : Continuous (raw : UnitSphere → R³) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)).comp continuous_subtype_val

private theorem chordParameter_eq_of_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    chordParameter r = ⟨r, hr⟩ := projIcc_of_mem zero_le_one hr

private theorem contDiffOn_read_compact_components (u : C(Q, UnitSphere))
    (hu : ContDiffOn ℝ ∞ (raw ∘ stripMap u) closedStrip)
    (f : Point → Point) (hf : ContDiffOn ℝ ∞ f closedStrip)
    (hm : ∀ z ∈ closedStrip, (f z).1 ∈ Ioo (0 : ℝ) 1 ∧ (f z).2 ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun z ↦ raw (u (chordParameter (f z).1, chordParameter (f z).2))) closedStrip := by
  let g (z : Point) : Point := (finiteStripParameter (f z).1, (f z).2)
  have hg : ContDiffOn ℝ ∞ g closedStrip :=
    (contDiffOn_finiteStripParameter.comp hf.fst (fun z hz ↦ (hm z hz).1)).prodMk hf.snd
  refine (hu.comp hg (fun z hz ↦ (hm z hz).2)).congr fun z hz ↦ ?_
  have hr := (hm z hz).1
  have hc : ((chordParameter (f z).1 : ChordInterval) : ℝ) = (f z).1 :=
    congrArg Subtype.val (chordParameter_eq_of_mem ⟨hr.1.le, hr.2.le⟩)
  have he := stripParameter_finiteStripParameter (chordParameter (f z).1) (hc.symm ▸ hr)
  rw [hc] at he
  change _ = raw (u (stripParameter (finiteStripParameter (f z).1), chordParameter (f z).2))
  rw [he]

private theorem raw_stripMap_contDiffOn (u : C(Q, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) closedStrip) :
    ContDiffOn ℝ ∞ (raw ∘ stripMap u) closedStrip := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hi : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ (fun x : UnitSphere ↦ (x : Vec3)) :=
    contMDiff_coe_sphere
  exact L.contDiff.comp_contDiffOn
    ((contMDiffOn_iff_contDiffOn).1 (hi.comp_contMDiffOn hu))

private theorem compactizedCenter_close (c : C(ChordInterval, UnitSphere)) :
    ∃ (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1), ∀ r : ChordInterval,
      dist (c (chordIntervalPlateau a b ha hab hb r)) (c r) < 1 := by
  have h₀ : ContinuousAt c chordStart := c.continuous.continuousAt
  have h₁ : ContinuousAt c chordFinish := c.continuous.continuousAt
  obtain ⟨d₀, hd₀, h₀⟩ := Metric.continuousAt_iff.1 h₀ (1 / 4 : ℝ) (by norm_num)
  obtain ⟨d₁, hd₁, h₁⟩ := Metric.continuousAt_iff.1 h₁ (1 / 4 : ℝ) (by norm_num)
  let a := min (d₀ / 2) (1 / 4)
  let b := 1 - min (d₁ / 2) (1 / 4)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have hm : (0 : ℝ) < min (d₁ / 2) (1 / 4) := lt_min (by positivity) (by norm_num)
  have hb : b < 1 := by dsimp only [b]; linarith
  have hab : a ≤ b := by
    have ha' : a ≤ 1 / 4 := min_le_right _ _
    have hb' : min (d₁ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    dsimp only [b]
    linarith
  have lower (r : ChordInterval) (hr : (r : ℝ) ≤ a) : dist (c r) (c chordStart) < 1 / 4 := by
    apply h₀
    change dist (r : ℝ) 0 < d₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg r.property.1]
    exact (hr.trans (min_le_left _ _)).trans_lt (by linarith)
  have upper (r : ChordInterval) (hr : b ≤ (r : ℝ)) : dist (c r) (c chordFinish) < 1 / 4 := by
    apply h₁
    change dist (r : ℝ) 1 < d₁
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr r.property.2)]
    have hle : min (d₁ / 2) (1 / 4) ≤ d₁ / 2 := min_le_left _ _
    dsimp only [b] at hr
    linarith
  refine ⟨a, b, ha, hab, hb, fun r ↦ ?_⟩
  let p := chordIntervalPlateau a b ha hab hb r
  change dist (c p) (c r) < 1
  by_cases hr₀ : (r : ℝ) ≤ a
  · have hp : (p : ℝ) ≤ a := (compactStripPlateau_mem_lower hab hb hr₀).2
    have h := dist_triangle_right (c p) (c r) (c chordStart)
    linarith [lower p hp, lower r hr₀]
  by_cases hr₁ : b ≤ (r : ℝ)
  · have hp : b ≤ (p : ℝ) := (compactStripPlateau_mem_upper ha hab hr₁).1
    have h := dist_triangle_right (c p) (c r) (c chordFinish)
    linarith [upper p hp, upper r hr₁]
  have h : p = r := Subtype.ext
    (compactStripPlateau_eq_of_mem_middle ha hb (le_of_not_ge hr₀) (le_of_not_ge hr₁))
  rw [h, dist_self]
  exact one_pos

private def stripHorizontalHomotopy (u : C(Q, UnitSphere)) (c : C(ChordInterval, ChordInterval)) :
    C(ChordInterval × Q, UnitSphere) :=
  u.comp ⟨fun z ↦ (chordIntervalLerp stripTransportMidpoint z.1 (c z.2.1), stripTransportMidpoint),
    (continuous_chordIntervalLerp continuous_const continuous_fst
      (c.continuous.comp (continuous_fst.comp continuous_snd))).prodMk continuous_const⟩

private def stripVerticalHomotopy (u : C(Q, UnitSphere)) : C(ChordInterval × Q, UnitSphere) :=
  u.comp ⟨fun z ↦ (z.2.1, chordIntervalLerp stripTransportMidpoint z.1 z.2.2),
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_chordIntervalLerp continuous_const continuous_fst
        (continuous_snd.comp continuous_snd))⟩

private abbrev finPoint (z : Point) : Q := (stripParameter z.1, chordParameter z.2)

private theorem horizontalSample_contDiffOn (u : C(Q, UnitSphere))
    (hu : ContDiffOn ℝ ∞ (raw ∘ stripMap u) closedStrip)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (l : ChordInterval) :
    ContDiffOn ℝ ∞ (fun z ↦ raw (u (chordIntervalLerp stripTransportMidpoint l
      (chordIntervalPlateau a b ha hab hb (stripParameter z.1)), stripTransportMidpoint))) closedStrip := by
  let f (z : Point) : Point := ((1 - (l : ℝ)) * (1 / 2) + (l : ℝ) *
      compactStripPlateau a b (stripParameter z.1), 1 / 2)
  have hval : ContDiff ℝ ∞ (fun z : Point ↦ (stripParameter z.1 : ℝ)) :=
    contDiff_stripParameter_val.comp contDiff_fst
  have hplat := (contDiff_compactStripPlateau a b).comp hval
  have hf : ContDiff ℝ ∞ f := (contDiff_const.add (contDiff_const.mul hplat)).prodMk contDiff_const
  have hm (z : Point) :
      (f z).1 ∈ Ioo (0 : ℝ) 1 ∧ (f z).2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by norm_num [f]⟩
    exact chordIntervalLerp_val_mem_Ioo (a := stripTransportMidpoint)
      (b := chordIntervalPlateau a b ha hab hb (stripParameter z.1)) l (by norm_num)
      (compactStripPlateau_mem_Ioo ha hab hb)
  refine (contDiffOn_read_compact_components u hu f hf.contDiffOn (fun z _ ↦ hm z)).congr ?_
  intro z _
  have h₀ := chordParameter_eq_of_mem (show (f z).1 ∈ Icc (0 : ℝ) 1 from Ioo_subset_Icc_self (hm z).1)
  have h₁ := chordParameter_eq_of_mem (hm z).2
  rw [h₀, h₁]
  rfl

private theorem verticalSample_contDiffOn (u : C(Q, UnitSphere))
    (hu : ContDiffOn ℝ ∞ (raw ∘ stripMap u) closedStrip) (l : ChordInterval) :
    ContDiffOn ℝ ∞ (fun z ↦ raw (u (stripParameter z.1,
      chordIntervalLerp stripTransportMidpoint l (chordParameter z.2)))) closedStrip := by
  let f (z : Point) : Point := (stripParameter z.1, (1 - (l : ℝ)) * (1 / 2) + (l : ℝ) * z.2)
  have hval : ContDiff ℝ ∞ (fun z : Point ↦ (stripParameter z.1 : ℝ)) :=
    contDiff_stripParameter_val.comp contDiff_fst
  have hf : ContDiff ℝ ∞ f := hval.prodMk (by fun_prop)
  have ht (z : Point) (hz : z ∈ closedStrip) : (f z).2 ∈ Icc (0 : ℝ) 1 :=
    (chordIntervalLerp stripTransportMidpoint l (⟨z.2, hz⟩ : ChordInterval)).property
  have hm : ∀ z ∈ closedStrip, (f z).1 ∈ Ioo (0 : ℝ) 1 ∧ (f z).2 ∈ Icc (0 : ℝ) 1 :=
    fun z hz ↦ ⟨stripParameter_val_mem_Ioo z.1, ht z hz⟩
  refine (contDiffOn_read_compact_components u hu f hf.contDiffOn hm).congr ?_
  intro z hz
  have h₀ := chordParameter_eq_of_mem (stripParameter z.1).property
  have h₁ := chordParameter_eq_of_mem (ht z hz)
  rw [h₀, h₁, chordParameter_eq_of_mem (show z.2 ∈ Icc (0 : ℝ) 1 from hz)]
  rfl

/-- Exact rotation transport for a compactified smooth sphere strip. The
frame's starting point is the image of the midpoint of the compact square. -/
structure SphereStripTransport (u : C(Q, UnitSphere)) where
  matrix : C(Q, M₃)
  orthogonal : ∀ q, matrix q ∈ SO₃
  transport : ∀ q, matrix q *ᵥ ofLp (u (stripTransportMidpoint, stripTransportMidpoint) : Vec3) =
    ofLp (u q : Vec3)
  smooth : ContDiffOn ℝ ∞ (fun z : Point ↦ matrix (stripParameter z.1, chordParameter z.2)) closedStrip
  tailFormula : ∀ positive : Bool, ∃ (n : ℕ) (p : UnitSphere) (A : M₃) (r : ℝ),
    (if positive then r < 1 else 0 < r) ∧ ∀ q : Q,
      (if positive then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) →
      matrix q = sphereTransportMatrix
        (fun j ↦ ofLp (u (q.1, chordIntervalLerp stripTransportMidpoint
          (sphereTransportSubdivision n j) q.2) : Vec3)) (n + 1) *
        (spherePairRotationMatrix (ofLp (p : Vec3))
          (ofLp (u (q.1, stripTransportMidpoint) : Vec3)) * A)

/-- Every actual compactified sphere strip with a smooth pullback has the
specified continuous compactified frame and smooth transport on the closed
strip. The construction uses only finite products of explicit rotations. -/
theorem exists_sphereStripTransport (u : C(Q, UnitSphere))
    (hu : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u) closedStrip) :
    Nonempty (SphereStripTransport u) := by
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
  refine ⟨⟨⟨fun q ↦ Y q * (Z q * X q), hYc.mul (hZc.mul hXc)⟩, ?_, ?_, ?_, ?_⟩⟩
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
      change Y q * (spherePairRotationMatrix (v₀ q) (v₁ q) * X q) =
        Y q * (spherePairRotationMatrix (raw (midCurve (c q₀.1))) (v₁ q) * X q₀)
      rw [hv, hX]

end JainFirst.Floer.V4
