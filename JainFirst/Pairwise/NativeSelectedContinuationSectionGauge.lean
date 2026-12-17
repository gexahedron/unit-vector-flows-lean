module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry
public import JainFirst.Native.StripAnalysis.StripPlateauCompactification
import all JainFirst.Floer.StripDomain

/-! A chart-only straightening of the original cylindrical moving boundary.
The inverse shear is tapered by the transverse coordinate, so it leaves the upper
trace untouched. The physical chart is pushed back by the inverse pointwise map;
no equation, Hamiltonian, complete chord path or endpoint datum is replaced. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

theorem continuous_movingBoundaryClock (forward : Bool) :
    Continuous (movingBoundaryClock forward) := by
  let f (s : ℝ) := movingBoundaryClock forward (stripParameter s)
  obtain ⟨c, hc, h₀, h₁⟩ :=
    exists_stripPlateauCompactification f
      (contDiff_movingBoundaryClock_stripParameter forward).continuous
      (if forward then 0 else 1) (if forward then 1 else 0) 1
      (fun s hs ↦ movingBoundaryClock_nonpos forward (by linarith))
      (fun s hs ↦ movingBoundaryClock_one_le forward hs)
  have heq : (c : ChordInterval → ℝ) = movingBoundaryClock forward := by
    funext q
    by_cases hq₀ : (q : ℝ) = 0
    · have hq : q = chordStart := Subtype.ext hq₀
      rw [hq, h₀, movingBoundaryClock_chordStart]
    by_cases hq₁ : (q : ℝ) = 1
    · have hq : q = chordFinish := Subtype.ext hq₁
      rw [hq, h₁, movingBoundaryClock_chordFinish]
    · have hi : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne q.property.1 (Ne.symm hq₀),
          lt_of_le_of_ne q.property.2 hq₁⟩
      exact (congrArg c (stripParameter_finiteStripParameter q hi)).symm.trans
        ((hc _).trans (congrArg (movingBoundaryClock forward)
          (stripParameter_finiteStripParameter q hi)))
  rw [← heq]
  exact c.continuous

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- Only the lower side is straightened. The opposite side is left literally
unchanged even where its projection is not a union of vertical lines. -/
def taperedGaugeClock (q : Square) : ℝ :=
  (1 - (q.2 : ℝ)) * movingBoundaryClock forward q.1

theorem continuous_taperedGaugeClock : Continuous (taperedGaugeClock forward) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    ((continuous_movingBoundaryClock forward).comp continuous_fst)

theorem contDiffOn_taperedGaugeClock :
    ContDiffOn ℝ ∞ (fun z : Point ↦
      taperedGaugeClock forward (stripParameter z.1, chordParameter z.2)) closedStrip := by
  have ht : ContDiffOn ℝ ∞ (fun z : Point ↦ (chordParameter z.2 : ℝ)) closedStrip := by
    refine contDiff_snd.contDiffOn.congr fun z hz ↦ ?_
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  exact (contDiffOn_const.sub ht).mul
    ((contDiff_movingBoundaryClock_stripParameter forward).comp contDiff_fst).contDiffOn

variable {D : Type} [Fintype D]

local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))

/-- The exact paper shear, on the full physical target, acting only on its
complex planar component. -/
def planarGaugeMotion (r : ℝ) (x : M) : M :=
  ((cylindricalTestComplexShear W.C W.H r x.1.1, x.1.2), x.2)

omit [Fintype D] in
@[simp] theorem planarGaugeMotion_zero (x : M) : planarGaugeMotion W 0 x = x := by
  rcases x with ⟨⟨z, x₀⟩, x₁⟩
  simp [planarGaugeMotion]

omit [Fintype D] in
theorem planarGaugeMotion_add (r t : ℝ) (x : M) :
    planarGaugeMotion W r (planarGaugeMotion W t x) = planarGaugeMotion W (r + t) x := by
  simp only [planarGaugeMotion, cylindricalTestComplexShear_add]

theorem contMDiff_planarGaugeMotion :
    ContMDiff ((𝓘(ℝ)).prod I) I ∞ (fun p : ℝ × M ↦ planarGaugeMotion W p.1 p.2) := by
  have hshear : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × ℂ ↦ cylindricalTestComplexShear W.C W.H p.1 p.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_cylindricalTestComplexShear W.C W.H).contMDiff
  have hplan : ContMDiff ((𝓘(ℝ)).prod I) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × M ↦ cylindricalTestComplexShear W.C W.H p.1 p.2.1.1) :=
    hshear.comp (contMDiff_fst.prodMk (contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)))
  exact (hplan.prodMk (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
    (contMDiff_snd.comp contMDiff_snd)

/-- The chart's pointwise smooth fibre change. The inverse uses the same source
point and the opposite sign, so neither the native source nor the boundary
paths are reparametrized. -/
def planarGaugeDiffeomorph (r : ℝ) : M ≃ₘ^∞⟮I, I⟯ M where
  toFun := planarGaugeMotion W r
  invFun := planarGaugeMotion W (-r)
  left_inv x := by rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
  right_inv x := by rw [planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]
  contMDiff_toFun := (contMDiff_planarGaugeMotion W).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_planarGaugeMotion W).comp (contMDiff_const.prodMk contMDiff_id)

omit [Fintype D] in
theorem planarGaugeMotion_lower_iff (c : ChordInterval) (x : M)
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) :
    planarGaugeMotion W (movingBoundaryClock forward c) x ∈
        cobordismFixedBoundaryLower (movingProfile W forward c) K ↔
      x ∈ cobordismFixedBoundaryLower W.outgoingProfile K := by
  change (cylindricalTestComplexShear W.C W.H (movingBoundaryClock forward c) x.1.1 ∈
        range (cobordismFixedPlanarParam (movingProfile W forward c)) ∧ (x.1.2, x.2) ∈ K) ↔
      (x.1.1 ∈ range (cobordismFixedPlanarParam W.outgoingProfile) ∧ (x.1.2, x.2) ∈ K)
  constructor
  · rintro ⟨⟨a, ha⟩, hx⟩
    refine ⟨⟨a, ?_⟩, hx⟩
    apply (cylindricalTestComplexShearHomeomorph W.C W.H
      (movingBoundaryClock forward c)).injective
    refine (movingProfile_eq_shear W forward c a).trans ha
  · rintro ⟨⟨a, ha⟩, hx⟩
    exact ⟨⟨a, (movingProfile_eq_shear W forward c a).symm.trans
      (congrArg (cylindricalTestComplexShear W.C W.H (movingBoundaryClock forward c)) ha)⟩, hx⟩

omit [Fintype D] in
/-- At the top edge the motion is exactly the identity, not merely a map
preserving the set of chord endpoints. -/
theorem planarGaugeMotion_upper (c : ChordInterval) (x : M) :
    planarGaugeMotion W (taperedGaugeClock forward (c, chordFinish)) x = x := by
  simp [taperedGaugeClock]

/-- Pull back only the spatial parametrization of the center; the coefficients
of the continuation section are subsequently evaluated at the pushed-forward
literal physical map, never at this auxiliary centre. -/
def planarGaugePullbackCenter (u : C(Square, M)) : C(Square, M) :=
  ⟨fun q ↦ planarGaugeMotion W (-taperedGaugeClock forward q) (u q),
    (contMDiff_planarGaugeMotion W).continuous.comp
      ((continuous_taperedGaugeClock forward).neg.prodMk u.continuous)⟩

theorem planarGaugePullbackCenter_push (u : C(Square, M)) (q : Square) :
    planarGaugeMotion W (taperedGaugeClock forward q) (planarGaugePullbackCenter W forward u q) = u q := by
  change planarGaugeMotion W (taperedGaugeClock forward q)
    (planarGaugeMotion W (-taperedGaugeClock forward q) (u q)) = u q
  exact (planarGaugeDiffeomorph W (taperedGaugeClock forward q)).right_inv (u q)

theorem planarGaugePullbackCenter_smooth (u : C(Square, M))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (planarGaugePullbackCenter W forward u)) closedStrip :=
  (contMDiff_planarGaugeMotion W).comp_contMDiffOn
    ((contDiffOn_taperedGaugeClock forward).neg.contMDiffOn.prodMk hu)

theorem planarGaugePullbackCenter_lower
    (u : C(Square, M)) (c : ChordInterval)
    (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hu : u (c, chordStart) ∈ cobordismFixedBoundaryLower (movingProfile W forward c) K) :
    planarGaugePullbackCenter W forward u (c, chordStart) ∈
      cobordismFixedBoundaryLower W.outgoingProfile K := by
  apply (planarGaugeMotion_lower_iff W forward c _ K).mp
  have h := planarGaugePullbackCenter_push W forward u (c, chordStart)
  rw [show taperedGaugeClock forward (c, chordStart) = movingBoundaryClock forward c by
    simp [taperedGaugeClock]] at h
  exact h.symm ▸ hu

theorem planarGaugePullbackCenter_upper (u : C(Square, M)) (c : ChordInterval) :
    planarGaugePullbackCenter W forward u (c, chordFinish) = u (c, chordFinish) := by
  have h := planarGaugePullbackCenter_push W forward u (c, chordFinish)
  rwa [planarGaugeMotion_upper] at h

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
