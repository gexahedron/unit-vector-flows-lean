module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorAnnulusControlledPlateau
public import JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedRadius
import all JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle

/-!
# An actual physical annular pinch on the original compactified strip

All points of the original native annulus are in one convex chart
piece. The physical lower/upper boundaries and both full chord ends
are outside that annulus and remain pointwise fixed. Physical values
in its plateau are exactly the recorded attaching point.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Function Metric Set Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

theorem signedSquare_exists_physical_interior_plateau
    {M V O : Type} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : O → Set M) (lo hi : O) (f : C(Sq,M))
    (hf₀ : ∀ s, f (s,0) ∈ L lo) (hf₁ : ∀ s, f (s,1) ∈ L hi)
    {A B x y a c₀ c₁ b : ℝ} (ha : a < c₀) (hc : c₀ ≤ c₁) (hb : c₁ < b)
    (hA : A < x-b) (hB : x+b < B) (_hab : A ≤ B) (hb₀ : 0 ≤ b)
    (hy₀ : b < y) (hy₁ : y+b < 1)
    (ψ : OpenPartialHomeomorph M V) {K : Set V} (hK : Convex ℝ K)
    (hKW : K ⊆ ψ.target) {p : M} (hp : p ∈ ψ.source) (hpK : ψ p ∈ K)
    (hSrc : MapsTo (signedStripPhysicalMap f) (interiorPhysicalRadius x y ⁻¹' Icc a b) ψ.source)
    (hMap : MapsTo (ψ ∘ signedStripPhysicalMap f) (interiorPhysicalRadius x y ⁻¹' Icc a b) K) :
    ∃ g : C(Sq,M), ∃ hg₀ : ∀ s, g (s,0) ∈ L lo, ∃ hg₁ : ∀ s, g (s,1) ∈ L hi,
      signedSquareClass L lo hi f hf₀ hf₁ = signedSquareClass L lo hi g hg₀ hg₁ ∧
      (∀ t : CI, g (0,t) = f (0,t) ∧ g (1,t) = f (1,t)) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip → interiorPhysicalRadius x y z ∈ Icc c₀ c₁ →
        signedStripPhysicalMap g z = p) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        interiorPhysicalRadius x y z ≤ a ∨ b ≤ interiorPhysicalRadius x y z →
        signedStripPhysicalMap g z = signedStripPhysicalMap f z) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip → interiorPhysicalRadius x y z ∈ Icc a b →
        signedStripPhysicalMap g z ∈ ψ.symm '' K) := by
  let R := interiorSurgeryRadius A B x y
  have hDef (q : Sq) :
      R q = interiorPhysicalRadius x y (interiorSurgeryClippedLength A B q.1,q.2.val) := rfl
  have hR₀ (s : CI) : b ≤ R (s,0) :=
    (interiorSurgeryRadius_side_clearances (A:=A) (B:=B) (x:=x) hy₀.le (by linarith [hy₁]) s).1
  have hR₁ (s : CI) : b ≤ R (s,1) :=
    (interiorSurgeryRadius_side_clearances (A:=A) (B:=B) (x:=x) hy₀.le (by linarith [hy₁]) s).2
  have hRLeft (t : CI) : b ≤ R (0,t) :=
    (interiorSurgeryRadius_end_clearances (y:=y) hA hB hb₀ t).1
  have hRRight (t : CI) : b ≤ R (1,t) :=
    (interiorSurgeryRadius_end_clearances (y:=y) hA hB hb₀ t).2
  have hRead (q : Sq) (hq : R q ≤ b) :
      signedStripPhysicalMap f (interiorSurgeryClippedLength A B q.1,q.2.val) = f q :=
    congrArg f (interiorSurgeryRadius_exact_original_inverse hA hB hb₀ q hq)
  have hfSrc : MapsTo f (R ⁻¹' Icc a b) ψ.source := by
    intro q hq
    rw [← hRead q hq.2]
    exact hSrc (by rw [mem_preimage,← hDef]; exact hq)
  have hfMap : MapsTo (ψ ∘ f) (R ⁻¹' Icc a b) K := by
    intro q hq
    change ψ (f q) ∈ K
    rw [← hRead q hq.2]
    exact hMap (by rw [mem_preimage,← hDef]; exact hq)
  obtain ⟨g,H,hFix,hSeam,hControl⟩ := exists_controlled_interior_annulus_plateau
    f R ha hc hb ψ hK hKW hp hpK hfSrc hfMap
  have hG (q : Sq) (hq : R q ≤ a ∨ b ≤ R q) : g q = f q :=
    (H.apply_one q).symm.trans (hFix 1 q hq)
  have hg₀ (s : CI) : g (s,0) ∈ L lo := hG (s,0) (Or.inr (hR₀ s)) ▸ hf₀ s
  have hg₁ (s : CI) : g (s,1) ∈ L hi := hG (s,1) (Or.inr (hR₁ s)) ▸ hf₁ s
  have hClass := signedSquareClass_eq_of_fixed_end_homotopy L lo hi f g hf₀ hf₁ hg₀ hg₁ H
    (signedSquareEnd f 0) (signedSquareEnd f 1)
    (fun t s ↦ hFix t (s,0) (Or.inr (hR₀ s)) ▸ hf₀ s)
    (fun t s ↦ hFix t (s,1) (Or.inr (hR₁ s)) ▸ hf₁ s)
    (fun t x ↦ hFix t (0,x) (Or.inr (hRLeft x)))
    (fun t x ↦ hFix t (1,x) (Or.inr (hRRight x)))
  have hPhys (z : ℝ × ℝ) (hz : z ∈ closedStrip)
      (hInside : z.1 ∈ Icc A B) :
      R (stripParameter z.1,chordParameter z.2) = interiorPhysicalRadius x y z := by
    change interiorSurgeryRadius A B x y (stripParameter z.1,chordParameter z.2) = _
    exact (interiorSurgeryRadius_at_original_physical_clock x y z hInside hz).trans
      (interiorPhysicalRadius_eq_nativeCircleRead x y z).symm
  have hSmallInside (z : ℝ × ℝ) (hZ : interiorPhysicalRadius x y z ≤ b) : z.1 ∈ Icc A B := by
    have hAbs := abs_le.1 ((abs_first_le_interiorPhysicalRadius x y z).trans hZ)
    exact ⟨by linarith [hAbs.1],by linarith [hAbs.2]⟩
  have hFar (z : ℝ × ℝ) (hz : z ∈ closedStrip)
      (hZ : b ≤ interiorPhysicalRadius x y z) :
      b ≤ R (stripParameter z.1,chordParameter z.2) := by
    by_cases hInside : z.1 ∈ Icc A B
    · rw [hPhys z hz hInside]
      exact hZ
    have hOutside : z.1 ≤ A ∨ B ≤ z.1 := by
      by_contra! hh
      exact hInside ⟨hh.1.le,hh.2.le⟩
    apply interiorSurgeryRadius_full_exterior_clearance hA hB hb₀
    rcases hOutside with hL | hU
    · exact Or.inl (stripParameter_strictMono.monotone hL)
    · exact Or.inr (stripParameter_strictMono.monotone hU)
  refine ⟨g,hg₀,hg₁,hClass,fun t ↦
    ⟨hG (0,t) (Or.inr (hRLeft t)),hG (1,t) (Or.inr (hRRight t))⟩,?_,?_,?_⟩
  · intro z hz hPlateau
    have hR := hPhys z hz (hSmallInside z (hPlateau.2.trans hb.le))
    exact hSeam _ (hR.symm ▸ hPlateau)
  · intro z hz hx
    change g (stripParameter z.1,chordParameter z.2) = f (stripParameter z.1,chordParameter z.2)
    apply hG
    rcases hx with hx|hx
    · rw [hPhys z hz (hSmallInside z (hx.trans (ha.le.trans (hc.trans hb.le))))]
      exact Or.inl hx
    · exact Or.inr (hFar z hz hx)
  · intro z hz hx
    have hR := hPhys z hz (hSmallInside z hx.2)
    change g (stripParameter z.1,chordParameter z.2) ∈ _
    rw [← H.apply_one]
    exact hControl 1 _ (hR.symm ▸ hx)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signedSquare_exists_physical_interior_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquare_exists_physical_interior_plateau
