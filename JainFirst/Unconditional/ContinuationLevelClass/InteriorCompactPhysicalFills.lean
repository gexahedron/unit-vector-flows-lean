module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClippedSupportReadback
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorConstantCut
public import JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
import Mathlib.Tactic.Linarith
import all JainFirst.Floer.StripBreakPhysicalCuts

/-! Construct the actual complementary fill on the original compactified
strip. Its removed region uses the literal physical radius and both
unaltered ends and side labels remain pointwise unchanged. This part
does not assume or prove a homology formula. -/

@[expose] public noncomputable section

open Complex Set Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

theorem exists_compactified_original_physical_interior_complement
    {M O : Type} [TopologicalSpace M] (L : O → Set M) (lo hi : O) (f : C(Sq,M))
    (hf₀ : ∀ s, f (s,0) ∈ L lo) (hf₁ : ∀ s, f (s,1) ∈ L hi)
    {A B x y d : ℝ} (hd : 0 < d)
    (hA : A < x-d) (hB : x+d < B) (hy₀ : 2*d < y) (hy₁ : y+2*d < 1)
    (p : M) (hPlateau : ∀ z : ℝ × ℝ, z ∈ closedStrip →
      interiorPhysicalRadius x y z ∈ Icc d (2*d) → signedStripPhysicalMap f z = p) :
    ∃ g : C(Sq,M), ∃ _hg₀ : ∀ s, g (s,0) ∈ L lo, ∃ _hg₁ : ∀ s, g (s,1) ∈ L hi,
      (∀ s t : CI, s ≤ stripParameter A ∨ stripParameter B ≤ s → g (s,t) = f (s,t)) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip → d ≤ interiorPhysicalRadius x y z →
        signedStripPhysicalMap g z = signedStripPhysicalMap f z) ∧
      ∀ z : ℝ × ℝ, z ∈ closedStrip → interiorPhysicalRadius x y z ≤ d →
        signedStripPhysicalMap g z = p := by
  let R := interiorSurgeryRadius A B x y
  have hRDef (q : Sq) :
      R q = interiorPhysicalRadius x y (interiorSurgeryClippedLength A B q.1,q.2.val) := rfl
  have hRead (q : Sq) (hq : R q ≤ d) :
      signedStripPhysicalMap f (interiorSurgeryClippedLength A B q.1,q.2.val) = f q :=
    congrArg f (interiorSurgeryRadius_exact_original_inverse hA hB hd.le q hq)
  have hSeam (q : Sq) (hq : R q = d) : f q = p := by
    rw [← hRead q hq.le]
    exact hPlateau _ q.2.property (by rw [← hRDef,hq]; exact ⟨le_rfl,by linarith⟩)
  obtain ⟨_,g,hIn,hOut⟩ := exists_interior_pinch_complementary_fills f R d p hSeam
  have hOwnAtStrip (z : ℝ × ℝ) (hz : z ∈ closedStrip) (hAz : z.1 ∈ Icc A B) :
      R (stripParameter z.1,chordParameter z.2) = interiorPhysicalRadius x y z :=
    (interiorSurgeryRadius_at_original_physical_clock x y z hAz hz).trans
      (interiorPhysicalRadius_eq_nativeCircleRead x y z).symm
  have hLower (s : CI) : d ≤ R (s,0) :=
    (interiorSurgeryRadius_side_clearances (A:=A) (B:=B) (x:=x) (y:=y) (d:=d) (by linarith) (by linarith) s).1
  have hUpper (s : CI) : d ≤ R (s,1) :=
    (interiorSurgeryRadius_side_clearances (A:=A) (B:=B) (x:=x) (y:=y) (d:=d) (by linarith) (by linarith) s).2
  have hg₀ (s : CI) : g (s,0) ∈ L lo := by
    rw [(hOut (s,0) (hLower s)).2]
    exact hf₀ s
  have hg₁ (s : CI) : g (s,1) ∈ L hi := by
    rw [(hOut (s,1) (hUpper s)).2]
    exact hf₁ s
  have hWholeExterior (s t : CI) (h : s ≤ stripParameter A ∨ stripParameter B ≤ s) :
      g (s,t) = f (s,t) :=
    (hOut (s,t) (interiorSurgeryRadius_full_exterior_clearance hA hB hd.le s t h)).2
  have hPhysicalExterior (z : ℝ × ℝ) (hz : z ∈ closedStrip)
      (hRz : d ≤ interiorPhysicalRadius x y z) : signedStripPhysicalMap g z = signedStripPhysicalMap f z := by
    let q : Sq := (stripParameter z.1,chordParameter z.2)
    change g q = f q
    by_cases hInside : z.1 ∈ Icc A B
    · exact (hOut q ((hOwnAtStrip z hz hInside).symm ▸ hRz)).2
    · rcases le_or_gt z.1 A with hlo|hlo
      · exact hWholeExterior q.1 q.2 (Or.inl (stripParameter_strictMono.monotone hlo))
      · have hhi : B ≤ z.1 := le_of_not_gt (fun h ↦ hInside ⟨hlo.le,h.le⟩)
        exact hWholeExterior q.1 q.2 (Or.inr (stripParameter_strictMono.monotone hhi))
  have hFilledCore (z : ℝ × ℝ) (hz : z ∈ closedStrip)
      (hRz : interiorPhysicalRadius x y z ≤ d) : signedStripPhysicalMap g z = p := by
    let q : Sq := (stripParameter z.1,chordParameter z.2)
    have hDiff := abs_le.1 ((abs_first_le_interiorPhysicalRadius x y z).trans hRz)
    have hAz : z.1 ∈ Icc A B := ⟨by linarith [hDiff.1],by linarith [hDiff.2]⟩
    exact (hIn q ((hOwnAtStrip z hz hAz).symm ▸ hRz)).2
  exact ⟨g,hg₀,hg₁,hWholeExterior,hPhysicalExterior,hFilledCore⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_compactified_original_physical_interior_complement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_compactified_original_physical_interior_complement
