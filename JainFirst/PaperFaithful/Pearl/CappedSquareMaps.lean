module

public import JainFirst.PaperFaithful.Pearl.CappedSquareSource
import all JainFirst.PaperFaithful.Pearl.CappedSquareSource
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.Native.BlockG2ClassSubdivision
import all Mathlib.Topology.Path

/-! Paste the actual caps and strip as a continuous map of the
subdivided square. The paste is continuous in a fixed-chord family. -/

public noncomputable section

open Function Set TauCeti
open scoped unitInterval

namespace JainFirst.PaperFaithful.Pearl.CappedSquare

open Floer Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)

variable {M : Type} [TopologicalSpace M]

private def squarePath (f : C(Square,M)) {a b : C(Interval,M)}
    (h₀ : ∀ t : Interval, f (0,t) = a t) (h₁ : ∀ t : Interval, f (1,t) = b t) : Path a b :=
  ⟨f.curry,ContinuousMap.ext h₀,ContinuousMap.ext h₁⟩

private def pathSquare {a b : C(Interval,M)} (p : Path a b) : C(Square,M) :=
  p.toContinuousMap.uncurry

@[simp] private theorem pathSquare_squarePath (f : C(Square,M)) {a b : C(Interval,M)}
    (h₀ : ∀ t : Interval, f (0,t) = a t) (h₁ : ∀ t : Interval, f (1,t) = b t) :
    pathSquare (squarePath f h₀ h₁) = f := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  rfl

private theorem pathSquare_trans_left {a b c : C(Interval,M)} (p : Path a b) (q : Path b c) :
    (pathSquare (p.trans q)).comp (halfSquare false) = pathSquare p := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change ((p.trans q) (halfInterval false s)) t = (p s) t
  have hs : (halfInterval false s : ℝ) ≤ 1 / 2 := by
    change (s : ℝ) / 2 ≤ 1 / 2
    linarith [s.property.2]
  have he := congrArg (fun f : C(Interval,M) ↦ f t) (Path.extend_trans_of_le_half p q hs)
  rw [Path.extend_apply _ (halfInterval false s).property] at he
  have hparam : 2 * (halfInterval false s : ℝ) = (s : ℝ) := by
    change 2 * ((s : ℝ) / 2) = (s : ℝ)
    ring
  rw [hparam,Path.extend_apply _ s.property] at he
  exact he

private theorem pathSquare_trans_right {a b c : C(Interval,M)} (p : Path a b) (q : Path b c) :
    (pathSquare (p.trans q)).comp (halfSquare true) = pathSquare q := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change ((p.trans q) (halfInterval true s)) t = (q s) t
  have hs : 1 / 2 ≤ (halfInterval true s : ℝ) := by
    change 1 / 2 ≤ ((s : ℝ) + 1) / 2
    linarith [s.property.1]
  have he := congrArg (fun f : C(Interval,M) ↦ f t) (Path.extend_trans_of_half_le p q hs)
  rw [Path.extend_apply _ (halfInterval true s).property] at he
  have hparam : 2 * (halfInterval true s : ℝ) - 1 = (s : ℝ) := by
    change 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ)
    ring
  rw [hparam,Path.extend_apply _ s.property] at he
  exact he

private theorem pathSquare_symm_comp_reverseLength {a b : C(Interval,M)} (p : Path a b) :
    (pathSquare p.symm).comp reverseLength = pathSquare p := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change (p.symm (unitInterval.symm s)) t = (p s) t
  simp only [Path.symm_apply, Function.comp_apply, unitInterval.symm_symm]

variable {L : Set M} {gOut gIn : C(Interval,M)}
  {hOut₀ : gOut 0 ∈ L} {hOut₁ : gOut 1 ∈ L}
  {hIn₀ : gIn 0 ∈ L} {hIn₁ : gIn 1 ∈ L}
  (rOut : SelfChordReferenceCap L gOut hOut₀ hOut₁)
  (rIn : SelfChordReferenceCap L gIn hIn₀ hIn₁)

private def capTrace {g : C(Interval,M)} {h₀ : g 0 ∈ L} {h₁ : g 1 ∈ L}
    (r : SelfChordReferenceCap L g h₀ h₁) : C(Interval,M) :=
  (ContinuousMap.subtypeVal L).comp r.trace.toContinuousMap

private def capPath {g : C(Interval,M)} {h₀ : g 0 ∈ L} {h₁ : g 1 ∈ L}
    (r : SelfChordReferenceCap L g h₀ h₁) : Path (capTrace r) g :=
  squarePath r.map r.map_left r.map_right

variable (f : C(Square,M))
  (hOut : ∀ t : Interval, f (0,t) = gOut t) (hIn : ∀ t : Interval, f (1,t) = gIn t)

private def gluedPath : Path (capTrace rOut) (capTrace rIn) :=
  ((capPath rOut).trans (squarePath f hOut hIn)).trans (capPath rIn).symm

/-- The literal output cap, original strip and reversed input cap
pasted along their full chord paths. -/
def gluedMap : C(Square,M) := pathSquare (gluedPath rOut rIn f hOut hIn)

theorem gluedMap_outputPiece :
    (gluedMap rOut rIn f hOut hIn).comp outputPiece = rOut.map := by
  change ((pathSquare (gluedPath rOut rIn f hOut hIn)).comp (halfSquare false)).comp (halfSquare false) = _
  simp only [gluedPath,pathSquare_trans_left,capPath,pathSquare_squarePath]

theorem gluedMap_stripPiece :
    (gluedMap rOut rIn f hOut hIn).comp stripPiece = f := by
  change ((pathSquare (gluedPath rOut rIn f hOut hIn)).comp (halfSquare false)).comp (halfSquare true) = _
  simp only [gluedPath,pathSquare_trans_left,pathSquare_trans_right,pathSquare_squarePath]

theorem gluedMap_inputPiece :
    (gluedMap rOut rIn f hOut hIn).comp inputPiece = rIn.map := by
  change ((pathSquare (gluedPath rOut rIn f hOut hIn)).comp (halfSquare true)).comp reverseLength = _
  simp only [gluedPath,pathSquare_trans_right,pathSquare_symm_comp_reverseLength,capPath,pathSquare_squarePath]

/-- The pasted map takes the whole outer boundary into exactly its own brane. -/
theorem gluedMap_mapsTo_boundary
    (hf₀ : ∀ s : Interval, f (s,0) ∈ L) (hf₁ : ∀ s : Interval, f (s,1) ∈ L) :
    MapsTo (gluedMap rOut rIn f hOut hIn) boundary L := by
  have hAlong (t : Interval) (hO : ∀ s : Interval, rOut.map (s,t) ∈ L)
      (hF : ∀ s : Interval, f (s,t) ∈ L) (hI : ∀ s : Interval, rIn.map (s,t) ∈ L)
      (s : Interval) : gluedMap rOut rIn f hOut hIn (s,t) ∈ L := by
    change ((gluedPath rOut rIn f hOut hIn) s) t ∈ L
    unfold gluedPath
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact hO _
      · exact hF _
    · exact hI _
  rintro ⟨s,t⟩ hst
  change (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1) at hst
  rcases hst with (rfl | rfl) | (rfl | rfl)
  · change ((gluedPath rOut rIn f hOut hIn) 0) t ∈ L
    rw [Path.source]
    exact (rOut.trace t).property
  · change ((gluedPath rOut rIn f hOut hIn) 1) t ∈ L
    rw [Path.target]
    exact (rIn.trace t).property
  · exact hAlong 0 (fun b ↦ (rOut.map_lower b).symm ▸ hOut₀) hf₀
      (fun b ↦ (rIn.map_lower b).symm ▸ hIn₀) s
  · exact hAlong 1 (fun b ↦ (rOut.map_upper b).symm ▸ hOut₁) hf₁
      (fun b ↦ (rIn.map_upper b).symm ▸ hIn₁) s

/-- Joint continuity for an actual family of middle maps with its
original end chords, holding both chosen caps fixed. -/
theorem continuous_gluedMap_family {T : Type} [TopologicalSpace T]
    (F : T → C(Square,M)) (hF : Continuous F)
    (hFOut : ∀ a (t : Interval), F a (0,t) = gOut t)
    (hFIn : ∀ a (t : Interval), F a (1,t) = gIn t) :
    Continuous fun q : T × Square ↦ gluedMap rOut rIn (F q.1) (hFOut q.1) (hFIn q.1) q.2 := by
  let p (a : T) := squarePath (F a) (hFOut a) (hFIn a)
  have hp : Continuous p := by
    apply Path.continuous_uncurry_iff.mp
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun q : (T × Interval) × Interval ↦ F q.1.1 (q.1.2,q.2)
    exact continuous_eval.comp ((hF.comp continuous_fst.fst).prodMk
      (continuous_fst.snd.prodMk continuous_snd))
  have hLeft : Continuous (fun a : T ↦ (capPath rOut).trans (p a)) :=
    Path.continuous_trans.comp (continuous_const.prodMk hp)
  have hP : Continuous (fun a : T ↦ gluedPath rOut rIn (F a) (hFOut a) (hFIn a)) :=
    Path.continuous_trans.comp (hLeft.prodMk continuous_const)
  have hEval := Path.continuous_uncurry_iff.mpr hP
  exact continuous_eval.comp ((hEval.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)

end JainFirst.PaperFaithful.Pearl.CappedSquare
