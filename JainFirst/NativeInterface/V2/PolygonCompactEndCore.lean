module

public import JainFirst.Floer.StripLikeEndShortening
import all JainFirst.Floer.StripLikeEndShortening
import all JainFirst.Floer.Polygon

/-! A compact source core behind any fixed strip-length cutoff. -/

open Filter Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.StripLikeEnd

variable {n : ℕ} (d : PolygonDomain n) (ends : ∀ i, StripLikeEnd d i)

/-- Beyond any nonnegative cutoff, the strict tails cover the punctured source
outside an actual compact subset of that same source. -/
theorem exists_compact_core_of_stripEnds (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ d.surface ∧
      ∀ z ∈ d.surface, z ∉ K → ∃ (i : Fin (n+1)) (q : ℝ × ℝ),
        q ∈ endHalfStrip (decide (i = 0)) ∧
        (if i = 0 then q.1 < -R else R < q.1) ∧ (ends i).toFun q = z := by
  let L := R + 1
  have hL : 0 ≤ L := add_nonneg hR zero_le_one
  let shortened := fun i ↦ (ends i).shorten L hL
  choose ε hε hCover using fun i ↦ Metric.mem_nhdsWithin_iff.mp (shortened i).neighborhood
  let B := ⋃ i, ball (d.puncture i) (ε i)
  have hB : IsOpen B := isOpen_iUnion fun _ ↦ isOpen_ball
  refine ⟨closedDisc \ B, (isCompact_closedBall (x := (0 : ℂ)) (r := 1)).diff hB, ?_, ?_⟩
  · intro z hz
    refine ⟨hz.1, ?_⟩
    rintro ⟨i, rfl⟩
    exact hz.2 (mem_iUnion_of_mem i (mem_ball_self (hε i)))
  · intro z hz hK
    have hb : z ∈ B := not_not.mp (fun h ↦ hK ⟨hz.1, h⟩)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hb
    obtain ⟨q,hq,he⟩ := hCover i ⟨hi,hz⟩
    let p := shortenParameter (decide (i = 0)) L q
    refine ⟨i,p,shortenParameter_mapsTo _ hL hq,?_,?_⟩
    · by_cases hi0 : i = 0
      · have hq₀ : q.1 ≤ 0 := by simpa [hi0] using hq.1
        simp [p, shortenParameter, lengthTranslation, hi0, L]
        linarith
      · have hq₀ : 0 ≤ q.1 := by simpa [hi0] using hq.1
        simp [p, shortenParameter, lengthTranslation, hi0, L]
        linarith
    · exact ((ends i).shorten_apply L hL q).symm.trans he

end JainFirst.NativeInterface.V2
