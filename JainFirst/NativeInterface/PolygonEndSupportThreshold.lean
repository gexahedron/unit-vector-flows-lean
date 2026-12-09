module

public import JainFirst.Floer.StripLikeEndLengthShift
public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
import all JainFirst.Floer.StripLikeEndLengthShift

/-! A common finite depth separates the actual marked ends from a
physical weight supported away from their punctures. -/

public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- All ends avoid the topological support beyond one finite depth,
including the two boundary lines of each actual half-strip. -/
theorem exists_commonPolygonEndDepth_avoids_tsupport
    {n : ℕ} {d : Domain n} (a : ∀ i : Fin (n+1), StripLikeEnd d i)
    {χ : ℂ → ℝ} (hχ : tsupport χ ⊆ (range d.puncture)ᶜ) :
    ∃ b ≥ (1 : ℝ), ∀ (i : Fin (n+1)) (q : ℝ × ℝ), q ∈ closedStrip →
      b ≤ signedEndLength i q → (a i).toFun q ∉ tsupport χ := by
  classical
  have hNear (i : Fin (n+1)) : (tsupport χ)ᶜ ∈ 𝓝[d.surface] (d.puncture i) :=
    mem_nhdsWithin_of_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds
      (show d.puncture i ∉ tsupport χ from fun hi ↦ hχ hi (mem_range_self i)))
  choose r hr hMap using fun i ↦ (a i).exists_deepen_mapsTo (hNear i)
  let b : ℝ := 1 + ∑ i, r i
  have hb : (1 : ℝ) ≤ b := by
    dsimp only [b]
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ hr i))
  refine ⟨b,hb,?_⟩
  intro i q hq hDepth
  have hri : r i ≤ b :=
    (Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hs : r i ≤ signedEndLength i q := hri.trans hDepth
  by_cases hi : i = 0
  · let q' : ℝ × ℝ := (q.1+r i,q.2)
    have hq' : q' ∈ endHalfStrip (decide (i=0)) := by
      apply (mem_endHalfStrip_iff_signedEndLength i).2
      refine ⟨?_,hq⟩
      simp only [signedEndLength,ite_eq_left hi] at hs ⊢
      change 0 ≤ -(q.1+r i)
      linarith
    have hShift : StripLikeEnd.lengthShift (decide (i=0)) (r i) q' = q := by
      simp [StripLikeEnd.lengthShift,hi,q']
    have hm := hMap i hq'
    rw [StripLikeEnd.deepen_apply,hShift] at hm
    exact hm
  · let q' : ℝ × ℝ := (q.1-r i,q.2)
    have hq' : q' ∈ endHalfStrip (decide (i=0)) := by
      apply (mem_endHalfStrip_iff_signedEndLength i).2
      refine ⟨?_,hq⟩
      simp only [signedEndLength,ite_eq_right hi] at hs ⊢
      exact sub_nonneg.mpr hs
    have hShift : StripLikeEnd.lengthShift (decide (i=0)) (r i) q' = q := by
      simp [StripLikeEnd.lengthShift,hi,q']
    have hm := hMap i hq'
    rw [StripLikeEnd.deepen_apply,hShift] at hm
    exact hm

end JainFirst.NativeInterface.PolygonEndLocalization
