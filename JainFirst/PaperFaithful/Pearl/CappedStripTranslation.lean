module

public import JainFirst.PaperFaithful.Pearl.CappedStripHomotopy
public import JainFirst.PaperFaithful.Pearl.SplitSelfStripCappedClasses
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.PaperFaithful.Pearl.SplitSelfStripCappedClasses

/-! The ordinary canonical capped class descends on the literal native
translation quotient, including genuinely time-dependent end chords. -/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

open JainFirst.Native.BlockG2 (lengthShift_start lengthShift_finish)
open JainFirst.PaperFaithful.Pearl.CappedSquare

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Square" => (ChordInterval × ChordInterval)

section Topological

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) (L : Set M)
  (caps : ∀ g : HamiltonianChord A L L,
    SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  {input output : HamiltonianChord A L L}

/-- Translation acts trivially on the canonical ordinary relative
class before the inclusion into any labelled polygon group. -/
theorem selfStripCappedClass_eq_of_translation (u v : Strip A input output)
    (h : ∃ a : ℝ, ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter (s+a),t) = v.map (stripParameter s,t)) :
    selfStripCappedClass A L caps u = selfStripCappedClass A L caps v := by
  obtain ⟨a,ha⟩ := h
  let F (r : ChordInterval) := compactStripShift ((r : ℝ) * a) u.map
  have hF : Continuous F :=
    continuous_compactStripShift.comp ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)
  have hF₀ (r s : ChordInterval) : F r (s,0) ∈ L := by
    simp only [F,compactStripShift_apply]
    exact u.atLower _
  have hF₁ (r s : ChordInterval) : F r (s,1) ∈ L := by
    simp only [F,compactStripShift_apply]
    exact u.atUpper _
  have hOut (r t : ChordInterval) : F r (0,t) = output.val t := by
    change compactStripShift _ _ (chordStart,t) = _
    rw [compactStripShift_apply,lengthShift_start]
    exact u.atOutput t
  have hIn (r t : ChordInterval) : F r (1,t) = input.val t := by
    change compactStripShift _ _ (chordFinish,t) = _
    rw [compactStripShift_apply,lengthShift_finish]
    exact u.atInput t
  have h₀ : F 0 = u.map := by
    change compactStripShift (0*a) u.map = u.map
    rw [zero_mul,compactStripShift_zero]
  have h₁ : F 1 = v.map := by
    change compactStripShift (1*a) u.map = v.map
    rw [one_mul]
    apply compactStripMap_ext
    intro s t
    exact (compactStripShift_finite a u.map s t).trans (ha s t)
  let L' : Unit → Set M := fun _ ↦ L
  have hRel := cappedClass_eq_of_fixedChordFamily L' () (caps output) (caps input)
    F hF hF₀ hF₁ hOut hIn
  have hRel₀ := cappedClass_congr L' () (caps output) (caps input) h₀
    (hF₀ 0) (hF₁ 0) u.atLower u.atUpper (hOut 0) (hIn 0) u.atOutput u.atInput
  have hRel₁ := cappedClass_congr L' () (caps output) (caps input) h₁
    (hF₀ 1) (hF₁ 1) v.atLower v.atUpper (hOut 1) (hIn 1) v.atOutput v.atInput
  exact hRel₀.symm.trans (hRel.trans hRel₁)

theorem selfStripCappedClass_longitudinalShift (u : Strip A input output) (a : ℝ) :
    selfStripCappedClass A L caps (u.longitudinalShift a) = selfStripCappedClass A L caps u := by
  symm
  refine selfStripCappedClass_eq_of_translation A L caps u _ ⟨a,?_⟩
  intro s t
  rw [Strip.longitudinalShift_map,compactStripShift_finite]

/-- Actual class readout on the translation quotient of nonstationary
self-strips, with the chosen reference cap at each generator. -/
def selfStripModuliCappedClass :
    StripModuli (D := A) input output →
      ↥((TopPair.ofSubset (X := TopCat.of M) L).singularHomology Zₘ 2) :=
  Quotient.lift (fun u ↦ selfStripCappedClass A L caps u.val) fun u v h ↦ by
    obtain ⟨a,ha⟩ := h
    exact (selfStripCappedClass_eq_of_translation A L caps v.val u.val
      ⟨a,fun s t ↦ (ha s t).symm⟩).symm

end Topological

section Native

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) (L : Set M)
  (caps : ∀ g : HamiltonianChord A L L,
    SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  {input output : HamiltonianChord A L L}

@[simp] theorem selfStripModuliCappedClass_stripPoint
    (u : {u : Strip A input output // u.Nonstationary}) :
    selfStripModuliCappedClass A L caps (NativeInterface.V2.stripPoint A input output u) =
      selfStripCappedClass A L caps u.val := by
  unfold selfStripModuliCappedClass NativeInterface.V2.stripPoint
  rfl

end Native
end JainFirst.Floer.SplitProduct
