module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceFullChord
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTimeJetBound
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-! The two exact fixed/raw edge conditions simultaneously give the trace
idempotents and end planes of the *same* completed domain. For a selected
moving chart this uses its retained raw fixed tube, since the physical
taper leaves the very same prescribed trace-plane domain. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7300000

variable {E W B₀ B₁ H H₀ H₁ M N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [MetricSpace M] [ChartedSpace H M]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Endo" => (E →L[ℝ] E)
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot

theorem exists_continuationActualTracePair
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (hLower : ∀ s, u (s,chordStart) ∈ range j₀) (hUpper : ∀ s, u (s,chordFinish) ∈ range j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S)
    {r : ℝ}
    (huEnd : ∀ b, ContDiffOn ℝ ∞ (fun z : Point ↦ i (u (side b,chordParameter z.2))) S)
    (hFEnd : ∀ b, ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side b,chordParameter z.2)) S)
    (hU : ∀ b, FullChordJet (i ∘ stripMap u) (fun z : Point ↦ i (u (side b,chordParameter z.2)))
      (tail b) (fun s ↦ Real.exp (-r * |s|)))
    (hF : ∀ b, FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side b,chordParameter z.2))
      (tail b) (fun s ↦ Real.exp (-r * |s|))) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame hLower hUpper
    let Q (positive b : Bool) : Submodule ℝ E :=
      if b = true then
        (mfderiv I₁ I j₁ (hUpper (side positive)).choose).range.comap
          (F.frame (side positive,chordFinish)).toContinuousLinearMap.toLinearMap
      else
        (mfderiv I₀ I j₀ (hLower (side positive)).choose).range.comap
          (F.frame (side positive,chordStart)).toContinuousLinearMap.toLinearMap
    ∃ (Proj : Bool → ℝ → Endo) (End : Bool → Bool → Endo),
      (∀ b, ContDiff ℝ ∞ (Proj b)) ∧ (∀ b s, (Proj b s).range = P b s) ∧
      (∀ b s v, Proj b s (Proj b s v) = Proj b s v) ∧
      (∀ positive b, (End positive b).range = Q positive b) ∧
      (∀ positive b v, End positive b (End positive b v) = End positive b v) ∧
      ∀ positive b, ∃ C > (0 : ℝ), ∀ᶠ s in tail positive,
        ‖Proj b s - End positive b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|) := by
  have hB (positive : Bool) := exists_firstJetBound_timeProfile
    (fun t ↦ (i (u (side positive,chordParameter t)), F.matrix (side positive,chordParameter t)))
    ((huEnd positive).prodMk (hFEnd positive))
  obtain ⟨P₀,E₀,hP₀,hR₀,hS₀,hL₀⟩ :=
    exists_continuation_traceProjection_fullChord_limit i j₀ u F chordStart hLower hu huEnd hFEnd hU hF hB
  obtain ⟨P₁,E₁,hP₁,hR₁,hS₁,hL₁⟩ :=
    exists_continuation_traceProjection_fullChord_limit i j₁ u F chordFinish hUpper hu huEnd hFEnd hU hF hB
  let Proj (b : Bool) : ℝ → Endo := if b = true then P₁ else P₀
  let End (p b : Bool) : Endo := if b = true then E₁ p else E₀ p
  refine ⟨Proj,End,?_,?_,?_,?_,?_,?_⟩
  · intro b
    cases b
    · exact hP₀
    · exact hP₁
  · intro b s
    cases b
    · exact (hR₀ s _ (hLower (stripParameter s)).choose_spec).1
    · exact (hR₁ s _ (hUpper (stripParameter s)).choose_spec).1
  · intro b s v
    cases b
    · obtain ⟨he,hid⟩ := hR₀ s _ (hLower (stripParameter s)).choose_spec
      exact hid _ (he ▸ (show P₀ s v ∈ (P₀ s).range from ⟨v,rfl⟩))
    · obtain ⟨he,hid⟩ := hR₁ s _ (hUpper (stripParameter s)).choose_spec
      exact hid _ (he ▸ (show P₁ s v ∈ (P₁ s).range from ⟨v,rfl⟩))
  · intro p b
    cases b
    · exact (hS₀ p _ (hLower (side p)).choose_spec).1
    · exact (hS₁ p _ (hUpper (side p)).choose_spec).1
  · intro p b v
    cases b
    · obtain ⟨he,hid⟩ := hS₀ p _ (hLower (side p)).choose_spec
      exact hid _ (he ▸ (show E₀ p v ∈ (E₀ p).range from ⟨v,rfl⟩))
    · obtain ⟨he,hid⟩ := hS₁ p _ (hUpper (side p)).choose_spec
      exact hid _ (he ▸ (show E₁ p v ∈ (E₁ p).range from ⟨v,rfl⟩))
  · intro p b
    cases b
    · exact hL₀ p
    · exact hL₁ p

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
