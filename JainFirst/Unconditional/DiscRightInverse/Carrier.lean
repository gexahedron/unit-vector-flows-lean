module

public import JainFirst.Unconditional.DiscRightInverse.Nodal
public import JainFirst.Unconditional.DiscResidual.Faces

/-!
# One bound for the nodal inverses of the complete face carrier (lane `disc_right_inverse`, D3)

The complete disc-face carrier of a stage `s` of a member `P` is
`OrdinaryFaceCarrier P s = Σ (z : chord) (upper : Bool), OrdinaryFaceFibre G φ P s z upper`
(all chords, both sides, all fibre elements; `JainFirst/Unconditional/DiscResidual/Faces.lean`).
It is finite (`finite_ordinaryFaceCarrier`, derived, not assumed).

* `exists_common_nodalFaceInverse`: for every member `P` with `StageWeight G φ P δ`, every stage
  `s ≠ ∅` and every choice of nodes `node : OrdinaryFaceCarrier P s → ℝ`, there are ONE family of
  nodal inverses `data c : NodalFaceInverse … c (node c)` (chosen disc chart, `Q_disc`, `Q_strip`,
  `K`, matched right inverse `R`) and ONE constant `C ≥ 0` with `‖R_c‖ ≤ C` for every face `c`.
  The data and the bound are produced together.
* `exists_common_nodalFaceInverse_at`: the same with one node `s₀` for all faces.
* `exists_common_bound_nodalFaceInverse`: the form `∃ C, ∀ c, ∃ data, ‖data.inverse‖ ≤ C`.
-/

@[expose] public noncomputable section

open Function Set

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- **(D3) One bound for the complete face carrier.** For every member `P`, weight `δ` with
`StageWeight G φ P δ`, stage `s ≠ ∅` and nodes `node c` of the faces `c`, one family of nodal
inverses of all faces and one constant bounding all their matched right inverses. -/
theorem exists_common_nodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (node : OrdinaryFaceCarrier P s → ℝ) :
    ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c)),
      0 ≤ C ∧ ∀ c, (data c).inverseNorm ≤ C := by
  have hfin := finite_ordinaryFaceCarrier (P := P) s
  let data : ∀ c : OrdinaryFaceCarrier P s,
      NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c) := fun c ↦
    Classical.choice (nonempty_nodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c))
  obtain ⟨M, hM⟩ := (Set.finite_range fun c ↦ (data c).inverseNorm).bddAbove
  refine ⟨max M 0, data, le_max_right M 0, fun c ↦ ?_⟩
  exact (hM ⟨c, rfl⟩).trans (le_max_left M 0)

/-- **(D3)** The same with one node `s₀` for all faces of the carrier. -/
theorem exists_common_nodalFaceInverse_at (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) (s₀ : ℝ) :
    ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 s₀),
      0 ≤ C ∧ ∀ c, (data c).inverseNorm ≤ C :=
  exists_common_nodalFaceInverse G φ P hw hs fun _ ↦ s₀

/-- **(D3)** The form `∃ C, ∀ face, ∃ data, ‖R‖ ≤ C`. -/
theorem exists_common_bound_nodalFaceInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (node : OrdinaryFaceCarrier P s → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : OrdinaryFaceCarrier P s,
      ∃ data : NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c), data.inverseNorm ≤ C := by
  obtain ⟨C, data, hC, hb⟩ := exists_common_nodalFaceInverse G φ P hw hs node
  exact ⟨C, hC, fun c ↦ ⟨data c, hb c⟩⟩

end JainFirst.Unconditional.DiscRightInverse
