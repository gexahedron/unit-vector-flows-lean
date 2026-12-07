module

public import JainFirst.Unconditional.DiscClassSurgery.Trine
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingTrineIndex

/-!
# Genuine smoothings of a disc face of the local trine datum have native index two

Part (I3) of the lane `disc_face_index/smoothing`, action `local-index-gluing--disc-face-index`,
for `Q = S = F.data a`.

**The notion** (`IsTrineDiscFaceSmoothing b node hε r g`): a face is a chord `x` of `S`, a side and
an element `b` of the original Maslov-two evaluation fibre `TrineFaceFibre F a x side`; a genuine
native smoothing at the node `node` and the scale `ε > 0`, of C⁰-size `r`, is a native strip
`g : Strip S x x` uniformly within `r`, on the compactified square, of the published preglue
`trineFibrePreglue b node hε` (action `face-pregluing`). Existence is not asserted.

**The index**: `TrineNativeIndexTwo g δ` (`SmoothingTrineIndex.lean`): a certified native full
section realization of Fredholm index two at `δ` exists and every certified realization at `δ` has
index two.

**The class**: Agent C's (C4) (`DiscClassSurgery/Trine.lean`, both sides, no hypothesis).

**Hypotheses** (beyond `0 < εL < π`): the original pair acceptance `hAcc` at `δ` (a field of
`OriginalLocalPacket`) and the local relative-chain energy–index law
`LocalRelativeChainEnergyIndexAt (F.data a) δ`; both are retained at the same `F, a, δ` by the one
initial ordinary selection (`SmoothingSelectedIndex.lean`, `Smoothing.lean`).
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
  JainFirst.NativeDiscFacePreglue JainFirst.NativeInterface.V2
  JainFirst.Unconditional.DiscClassSurgery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

local instance smoothingTrineFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}

/-- **Genuine native smoothing of a disc face of the local trine datum.** The native strip `g`
(both full ends the chord `x` of the face) is uniformly within `r`, on the compactified square,
of the published preglue of the face `b` at the node `node` and the scale `ε`. -/
def IsTrineDiscFaceSmoothing {x : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {side : Bool} (b : TrineFaceFibre F aL x side) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ)
    (g : Strip (F.data aL) x x) : Prop :=
  ∀ p : ChordInterval × ChordInterval, dist (g.map p) (trineFibrePreglue b node hε p) < r

/-- **The target at one face of the local trine datum.** There are `ε₁ > 0`, `r > 0` such that
every genuine native smoothing of size `< r` at a scale `ε < ε₁` has retained full native index
two at `δ`. -/
def TrineDiscFaceSmoothingIndexTwo {x : HamiltonianChord (F.data aL) globalTrine globalEquators}
    {side : Bool} (b : TrineFaceFibre F aL x side) (node δ : ℝ) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
    ∀ g : Strip (F.data aL) x x, IsTrineDiscFaceSmoothing b node hε r g → TrineNativeIndexTwo g δ

/-- **(I3), sequence form.** Native strips of `S` approaching the preglues of a face (either side)
at scales `ε n → 0⁺` eventually have retained full native index two at `δ`. -/
theorem trineSmoothing_eventually_nativeIndexTwo (hε : 0 < εL) (hπ : εL < Real.pi) {δ : ℝ}
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (x : HamiltonianChord (F.data aL) globalTrine globalEquators) {side : Bool}
    (b : TrineFaceFibre F aL x side) (node : ℝ)
    (ε : ℕ → ℝ) (hεn : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (F.data aL) x x)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, IsTrineDiscFaceSmoothing b node (hεn n) η (g n)) :
    ∀ᶠ n in atTop, TrineNativeIndexTwo (g n) δ := by
  filter_upwards [eventually_trineSmoothing_class F aL x side b node ε hεn hε₀ g hclose] with n hn
  exact trineFace_nativeIndexTwo_of_class hε hπ hAcc hRel b (g n) hn

/-- **(I3), neighbourhood form: every genuine smoothing has index two.** At every face (either
side, every chord, every fibre element) of the local trine datum and every node. -/
theorem trineDiscFaceSmoothingIndexTwo (hε : 0 < εL) (hπ : εL < Real.pi) {δ : ℝ}
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (node : ℝ) :
    TrineDiscFaceSmoothingIndexTwo b node δ := by
  obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_trineSmoothing_class_nhd F aL x side b node
  exact ⟨ε₁, hε₁, r, hr, fun ε hε' hεlt g hg ↦
    trineFace_nativeIndexTwo_of_class hε hπ hAcc hRel b g (H ε hε' hεlt g hg)⟩

/-- **(I3), from the whole original local packet.** The same, with the pair acceptance read from
`OriginalLocalPacket` of the same `F, a, δ`. -/
theorem trineDiscFaceSmoothingIndexTwo_of_originalPacket (hε : 0 < εL) (hπ : εL < Real.pi)
    {rate δ : ℝ} (hPacket : NativeBaseStage.OriginalLocalPacket εL hε hπ rate δ F aL)
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (node : ℝ) :
    TrineDiscFaceSmoothingIndexTwo b node δ := by
  obtain ⟨gap, hAcc, _⟩ := originalLocalPacket_nativeFields εL hε hπ rate δ F aL hPacket
  exact trineDiscFaceSmoothingIndexTwo hε hπ hAcc hRel b node

end JainFirst.Unconditional.DiscFaceIndex
