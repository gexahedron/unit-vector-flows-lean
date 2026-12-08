module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadMaximal
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import all JainFirst.Floer.Disc
import all JainFirst.LagrangianBoundaryEnergy

/-! Contradiction from an actually certified new chart, whether a
descendant or an intermediate insertion. Both use the same original
root and physical boundary trace. No source separating chart or new
curve is produced by the finite-size maximality argument. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000

local notation "R2" => (ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K : ι → Set M}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ : ℝ} {N₀ N : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ N₀}
  {Q₀ : FrozenPayloadPackingOn D' p lo hi K P₀}

/-- The literal physical edge of the terminal disc, if any. -/
def NativeFrozenBubblePayload.boundarySide {q : R2} {l h : Set M} :
    NativeFrozenBubblePayload D q l h → Option Bool
  | .sphere .. => none
  | .disc top .. => some top

/-- At the same selected root the actual real trace is constrained to
one original physical brane. Equality of signed side is forced by the
same source height, not an additional compatibility axiom. -/
theorem FrozenPayloadOnChart.real_trace (D' : ContinuationData form) {q : R2} {l h C : Set M}
    {v : ℂ → M} {S : Set ℂ} (Q : FrozenPayloadOnChart D' q l h C v S)
    {top : Bool} (hSide : Q.payload.boundarySide = some top) :
    q.2 = (if top then 1 else 0) ∧
    ∀ z, z.im = 0 → v z ∈ (if top then h else l) := by
  obtain ⟨b,hK,hDom,hRead,hArea,hMark⟩ := Q
  cases b with
  | sphere s hn hp =>
    have he : (none : Option Bool) = some top := hSide
    cases he
  | disc edge hq d hnc hpos =>
    obtain rfl : edge = top := Option.some.inj hSide
    refine ⟨hq,fun z hz ↦ ?_⟩
    have hzS : z ∈ S := hDom.symm ▸ (show z ∈ boundaryHalfPlane from hz.ge)
    rw [← hRead hzS]
    apply d.val.boundary
    have heq : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hz]
    change (z - Complex.I) / (z + Complex.I) ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm,heq]
    simp

theorem FrozenPayloadOnChart.same_real_trace_label (D' : ContinuationData form)
    {q : R2} {l h C : Set M} {v w : ℂ → M} {S T : Set ℂ}
    (Q : FrozenPayloadOnChart D' q l h C v S) (R : FrozenPayloadOnChart D' q l h C w T)
    {top side : Bool} (hQ : Q.payload.boundarySide = some top) (hR : R.payload.boundarySide = some side) :
    top = side := by
  have h := (Q.real_trace D' hQ).1.symm.trans (R.real_trace D' hR).1
  cases top <;> cases side <;> simp_all

/-- A certified insertion uses the same conditional root data. The real
trace of a disc is therefore on the same actual frozen label, and the
existing charts keep their original terminal maps and marks. -/
theorem FrozenPayloadPackingCardMaximal.no_insert_on_original_refinement
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingOn D' p lo hi K P)
    (R : FrozenPayloadPackingRetains Q₀ Q)
    (hMax : FrozenPayloadPackingCardMaximal Q₀ g N)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (root : ι) {a : ℕ → ℝ} {A : ℝ}
    (child : NativePhysicalRootChart u (P.subsequence ∘ ρ) a (p root) A)
    (terminal : FrozenPayloadOnChart (D' root) (p root) (lo root) (hi root) (K root) child.map child.domain)
    (Z : Fin (N + 1) → Finset ℂ)
    (hPair :
      let c : Fin (N+1) → ℕ → ℂ :=
        Fin.lastCases (fun n ↦ compactRootPhysicalCenter child.edge (a n) (child.center n))
          (fun j ↦ P.center j ∘ ρ)
      let r : Fin (N+1) → ℕ → ℝ :=
        Fin.lastCases (fun n ↦ compactRootSignedScale child.edge (child.dilation n))
          (fun j ↦ P.scale j ∘ ρ)
      ∀ i j, i ≠ j → BubbleChartPair c r Z i j) :
    False := by
  let Qr := Q.refineOriginal ρ hρ
  let Rr := R.refineOriginal ρ hρ
  obtain ⟨P',Q',hSeq,_,hKeep,_,_,_,_,_,_⟩ := Qr.appendAtRoot g root child terminal Z hPair
  let iota : Fin N₀ ↪ Fin (N+1) :=
    ⟨fun j ↦ (Rr.indices j).castSucc, fun i j h ↦ Rr.indices.injective (Fin.castSucc_inj.1 h)⟩
  have hRetain : FrozenPayloadPackingRetains Q₀ Q' :=
    { select := Rr.select
      select_strict := Rr.select_strict
      indices := iota
      original_subsequence := hSeq.trans Rr.original_subsequence
      original_center := fun i ↦ (hKeep (Rr.indices i)).1.trans (Rr.original_center i)
      original_scale := fun i ↦ (hKeep (Rr.indices i)).2.1.trans (Rr.original_scale i)
      original_domain := fun i ↦ (hKeep (Rr.indices i)).2.2.1.trans (Rr.original_domain i)
      original_map := fun i ↦ (hKeep (Rr.indices i)).2.2.2.1.trans (Rr.original_map i)
      original_root := fun i ↦ (hKeep (Rr.indices i)).2.2.2.2.1.trans (Rr.original_root i)
      original_mark := fun i ↦ (hKeep (Rr.indices i)).2.2.2.2.2.trans (Rr.original_mark i) }
  exact Nat.not_succ_le_self N (hMax (N+1) P' Q' ⟨hRetain⟩)

/-- Specializing to a parent fixes the same frozen structure and boundary
label. The relative pair when the new chart is intermediate is handled
by the very same insertion argument, with the reordered real scales. -/
theorem FrozenPayloadPackingCardMaximal.no_descendant_at_retained_parent
    (g : FrozenPayloadRootGap D' p lo hi K)
    {P : PhysicalAffinePacking u g.η N} (Q : FrozenPayloadPackingOn D' p lo hi K P)
    (R : FrozenPayloadPackingRetains Q₀ Q)
    (hMax : FrozenPayloadPackingCardMaximal Q₀ g N)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (parent : Fin N) {a : ℕ → ℝ} {A : ℝ}
    (child : NativePhysicalRootChart u (P.subsequence ∘ ρ) a (p (Q.root parent)) A)
    (terminal : FrozenPayloadOnChart (D' (Q.root parent)) (p (Q.root parent)) (lo (Q.root parent))
      (hi (Q.root parent)) (K (Q.root parent)) child.map child.domain)
    (Z : Fin (N + 1) → Finset ℂ)
    (hPair :
      let c : Fin (N+1) → ℕ → ℂ :=
        Fin.lastCases (fun n ↦ compactRootPhysicalCenter child.edge (a n) (child.center n))
          (fun j ↦ P.center j ∘ ρ)
      let r : Fin (N+1) → ℕ → ℝ :=
        Fin.lastCases (fun n ↦ compactRootSignedScale child.edge (child.dilation n))
          (fun j ↦ P.scale j ∘ ρ)
      ∀ i j, i ≠ j → BubbleChartPair c r Z i j) :
    False :=
  FrozenPayloadPackingCardMaximal.no_insert_on_original_refinement g Q R hMax ρ hρ
    (Q.root parent) child terminal Z hPair

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.real_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.real_trace

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.same_real_trace_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.same_real_trace_label

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingCardMaximal.no_insert_on_original_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingCardMaximal.no_insert_on_original_refinement

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingCardMaximal.no_descendant_at_retained_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingCardMaximal.no_descendant_at_retained_parent
