module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryCore

/-! Literal strict reindexing retains the same native geometry for the
actual central or signed level: only the original sequence and its
horizontal clock are composed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

variable {D D' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {σ : ℕ → ℕ} {shift : ℕ → ℝ} {q : ℝ × ℝ}
  {K lo hi : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}

/-- Restrict the original native graph, confinement, readback and true
traces to a strict subsequence. The fixed gauge, compact carrier,
brane embeddings, and frozen data are retained definitionally. -/
def CylindricalBubbleAllSiteGeometry.refineOriginal
    (_A : CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u σ shift D' q K lo hi)
    {τ : ℕ → ℕ} (_hτ : StrictMono τ) :
    CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u (σ ∘ τ) (shift ∘ τ) D' q K lo hi :=
  letI := _A.lowerBoundaryless
  letI := _A.upperBoundaryless
  letI := _A.lowerManifold
  letI := _A.upperManifold
  let hAt := _hτ.tendsto_atTop
  ⟨_A.gauge,_A.first,_A.horizontal,_A.vertical,_A.compact,(fun n ↦ _A.confined (τ n)),
    ⟨_A.graph.graph_compact,(fun n ↦ _A.graph.graph_smooth (τ n)),(fun n ↦ _A.graph.graph_confined (τ n)),
      hAt.eventually _A.graph.native,hAt.eventually _A.graph.graph_equation,
      _A.graph.tame_neighborhood⟩,
    _A.read,_A.smoothRead,hAt.eventually _A.physicalRead,_A.lowerBrane,_A.upperBrane,
    _A.lowerLag,_A.upperLag,_A.lowerClosed,_A.upperClosed,hAt.eventually _A.trace,_A.finish,_A.frozen⟩

@[simp] theorem CylindricalBubbleAllSiteGeometry.refineOriginal_gauge
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u σ shift D' q K lo hi)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    (A.refineOriginal hτ).gauge = A.gauge := rfl

@[simp] theorem CylindricalBubbleAllSiteGeometry.refineOriginal_read
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u σ shift D' q K lo hi)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    (A.refineOriginal hτ).read = A.read := rfl

@[simp] theorem CylindricalBubbleAllSiteGeometry.refineOriginal_lowerBrane
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u σ shift D' q K lo hi)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    (A.refineOriginal hτ).lowerBrane = A.lowerBrane := rfl

@[simp] theorem CylindricalBubbleAllSiteGeometry.refineOriginal_upperBrane
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u σ shift D' q K lo hi)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) :
    (A.refineOriginal hτ).upperBrane = A.upperBrane := rfl

@[simp] theorem CylindricalBubbleAllSiteGeometry.refineOriginal_edgeBrane
    (A : CylindricalBubbleAllSiteGeometry (edge := edge) (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) u σ shift D' q K lo hi)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (top : Bool) :
    (A.refineOriginal hτ).edgeBrane top = A.edgeBrane top := by
  cases top <;> rfl

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometry.refineOriginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometry.refineOriginal
