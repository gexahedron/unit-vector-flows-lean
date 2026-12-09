module

public import JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V4.PinnedRegularity

/-!
# Full weighted norm realization for native charts

The end weights are attached to the actual completion. The source norm includes domain
parameters, compact disc and flow W1,4 norms, and growing weighted end W1,4 norms.
The target uses compact and weighted L4 norms. Both inequalities and integrability are
required, so an infinite seminorm cannot disappear through ENNReal.toReal.

Residual frames must turn precisely the smooth geometric compactly supported sections
into smooth model sections. No Fredholm or norm assertion is a field of a data structure.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V5_1

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Model-valued smooth compact tests on exactly the native residual domain. -/
def ModelTestResidual {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : RawConfiguration (V := V) (E := E) n X)
    (r : ResidualSample → AmbientModel E) : Prop :=
  (∀ p, p ∉ rawResidualDomain n X u → r p = 0) ∧
  (∀ v, HasCompactSupport (fun w ↦ r (.disc v w)) ∧
    tsupport (fun w ↦ r (.disc v w)) ⊆ openDisc ∧
    ContDiffOn ℝ ∞ (fun w ↦ r (.disc v w)) openDisc) ∧
  ∀ v i, HasCompactSupport (fun t ↦ r (.flow v i t)) ∧
    ContDiffOn ℝ ∞ (fun t ↦ r (.flow v i t))
      {t | ResidualSample.flow v i t ∈ rawResidualDomain n X u}

/-- Compact disc region: only genuine transverse-corner tails are removed. -/
def bulkDiscRegion {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ)
    (v : Fin (u.shape.extraVertices + 1)) : Set ℂ :=
  {w | w ∈ openDisc ∧ ¬ treeResidualTails D u R (.disc v.val w)}

/-- Internal intervals are retained in full; only external infinite flow tails are removed. -/
def bulkFlowRegion {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ) (p : u.shape.Port) : Set ℝ :=
  if V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) then
    {s | s ∈ flowInterval u p ∧ ¬ treeResidualTails D u R (.flow p.1.val p.2.val s)} else ∅

/-- Sum the compact L4 norms over the actual finite disc and flow components. -/
def treeBulkNorm {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ) (r : ResidualSample → ℝ) : ℝ :=
  (∑ v, (eLpNorm (fun w ↦ r (.disc v.val w)) 4
    (volume.restrict (bulkDiscRegion D u R v))).toReal) +
    ∑ p : u.shape.Port, (eLpNorm (fun s ↦ r (.flow p.1.val p.2.val s)) 4
      (volume.restrict (bulkFlowRegion D u R p))).toReal

/-- The pure-flow compact region uses the same cutoff as both of its weighted tails. -/
def rawBulkNorm : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℝ → (ResidualSample → ℝ) → ℝ
  | 0, _, u, R, r => treeBulkNorm D u R r
  | 1, _, .inl u, R, r => treeBulkNorm D u R r
  | 1, _, .inr _, R, r =>
      (eLpNorm (fun s ↦ r (.flow 0 0 s)) 4 (volume.restrict (Icc (-R) R))).toReal
  | _ + 2, _, u, R, r => treeBulkNorm D u R r

/-- Finite geometric compact-region norms, without relying on toReal at infinity. -/
def TreeBulkMemLp {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ) (r : ResidualSample → ℝ) : Prop :=
  (∀ v, MemLp (fun w ↦ r (.disc v.val w)) 4
    (volume.restrict (bulkDiscRegion D u R v))) ∧
    ∀ p : u.shape.Port, MemLp (fun s ↦ r (.flow p.1.val p.2.val s)) 4
      (volume.restrict (bulkFlowRegion D u R p))

/-- Integrability on all actual compact components. -/
def RawBulkMemLp : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℝ → (ResidualSample → ℝ) → Prop
  | 0, _, u, R, r => TreeBulkMemLp D u R r
  | 1, _, .inl u, R, r => TreeBulkMemLp D u R r
  | 1, _, .inr _, R, r =>
      MemLp (fun s ↦ r (.flow 0 0 s)) 4 (volume.restrict (Icc (-R) R))
  | _ + 2, _, u, R, r => TreeBulkMemLp D u R r

/-- Smooth source sections on the genuine compact pieces. -/
def TreeBulkSmooth {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ)
    (r : ResidualSample → AmbientModel E) : Prop :=
  (∀ v, ContDiffOn ℝ ∞ (fun w ↦ r (.disc v.val w)) (bulkDiscRegion D u R v)) ∧
    ∀ p : u.shape.Port, ContDiffOn ℝ ∞ (fun s ↦ r (.flow p.1.val p.2.val s))
      (bulkFlowRegion D u R p)

/-- Pure trajectories and treed sections use their actual compact smooth cores. -/
def RawBulkSmooth : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℝ → (ResidualSample → AmbientModel E) → Prop
  | 0, _, u, R, r => TreeBulkSmooth D u R r
  | 1, _, .inl u, R, r => TreeBulkSmooth D u R r
  | 1, _, .inr _, R, r => ContDiffOn ℝ ∞ (fun s ↦ r (.flow 0 0 s)) (Icc (-R) R)
  | _ + 2, _, u, R, r => TreeBulkSmooth D u R r

/-- The source section in the same residual trivialization used by the nonlinear equation. -/
def sourceSection {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X) (b : A.source) :
    ResidualSample → AmbientModel E
  | .disc v w => A.frame 0 (.disc v w)
      (mfderiv 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
        (fun c ↦ rawDiscValue (A.raw c) v w) 0 b)
  | .flow v i t => A.frame 0 (.flow v i t)
      (mfderiv 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
        (fun c ↦ rawFlowValue (g := g) φ n X (A.raw c) v i t) 0 b)

/-- Compact W1,4 includes the actual first derivatives of these model-valued sections. -/
def sectionDerivativeNorm (r : ResidualSample → AmbientModel E) : ResidualSample → ℝ
  | .disc v w => ‖fderiv ℝ (fun z ↦ r (.disc v z)) w‖
  | .flow v i s => ‖deriv (fun t ↦ r (.flow v i t)) s‖

/-- The finite domain and length contributions are read from the actual chart coordinates. -/
def parameterNorm {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X) (b : A.source) : ℝ :=
  match rawTag n X (A.raw 0) with
  | .inl S => ∑ v : Fin (S.extraVertices + 1), ∑ i : Fin (S.arity v + 1),
      ‖fderiv ℝ (fun c ↦ physicalParameters n X (A.raw c) (v.val, i.val)) 0 b‖
  | .inr _ => 0

/-- The complete geometric source norm, with the pinned W1,4 end contribution. -/
def geometricSourceNorm {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (b : A.source) : ℝ :=
  parameterNorm A b +
    rawBulkNorm D n X (A.raw 0) A.cutoff (fun p ↦ ‖sourceSection (g := g) φ A b p‖) +
    rawBulkNorm D n X (A.raw 0) A.cutoff
      (sectionDerivativeNorm (sourceSection (g := g) φ A b)) + sourceTailNorm D φ W A x z b

/-- The complete geometric target norm, including the conformally scaled L4 end reading. -/
def geometricTargetNorm {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (y : A.target) : ℝ :=
  rawBulkNorm D n X (A.raw 0) A.cutoff (fun p ↦ ‖A.observe y p‖) +
    targetTailNorm D φ W A x z y

/-- The literal two-sided norm comparison, on the dense smooth source core and entire target.
The frame equivalence tests genuine smooth bundle sections and excludes an arbitrary frame. -/
def FullPinnedNorms {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Prop :=
  (∀ r, FlowTargetCondition (g := g) φ (A.raw 0) r →
    (TestResidual (g := g) φ (A.raw 0) r ↔
    ModelTestResidual (A.raw 0) (fun p ↦ A.frame 0 p (r p)))) ∧
  (∀ p, MDifferentiableAt 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
    (fun b ↦ physicalValue n X (A.raw b) p) 0) ∧
  (∀ p, DifferentiableAt ℝ (fun b ↦ physicalParameters n X (A.raw b) p) 0) ∧
  (∀ i a, a ∈ endRegion A.cutoff i →
    MDifferentiableAt 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
      (fun b ↦ rawEnd D φ n X (A.raw b) i a) 0) ∧
  (∀ b ∈ A.core,
    RawBulkSmooth D n X (A.raw 0) A.cutoff (sourceSection (g := g) φ A b) ∧
    RawBulkMemLp D n X (A.raw 0) A.cutoff (fun p ↦ ‖sourceSection (g := g) φ A b p‖) ∧
    RawBulkMemLp D n X (A.raw 0) A.cutoff
      (sectionDerivativeNorm (sourceSection (g := g) φ A b))) ∧
  (∀ y, RawBulkMemLp D n X (A.raw 0) A.cutoff (fun p ↦ ‖A.observe y p‖)) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    (∀ b ∈ A.core, c * ‖b‖ ≤ geometricSourceNorm D φ W A x z b ∧
      geometricSourceNorm D φ W A x z b ≤ C * ‖b‖) ∧
    ∀ y, c * ‖y‖ ≤ geometricTargetNorm D φ W A x z y ∧
      geometricTargetNorm D φ W A x z y ≤ C * ‖y‖

/-- Full V4.1-style norm realization for the same native operators, in every positive arity. -/
def FullAnalyticRealization (W : EndWeightData D) (A : NativeAnalyticData D K φ F) : Prop :=
  AnalyticRealization D K φ F W A ∧
    ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u → FullPinnedNorms D φ W (A (n + 1) X x z u) x z

end JainFirst.Floer.V5_1
