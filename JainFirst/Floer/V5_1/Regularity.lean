module

public import JainFirst.Floer.V5_1.Native
public import JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V4.PinnedEnds
import all JainFirst.Floer.V4.PinnedRegularity
import all TauCeti.Analysis.Fredholm.Basic

/-!
# The native operator, regularity, grading and fixed end weight

A nonlinear chart contains coordinate data only. Its realization is a separate open
predicate: the observed section is the actual CR/flow residual, every smooth admissible
family lifts, and the Banach norms are compared with geometric section norms. The same
operator is used for Fredholmness, regularity and grading. All isolated orbits are still
counted, so a failed regularity proof cannot be repaired by deleting singular solutions.

The corner gap is tested on variations with the actual two Lagrangian boundary conditions.
A single positive weight below that gap is chosen per generator, before any polygon.
The multiplier is V4.1's growing exp(delta * abs(s)) on both input and output ends.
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

/-- The fixed normed tangent model of the ambient sphere product. -/
abbrev AmbientModel (E : Type) := Dart E → EuclideanSpace ℝ (Fin 2)

/-- Raw off-shell trees and trajectories, with the same topologies as the native maps. -/
abbrev RawConfiguration : (n : ℕ) → (Fin (n + 1) → Option V2.Label) → Type
  | 0, X => TreedMap (V := V) (E := E) X
  | 1, X => TreedMap (V := V) (E := E) X ⊕ PureMap (V := V) (E := E) (X 0) (X 1)
  | _ + 2, X => TreedMap (V := V) (E := E) X

/-- Forget only the equations of a native configuration. -/
def rawConfiguration : ∀ n X x z, NativeConfiguration D K φ F n X x z →
    RawConfiguration (V := V) (E := E) n X
  | 0, _, _, _, u => u.val
  | 1, _, _, _, .inl u => .inl u.val
  | 1, _, _, _, .inr u => .inr u.val
  | _ + 2, _, _, _, u => u.val

/-- Boundary, incidence, energy and stability conditions, with no differential equation. -/
def TreedAdmissible {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (u : TreedMap (V := V) (E := E) X) : Prop :=
  u.shape.Valid ∧ TreedOnSides (G := G) (g := g) X u ∧
  (∀ v, let d := u.domain v
    let Y := X ∘ u.shape.position v
    let f := closedExtension (u.map v)
    ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ f (d.surface ∪ {w | ∃ i,
      V2.decoration (u.shape.left X ⟨v, i⟩) =
        V2.decoration (u.shape.right X ⟨v, i⟩) ∧ w = d.puncture i}) ∧
    IntegrableOn ((polygonData D K _ Y d).energyDensity f) openDisc ∧
    ((∀ a b : closedDisc, u.map v a = u.map v b) → 2 ≤ u.shape.arity v)) ∧
  (∀ p t, u.path p t ∈ decoratedLabels G g (u.shape.left X p) ∩
    decoratedLabels G g (u.shape.right X p)) ∧
  (∀ p, (p.2 ≠ 0 ∨ p.1 = 0) → u.length p = 0) ∧
  (∀ p, ¬ u.shape.Used p → ∀ t, u.path p t = u.mark p) ∧
  (∀ p, u.shape.Used p →
    V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) →
    ContMDiff 𝓘(ℝ) (braneModel V E
      (V2.decoration (u.shape.left X p))) ∞ (u.trajectory p)) ∧
  (∀ v w i, u.shape.parent v = some ⟨w, i⟩ →
    let p : u.shape.Port := ⟨v, 0⟩;
    V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) ∧
    0 < u.length p ∧ u.path p 0 = u.mark ⟨w, i.succ⟩ ∧ u.path p 1 = u.mark p ∧
    ∀ t : ChordInterval, u.path p t = placedParam G φ g _
      (u.trajectory p (u.length p * (t : ℝ)))) ∧
  (let p : u.shape.Port := ⟨0, 0⟩;
    u.path p 0 = generatorPoint G φ g D.morse z ∧ u.path p 1 = u.mark p ∧
    ∀ t : ChordInterval, (t : ℝ) ≠ 0 →
      (V2.decoration (X 0) = V2.decoration (X (Fin.last n)) →
        u.path p t = placedParam G φ g _ (u.trajectory p (1 - (t : ℝ)⁻¹))) ∧
      (V2.decoration (X 0) ≠ V2.decoration (X (Fin.last n)) →
        u.path p t = generatorPoint G φ g D.morse z)) ∧
  ∀ k, let p : u.shape.Port := ⟨(u.shape.leaf k).1, (u.shape.leaf k).2.succ⟩;
    u.path p 0 = u.mark p ∧ u.path p 1 = generatorPoint G φ g D.morse (x k) ∧
    ∀ t : ChordInterval, (t : ℝ) ≠ 1 →
      (V2.decoration (X k.castSucc) = V2.decoration (X k.succ) →
        u.path p t = placedParam G φ g _ (u.trajectory p ((1 - (t : ℝ))⁻¹ - 1))) ∧
      (V2.decoration (X k.castSucc) ≠ V2.decoration (X k.succ) →
        u.path p t = generatorPoint G φ g D.morse (x k))

/-- Off-shell pure trajectories have the same endpoints and compactification. -/
def PureAdmissible (X Y : Option V2.Label) (x z : D.Generators X Y)
    (u : PureMap (V := V) (E := E) X Y) : Prop :=
  V2.decoration X = V2.decoration Y ∧
  ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration X)) ∞ u.trajectory ∧
  (∀ t, u.path t ∈ decoratedLabels G g X ∩ decoratedLabels G g Y) ∧
  u.path 0 = generatorPoint G φ g D.morse z ∧
  u.path 1 = generatorPoint G φ g D.morse x ∧
  (∀ t : ChordInterval, (t : ℝ) ∈ Ioo 0 1 →
    u.path t = placedParam G φ g _
      (u.trajectory (Real.log ((t : ℝ) / (1 - (t : ℝ))))))

/-- The off-shell admissible locus on which the actual section is defined. -/
def Admissible : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (_x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (_z : D.Generators (X 0) (X (Fin.last n))),
    RawConfiguration (V := V) (E := E) n X → Prop
  | 0, X, x, z, u => TreedAdmissible D K φ X x z u
  | 1, X, x, z, .inl u => TreedAdmissible D K φ X x z u
  | 1, X, x, z, .inr u => PureAdmissible D φ (X 0) (X 1) (x 0) z u
  | _ + 2, X, x, z, u => TreedAdmissible D K φ X x z u

/-- CR samples and Morse ODE samples are separate components of the target section. -/
inductive ResidualSample where
  /-- A disc interior sample. -/
  | disc (vertex : ℕ) (point : ℂ)
  /-- A sample on an actual used flow edge. -/
  | flow (vertex port : ℕ) (time : ℝ)

/-- Physical flow intervals; unused trajectory extensions have no analytic directions. -/
def flowInterval {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (p : u.shape.Port) : Set ℝ :=
  if ¬ u.shape.Used p then ∅ else if p.2 = 0 then
    if p.1 = 0 then Iic 0 else Icc 0 (u.length p) else Ici 0

/-- The CR/ODE residual of a tree, in the actual ambient tangent coordinates. -/
def treeResidual {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ResidualSample → AmbientModel E
  | .disc v w => if hv : v < u.shape.extraVertices + 1 then
      let a : Fin (u.shape.extraVertices + 1) := ⟨v, hv⟩
      let d := u.domain a
      let Q := polygonData D K _ (X ∘ u.shape.position a) d
      let f := closedExtension (u.map a)
      if w ∈ openDisc then Q.derivative f w Complex.I -
        Q.complexStructure w (f w) (Q.derivative f w 1) else 0
    else 0
  | .flow v i s => if hv : v < u.shape.extraVertices + 1 then
      if hi : i < u.shape.arity ⟨v, hv⟩ + 1 then
        let p : u.shape.Port := ⟨⟨v, hv⟩, ⟨i, hi⟩⟩
        if s ∈ flowInterval u p ∧
            V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) then
          mfderiv (braneModel V E (V2.decoration (u.shape.left X p)))
            (sphereProductModel (Dart E)) (placedParam G φ g _) (u.trajectory p s)
              (mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p)))
                (u.trajectory p) s 1 - F.vector n X u.shape p s (u.trajectory p s))
        else 0
      else 0
    else 0

/-- The pure ODE residual, using the very same placement differential. -/
def pureResidual (X Y : Option V2.Label) (u : PureMap (V := V) (E := E) X Y) :
    ResidualSample → AmbientModel E
  | .disc _ _ => 0
  | .flow v i s => if v = 0 ∧ i = 0 then
      mfderiv (braneModel V E (V2.decoration X)) (sphereProductModel (Dart E))
        (placedParam G φ g _) (u.trajectory s)
          (mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration X)) u.trajectory s 1 -
            F.pure X (u.trajectory s)) else 0

/-- The actual section whose derivative is required by every native analytic chart. -/
def nativeResidual : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ResidualSample → AmbientModel E
  | 0, _, u => treeResidual D K φ F u
  | 1, _, .inl u => treeResidual D K φ F u
  | 1, X, .inr u => pureResidual (g := g) φ F (X 0) (X 1) u
  | _ + 2, _, u => treeResidual D K φ F u

/-- Disc maps, labelled paths, marks and lengths, ignoring off-interval extensions. -/
inductive PhysicalSample where
  /-- A disc-map sample. -/
  | disc (vertex : ℕ) (point : closedDisc)
  /-- A compactified labelled path. -/
  | path (vertex port : ℕ) (time : ChordInterval)

/-- Actual map values of a raw tree. -/
def treeValue {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : PhysicalSample → (Dart E → UnitSphere)
  | .disc v w => if hv : v < u.shape.extraVertices + 1 then u.map ⟨v, hv⟩ w
      else u.path ⟨0, 0⟩ 0
  | .path v i t => if hv : v < u.shape.extraVertices + 1 then
      if hi : i < u.shape.arity ⟨v, hv⟩ + 1 then u.path ⟨⟨v, hv⟩, ⟨i, hi⟩⟩ t
      else u.path ⟨0, 0⟩ 0 else u.path ⟨0, 0⟩ 0

/-- Physical observations fixed before any Banach completion. -/
def physicalValue : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    PhysicalSample → (Dart E → UnitSphere)
  | 0, _, u => treeValue u
  | 1, _, .inl u => treeValue u
  | 1, _, .inr u => fun | .disc _ _ => u.path 0 | .path _ _ t => u.path t
  | _ + 2, _, u => treeValue u

/-- Circle-valued punctures and lengths, avoiding derivatives of cut angle coordinates. -/
def treeParameters {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ℕ × ℕ → ℂ × ℝ := fun ⟨v, i⟩ ↦
  if hv : v < u.shape.extraVertices + 1 then
    if hi : i < u.shape.arity ⟨v, hv⟩ + 1 then
      ((u.domain ⟨v, hv⟩).puncture ⟨i, hi⟩, u.length ⟨⟨v, hv⟩, ⟨i, hi⟩⟩)
    else 0 else 0

/-- Finite domain coordinates; pure trajectories have no disc parameters. -/
def physicalParameters : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℕ × ℕ → ℂ × ℝ
  | 0, _, u => treeParameters u
  | 1, _, .inl u => treeParameters u
  | 1, _, .inr _ => 0
  | _ + 2, _, u => treeParameters u

/-- The discrete stratum, retained even for constant component maps. -/
def rawTag : ∀ n X, RawConfiguration (V := V) (E := E) n X → TreedShape n ⊕ Unit
  | 0, _, u => .inl u.shape
  | 1, _, .inl u => .inl u.shape
  | 1, _, .inr _ => .inr ()
  | _ + 2, _, u => .inl u.shape

/-- The external port on a raw tree, with output at zero. -/
def externalPort {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (i : Fin (n + 1)) : u.shape.Port :=
  Fin.cases ⟨0, 0⟩ (fun j ↦ ⟨(u.shape.leaf j).1, (u.shape.leaf j).2.succ⟩) i

/-- Disc or trajectory values on the actual external ends. -/
def treeEnd {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (i : Fin (n + 1)) (a : ℝ × ℝ) :
    Dart E → UnitSphere :=
  let p := externalPort u i
  if V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) then
    placedParam G φ g _ (u.trajectory p a.1)
  else closedExtension (u.map p.1)
    (((D.polygon _ (X ∘ u.shape.position p.1) (u.domain p.1)).endChart p.2).toFun a)

/-- Moving end coordinates used when differentiating a native Banach chart. -/
def rawEnd : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    Fin (n + 1) → ℝ × ℝ → (Dart E → UnitSphere)
  | 0, _, u => treeEnd D φ u
  | 1, _, .inl u => treeEnd D φ u
  | 1, X, .inr u => fun _ a ↦ placedParam G φ g (V2.decoration (X 0)) (u.trajectory a.1)
  | _ + 2, _, u => treeEnd D φ u

/-- Physical equality retains all marked maps and lengths, excluding invisible extensions. -/
def PhysicallyEqual {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (a b : RawConfiguration (V := V) (E := E) n X) : Prop :=
  rawTag n X a = rawTag n X b ∧ physicalValue n X a = physicalValue n X b ∧
    physicalParameters n X a = physicalParameters n X b

/-- Extend only to read the disc-interior values of an off-shell map. -/
def rawDiscValue {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : RawConfiguration (V := V) (E := E) n X) (v : ℕ) (w : ℂ) :
    Dart E → UnitSphere :=
  physicalValue n X u (.disc v
    (if h : w ∈ closedDisc then ⟨w, h⟩ else ⟨0, by simp [closedDisc]⟩))

/-- The ambient value of a physical tree trajectory. -/
def treeFlowValue {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (v i : ℕ) (t : ℝ) : Dart E → UnitSphere :=
  if hv : v < u.shape.extraVertices + 1 then
    if hi : i < u.shape.arity ⟨v, hv⟩ + 1 then
      let p : u.shape.Port := ⟨⟨v, hv⟩, ⟨i, hi⟩⟩
      placedParam G φ g _ (u.trajectory p t)
    else u.path ⟨0, 0⟩ 0 else u.path ⟨0, 0⟩ 0

/-- The actual flow values used to test smooth target sections. -/
def rawFlowValue : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℕ → ℕ → ℝ → (Dart E → UnitSphere)
  | 0, _, u => treeFlowValue (g := g) φ u
  | 1, _, .inl u => treeFlowValue (g := g) φ u
  | 1, X, .inr u => fun _ _ s ↦ placedParam G φ g (V2.decoration (X 0)) (u.trajectory s)
  | _ + 2, _, u => treeFlowValue (g := g) φ u

/-- Interior samples in the actual CR and flow target, with unused extensions excluded. -/
def treeResidualDomain {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ResidualSample → Prop
  | .disc v w => v < u.shape.extraVertices + 1 ∧ w ∈ openDisc
  | .flow v i s => ∃ (hv : v < u.shape.extraVertices + 1)
      (hi : i < u.shape.arity ⟨v, hv⟩ + 1),
      let p : u.shape.Port := ⟨⟨v, hv⟩, ⟨i, hi⟩⟩
      V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) ∧
        s ∈ interior (flowInterval u p)

/-- The domain of smooth compactly supported tests in the native target. -/
def rawResidualDomain : ∀ n X, RawConfiguration (V := V) (E := E) n X → Set ResidualSample
  | 0, _, u => {p | treeResidualDomain u p}
  | 1, _, .inl u => {p | treeResidualDomain u p}
  | 1, _, .inr _ => {p | match p with
    | .disc _ _ => False
    | .flow v i _ => v = 0 ∧ i = 0}
  | _ + 2, _, u => {p | treeResidualDomain u p}

/-- ODE residuals lie in the actual parameter-manifold tangent image, not a free ambient copy. -/
def treeFlowRange {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (v i : ℕ) (s : ℝ) : Submodule ℝ (AmbientModel E) :=
  if hv : v < u.shape.extraVertices + 1 then
    if hi : i < u.shape.arity ⟨v, hv⟩ + 1 then
      let p : u.shape.Port := ⟨⟨v, hv⟩, ⟨i, hi⟩⟩
      (mfderiv (braneModel V E (V2.decoration (u.shape.left X p)))
        (sphereProductModel (Dart E)) (placedParam G φ g _) (u.trajectory p s)).range
    else ⊥ else ⊥

/-- The pure and treed ODE targets are the actual brane tangent images along the trajectories. -/
def rawFlowRange : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℕ → ℕ → ℝ → Submodule ℝ (AmbientModel E)
  | 0, _, u => treeFlowRange (g := g) φ u
  | 1, _, .inl u => treeFlowRange (g := g) φ u
  | 1, X, .inr u => fun _ _ s ↦
      (mfderiv (braneModel V E (V2.decoration (X 0))) (sphereProductModel (Dart E))
        (placedParam G φ g _) (u.trajectory s)).range
  | _ + 2, _, u => treeFlowRange (g := g) φ u

/-- Intrinsic Morse target constraint, separate from model-frame smoothness. -/
def FlowTargetCondition {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : RawConfiguration (V := V) (E := E) n X)
    (r : ResidualSample → AmbientModel E) : Prop :=
  ∀ v i s, r (.flow v i s) ∈ rawFlowRange (g := g) φ n X u v i s

/-- All smooth compactly supported sections, not merely the range of the linearized operator. -/
def TestResidual {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : RawConfiguration (V := V) (E := E) n X)
    (r : ResidualSample → AmbientModel E) : Prop :=
  FlowTargetCondition (g := g) φ u r ∧
  (∀ p, p ∉ rawResidualDomain n X u → r p = 0) ∧
  (∀ v, HasCompactSupport (fun w ↦ r (.disc v w)) ∧
    tsupport (fun w ↦ r (.disc v w)) ⊆ openDisc ∧
    ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)).tangent ∞
      (fun w ↦ (⟨rawDiscValue u v w, r (.disc v w)⟩ :
        TangentBundle (sphereProductModel (Dart E)) (Dart E → UnitSphere))) openDisc) ∧
  ∀ v i, HasCompactSupport (fun t ↦ r (.flow v i t)) ∧
    ContMDiffOn 𝓘(ℝ) (sphereProductModel (Dart E)).tangent ∞
      (fun t ↦ (⟨rawFlowValue (g := g) φ n X u v i t, r (.flow v i t)⟩ :
        TangentBundle (sphereProductModel (Dart E)) (Dart E → UnitSphere)))
      {t | ResidualSample.flow v i t ∈ rawResidualDomain n X u}

/-- A Banach chart contains only coordinates and maps, with no Fredholm or index theorem. -/
structure NativeOperatorChart (n : ℕ) (X : Fin (n + 1) → Option V2.Label) where
  /-- Source completion. -/
  source : Type
  /-- Normed source structure. -/
  [sourceNorm : NormedAddCommGroup source]
  /-- Real source scalars. -/
  [sourceSpace : NormedSpace ℝ source]
  /-- Source completeness. -/
  [sourceComplete : CompleteSpace source]
  /-- Target completion. -/
  target : Type
  /-- Normed target structure. -/
  [targetNorm : NormedAddCommGroup target]
  /-- Real target scalars. -/
  [targetSpace : NormedSpace ℝ target]
  /-- Target completeness. -/
  [targetComplete : CompleteSpace target]
  /-- Actual off-shell coordinates. -/
  raw : source → RawConfiguration (V := V) (E := E) n X
  /-- Dense smooth source core, asserted in the realization predicate. -/
  core : Submodule ℝ source
  /-- The nonlinear equation in target coordinates. -/
  nonlinear : source → target
  /-- Observe all CR and physical ODE residual samples. -/
  observe : target →ₗ[ℝ] (ResidualSample → AmbientModel E)
  /-- A residual trivialization; geometric smoothness is a separate realization guard. -/
  frame : source → ResidualSample → AmbientModel E ≃L[ℝ] AmbientModel E
  /-- Cutoff separating the compact region from the fixed end tails. -/
  cutoff : ℝ

attribute [instance] NativeOperatorChart.sourceNorm NativeOperatorChart.sourceSpace
  NativeOperatorChart.sourceComplete NativeOperatorChart.targetNorm
  NativeOperatorChart.targetSpace NativeOperatorChart.targetComplete

/-- The operator is the derivative of the actual nonlinear section, not an extra choice. -/
abbrev NativeOperatorChart.linearization {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X) := fderiv ℝ A.nonlinear 0

/-- Base points of intrinsic CR and ODE residual fibres. -/
def rawResidualBase : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ResidualSample → (Dart E → UnitSphere)
  | _, _, u, .disc v w => rawDiscValue u v w
  | n, X, u, .flow v i s => rawFlowValue (g := g) φ n X u v i s

/-- A smooth bundle frame along the actual coordinate family, with smooth inverse.
Raw coordinate matrices need not be smooth across changes of the ambient tangent atlas. -/
def FrameRealization {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X) (U : Set A.source) : Prop :=
  ∀ p,
    ContMDiffOn (𝓘(ℝ, A.source).prod (sphereProductModel (Dart E)).tangent)
      (𝓘(ℝ, A.source).prod 𝓘(ℝ, AmbientModel E)) 1
      (fun q : A.source × TangentBundle (sphereProductModel (Dart E))
        (Dart E → UnitSphere) ↦ (q.1, A.frame q.1 p q.2.2))
      {q | q.1 ∈ U ∧ q.2.1 = rawResidualBase (g := g) φ n X (A.raw q.1) p} ∧
    ContMDiffOn (𝓘(ℝ, A.source).prod 𝓘(ℝ, AmbientModel E))
      (𝓘(ℝ, A.source).prod (sphereProductModel (Dart E)).tangent) 1
      (fun q : A.source × AmbientModel E ↦ (q.1,
        (⟨rawResidualBase (g := g) φ n X (A.raw q.1) p, (A.frame q.1 p).symm q.2⟩ :
          TangentBundle (sphereProductModel (Dart E)) (Dart E → UnitSphere))))
      (U ×ˢ univ)

/-- Faithful smooth coordinates and the exact CR/ODE section on the off-shell locus.
All smooth finite-dimensional admissible families must lift locally. -/
def NativeOperatorChart.Realizes {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (u : NativeConfiguration D K φ F n X x z) : Prop :=
  ∃ U : Set A.source, IsOpen U ∧ 0 ∈ U ∧
    PhysicallyEqual (A.raw 0) (rawConfiguration D K φ F n X x z u) ∧
    Dense (A.core : Set A.source) ∧ Injective A.observe ∧
    Dense {y : A.target | TestResidual (g := g) φ (A.raw 0)
      (fun p ↦ (A.frame 0 p).symm (A.observe y p))} ∧
    (∀ r, TestResidual (g := g) φ (A.raw 0) r →
      ∃ y, ∀ p, A.observe y p = A.frame 0 p (r p)) ∧
    FrameRealization (g := g) φ A U ∧
    ContDiffOn ℝ 1 A.nonlinear U ∧
    (∀ b ∈ U, b ∈ A.core → Admissible D K φ n X x z (A.raw b) ∧
      ∀ p, A.observe (A.nonlinear b) p =
        A.frame b p (nativeResidual D K φ F n X (A.raw b) p)) ∧
    (∀ b ∈ U, A.nonlinear b = 0 ↔ ∃ v : NativeConfiguration D K φ F n X x z,
      PhysicallyEqual (A.raw b) (rawConfiguration D K φ F n X x z v)) ∧
    (∀ b ∈ U, ∀ c ∈ U, PhysicallyEqual (A.raw b) (A.raw c) → b = c) ∧
    (∀ (a : ℕ) (f : (Fin a → ℝ) → RawConfiguration (V := V) (E := E) n X),
      (∀ t, rawTag n X (f t) = rawTag n X (f 0)) →
      (∀ t, Admissible D K φ n X x z (f t)) →
      (∀ p, ContMDiff 𝓘(ℝ, Fin a → ℝ) (sphereProductModel (Dart E)) ∞
        (fun t ↦ physicalValue n X (f t) p)) →
      (∀ p, ContDiff ℝ ∞ (fun t ↦ physicalParameters n X (f t) p)) →
      (∃ R > (0 : ℝ), ∀ t i a, a ∈ endHalfStrip (decide (i = 0)) → R < |a.1| →
        rawEnd D φ n X (f t) i a = rawEnd D φ n X (f 0) i a) →
      PhysicallyEqual (f 0) (A.raw 0) →
      ∃ b : (Fin a → ℝ) → A.source, b 0 = 0 ∧ ContDiffAt ℝ 1 b 0 ∧
        ∀ᶠ t in 𝓝 0, b t ∈ U ∩ A.core ∧ PhysicallyEqual (A.raw (b t)) (f t)) ∧
    Injective (fun b : A.source ↦
      ((fun p ↦ mfderiv 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
        (fun c ↦ physicalValue n X (A.raw c) p) 0 b),
        fun p ↦ fderiv ℝ (fun c ↦ physicalParameters n X (A.raw c) p) 0 b))


/-- Generatorwise end choices, shared by every native polygon and every source restriction. -/
structure EndWeightData where
  /-- Fixed ambient tangent chart at the corner or Morse end. -/
  center : ∀ X Y, D.Generators X Y → (Dart E → UnitSphere)
  /-- The growing exponential rate. -/
  weight : ∀ X Y, D.Generators X Y → ℝ
  /-- A lower bound for the absolute asymptotic operator. -/
  gap : ∀ X Y, D.Generators X Y → ℝ

/-- A quantitative gap for the actual transverse-corner operator with zero end Hamiltonian. -/
def CornerSpectralGap (X Y : Option V2.Label)
    (p : ↥(decoratedLabels G g X ∩ decoratedLabels G g Y))
    (c : Dart E → UnitSphere) (γ : ℝ) : Prop :=
  0 < γ ∧ p.val ∈
    (trivializationAt (AmbientModel E) (TangentSpace (sphereProductModel (Dart E))) c).baseSet ∧
  ∀ f : ℝ → ℝ → (Dart E → UnitSphere),
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) (sphereProductModel (Dart E)) ∞
      (fun a : ℝ × ℝ ↦ f a.1 a.2) (Ioo (-1) 1 ×ˢ Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, f 0 t = p.val) →
    (∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      f r t ∈ (trivializationAt (AmbientModel E)
        (TangentSpace (sphereProductModel (Dart E))) c).baseSet) →
    (∀ r ∈ Ioo (-1 : ℝ) 1, f r 0 ∈ decoratedLabels G g X ∧
      f r 1 ∈ decoratedLabels G g Y) →
    let v := fun t ↦ V4.chordVariation (I := sphereProductModel (Dart E)) c f t
    let a := fun t ↦ deriv (fun r ↦
      V4.endTangentRead (I := sphereProductModel (Dart E)) c (f r t)
        ((D.pairJ X Y t).toEndomorphism (f r t)
          (mfderiv 𝓘(ℝ) (sphereProductModel (Dart E)) (f r) t 1))) 0
    MemLp v 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    MemLp a 2 (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ENNReal.ofReal γ * eLpNorm v 2 (volume.restrict (Icc (0 : ℝ) 1)) ≤
      eLpNorm a 2 (volume.restrict (Icc (0 : ℝ) 1))

/-- Fixed tangent-chart reading on a parameter manifold, without an unnecessary metric instance. -/
def morseTangentRead (X : Option V2.Label)
    (c a : braneSpace V E (V2.decoration X))
    (v : TangentSpace (braneModel V E (V2.decoration X)) a) :
    braneModelSpace V E (V2.decoration X) :=
  ((trivializationAt (braneModelSpace V E (V2.decoration X))
    (TangentSpace (braneModel V E (V2.decoration X))) c)
      (Bundle.TotalSpace.mk' (braneModelSpace V E (V2.decoration X)) a v)).2

/-- The Morse-end gap is the first variation of the actual negative-gradient field. -/
def MorseSpectralGap (X : Option V2.Label) (p : Critical D.morse (V2.decoration X))
    (γ : ℝ) : Prop :=
  0 < γ ∧ F.pure X p.val = 0 ∧
    ∀ f : ℝ → braneSpace V E (V2.decoration X),
      ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration X)) ∞ f → f 0 = p.val →
      let v : braneModelSpace V E (V2.decoration X) :=
        morseTangentRead (V := V) (E := E) X p.val (f 0)
          (mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration X)) f 0 1)
      let a : ℝ → braneModelSpace V E (V2.decoration X) := fun r ↦
        morseTangentRead (V := V) (E := E) X p.val (f r)
          (F.pure X (f r))
      γ * ‖v‖ ≤ ‖deriv a 0‖

/-- Every weight is strictly below a quantitative gap for its actual asymptotic equation. -/
def AdmissibleEndWeights (W : EndWeightData D) : Prop :=
  ∀ X Y (a : D.Generators X Y),
    0 < W.weight X Y a ∧ W.weight X Y a < W.gap X Y a ∧
      match a with
      | .inl p => MorseSpectralGap D F X p.val (W.gap X Y a)
      | .inr p => CornerSpectralGap D X Y p.val (W.center X Y a) (W.gap X Y a)

/-- Read the output and input weights from the single generatorwise assignment. -/
def endChoice {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    {α : Sort*} (a : ∀ X Y, D.Generators X Y → α) : Fin (n + 1) → α :=
  Fin.cases (a _ _ z) (fun i ↦ a _ _ (x i))

/-- The open strip tail has the same growing weight convention at both ends. -/
def endRegion {n : ℕ} (R : ℝ) (i : Fin (n + 1)) : Set (ℝ × ℝ) :=
  {a | a ∈ endHalfStrip (decide (i = 0)) ∧ a.2 ∈ Ioo 0 1 ∧ R < |a.1|}

/-- The tangent section in the fixed generator chart, using moving domain end coordinates. -/
def sourceEnd {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (b : A.source) (i : Fin (n + 1))
    (a : ℝ × ℝ) : AmbientModel E :=
  V4.endTangentRead (I := sphereProductModel (Dart E)) (endChoice D x z W.center i)
    (rawEnd D φ n X (A.raw 0) i a)
    (mfderiv 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
      (fun c ↦ rawEnd D φ n X (A.raw c) i a) 0 b)

/-- Observed target sections on tree ends, including the disc-to-strip conformal scale. -/
def treeTargetEnd {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X)
    (r : ResidualSample → AmbientModel E) (i : Fin (n + 1)) (a : ℝ × ℝ) : AmbientModel E :=
  let p := externalPort u i
  if V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) then
    r (.flow p.1.val p.2.val a.1)
  else
    let e := ((D.polygon _ (X ∘ u.shape.position p.1) (u.domain p.1)).endChart p.2).toFun
    ‖fderiv ℝ e a (1, 0)‖ • r (.disc p.1.val (e a))

/-- The actual end reading of the residual, before applying the fixed generator chart. -/
def rawTargetEnd : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    (ResidualSample → AmbientModel E) → Fin (n + 1) → ℝ × ℝ → AmbientModel E
  | 0, _, u, r => treeTargetEnd D u r
  | 1, _, .inl u, r => treeTargetEnd D u r
  | 1, _, .inr _, r => fun _ a ↦ r (.flow 0 0 a.1)
  | _ + 2, _, u, r => treeTargetEnd D u r

/-- Target sections are read in the same fixed generator chart as the source sections. -/
def targetEnd {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (y : A.target) (i : Fin (n + 1))
    (a : ℝ × ℝ) : AmbientModel E :=
  V4.endTangentRead (I := sphereProductModel (Dart E)) (endChoice D x z W.center i)
    (rawEnd D φ n X (A.raw 0) i a)
    (rawTargetEnd D n X (A.raw 0) (fun p ↦ (A.frame 0 p).symm (A.observe y p)) i a)

/-- Physical tree samples in the external tails; all internal intervals remain in the bulk. -/
def treePhysicalTails {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ) : PhysicalSample → Prop
  | .disc v w => ∃ i : Fin (n + 1),
      let p := externalPort u i
      V2.decoration (u.shape.left X p) ≠ V2.decoration (u.shape.right X p) ∧
        p.1.val = v ∧ ∃ a ∈ endRegion R i,
          ((D.polygon _ (X ∘ u.shape.position p.1) (u.domain p.1)).endChart p.2).toFun a = w
  | .path v j t => ∃ i : Fin (n + 1),
      let p := externalPort u i
      V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) ∧
        p.1.val = v ∧ p.2.val = j ∧
        if i = 0 then (t : ℝ) ≠ 0 ∧ 1 - (t : ℝ)⁻¹ < -R
        else (t : ℝ) ≠ 1 ∧ R < (1 - (t : ℝ))⁻¹ - 1

/-- External tails in the pure compactification use its actual logistic flow parameter. -/
def rawPhysicalTails : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℝ → Set PhysicalSample
  | 0, _, u, R => {p | treePhysicalTails D u R p}
  | 1, _, .inl u, R => {p | treePhysicalTails D u R p}
  | 1, _, .inr _, R => {p | match p with
    | .disc _ _ => False
    | .path _ _ t => (t : ℝ) ∈ Ioo 0 1 ∧ R < |Real.log ((t : ℝ) / (1 - (t : ℝ)))|}
  | _ + 2, _, u, R => {p | treePhysicalTails D u R p}

/-- The corresponding CR/ODE target samples in the same tails. -/
def treeResidualTails {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) (R : ℝ) : ResidualSample → Prop
  | .disc v w => ∃ i : Fin (n + 1),
      let p := externalPort u i
      V2.decoration (u.shape.left X p) ≠ V2.decoration (u.shape.right X p) ∧
        p.1.val = v ∧ ∃ a ∈ endRegion R i,
          ((D.polygon _ (X ∘ u.shape.position p.1) (u.domain p.1)).endChart p.2).toFun a = w
  | .flow v j s => ∃ i : Fin (n + 1),
      let p := externalPort u i
      V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) ∧
        p.1.val = v ∧ p.2.val = j ∧ R < |s| ∧ if i = 0 then s ≤ 0 else 0 ≤ s

/-- The target support condition used to pin the norm topology on both ends. -/
def rawResidualTails : ∀ n X, RawConfiguration (V := V) (E := E) n X →
    ℝ → Set ResidualSample
  | 0, _, u, R => {p | treeResidualTails D u R p}
  | 1, _, .inl u, R => {p | treeResidualTails D u R p}
  | 1, _, .inr _, R => {p | match p with
    | .disc _ _ => False
    | .flow v i s => v = 0 ∧ i = 0 ∧ R < |s|}
  | _ + 2, _, u, R => {p | treeResidualTails D u R p}

/-- A tangent direction supported in the actual end tails, with fixed domain parameters. -/
def TailSupportedSource {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (A : NativeOperatorChart (V := V) (E := E) n X) (b : A.source) : Prop :=
  (∀ p, fderiv ℝ (fun c ↦ physicalParameters n X (A.raw c) p) 0 b = 0) ∧
    ∀ p, p ∉ rawPhysicalTails D n X (A.raw 0) A.cutoff →
      mfderiv 𝓘(ℝ, A.source) (sphereProductModel (Dart E))
        (fun c ↦ physicalValue n X (A.raw c) p) 0 b = 0

/-- The source tail seminorm is the actual weighted W1,4 seminorm. -/
def sourceTailNorm {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (b : A.source) : ℝ :=
  ∑ i, (V4.pinnedWeightedNorm (endChoice D x z W.weight i)
    (sourceEnd D φ W A x z b i) (endRegion A.cutoff i) +
    V4.pinnedWeightedNorm (endChoice D x z W.weight i)
      (fderiv ℝ (sourceEnd D φ W A x z b i)) (endRegion A.cutoff i))

/-- The target tail seminorm is the actual weighted L4 seminorm. -/
def targetTailNorm {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (y : A.target) : ℝ :=
  ∑ i, V4.pinnedWeightedNorm (endChoice D x z W.weight i)
    (targetEnd D φ W A x z y i) (endRegion A.cutoff i)

/-- Native end topology: actual W1,4 and L4 growing exponential tails use the fixed weights.
The compact-core Banach realization is separately required by `Realizes`; these clauses
pin the end topology by continuity and by the topology induced on tail-supported vectors. -/
def PinnedEnds {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (W : EndWeightData D) (A : NativeOperatorChart (V := V) (E := E) n X)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Prop :=
  0 < A.cutoff ∧
  (∀ i a, a ∈ endRegion A.cutoff i →
    rawEnd D φ n X (A.raw 0) i a ∈
      (trivializationAt (AmbientModel E) (TangentSpace (sphereProductModel (Dart E)))
        (endChoice D x z W.center i)).baseSet) ∧
  (∀ b ∈ A.core, ∀ i,
    MemLp (fun a ↦ V4.sobolevEndMultiplier (endChoice D x z W.weight i) a •
      sourceEnd D φ W A x z b i a) 4 (volume.restrict (endRegion A.cutoff i)) ∧
    MemLp (fun a ↦ V4.sobolevEndMultiplier (endChoice D x z W.weight i) a •
      fderiv ℝ (sourceEnd D φ W A x z b i) a) 4
        (volume.restrict (endRegion A.cutoff i))) ∧
  (∀ y i, MemLp (fun a ↦ V4.sobolevEndMultiplier (endChoice D x z W.weight i) a •
    targetEnd D φ W A x z y i a) 4 (volume.restrict (endRegion A.cutoff i))) ∧
  ∃ C > (0 : ℝ),
    (∀ b ∈ A.core, sourceTailNorm D φ W A x z b ≤ C * ‖b‖) ∧
    (∀ y, targetTailNorm D φ W A x z y ≤ C * ‖y‖) ∧
    (∀ b ∈ A.core, TailSupportedSource D A b →
      ‖b‖ ≤ C * sourceTailNorm D φ W A x z b) ∧
    ∀ y, (∀ p, p ∉ rawResidualTails D n X (A.raw 0) A.cutoff → A.observe y p = 0) →
      ‖y‖ ≤ C * targetTailNorm D φ W A x z y

/-- Gauge dimension before passing to the native orbit: three per disc, one for pure flow. -/
def gaugeDimension : ∀ n X, RawConfiguration (V := V) (E := E) n X → ℤ
  | 0, _, u => 3 * (u.shape.extraVertices + 1 : ℕ)
  | 1, _, .inl u => 3 * (u.shape.extraVertices + 1 : ℕ)
  | 1, _, .inr _ => 1
  | _ + 2, _, u => 3 * (u.shape.extraVertices + 1 : ℕ)

/-- A single native analytic family, before any theorem about its operators is assumed. -/
abbrev NativeAnalyticData :=
  ∀ n X x z, NativeConfiguration D K φ F n X x z →
    NativeOperatorChart (V := V) (E := E) n X

/-- Interior marked-coordinate representatives avoid the cut at output angle zero. -/
def InteriorMarkedRepresentative : ∀ n X,
    RawConfiguration (V := V) (E := E) n X → Prop
  | 0, _, u => ∀ v, 0 < (u.domain v).angle 0
  | 1, _, .inl u => ∀ v, 0 < (u.domain v).angle 0
  | 1, _, .inr _ => True
  | _ + 2, _, u => ∀ v, 0 < (u.domain v).angle 0

/-- A native representative in the interior of the marked-domain coordinate sector. -/
def GoodRepresentative {n : ℕ} {X} {x z}
    (u : NativeConfiguration D K φ F n X x z) : Prop :=
  InteriorMarkedRepresentative n X (rawConfiguration D K φ F n X x z u)

/-- Every actual orbit is covered, including those initially represented on an angle cut.
This is a coordinate/gauge obligation, not permission to discard a geometric orbit. -/
def HasInteriorRepresentatives : Prop :=
  ∀ n X x z (q : NativeModuli D K φ F (n + 1) X x z),
    ∃ u : NativeConfiguration D K φ F (n + 1) X x z,
      GoodRepresentative D K φ F u ∧ Quotient.mk _ u = q

/-- Actual realized Fredholm charts and fixed weighted end topology on all positive strata. -/
def AnalyticRealization (W : EndWeightData D) (A : NativeAnalyticData D K φ F) : Prop :=
  AdmissibleEndWeights D F W ∧ HasInteriorRepresentatives D K φ F ∧
    ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u →
      NativeOperatorChart.Realizes D K φ F (A (n + 1) X x z u) x z u ∧
      PinnedEnds D φ W (A (n + 1) X x z u) x z ∧
      (A (n + 1) X x z u).linearization.IsFredholm

/-- The native quotient index uses that very same operator, including its fixed end weights. -/
def quotientIndex (A : NativeAnalyticData D K φ F) {n : ℕ} {X} {x z}
    (u : NativeConfiguration D K φ F n X x z) : ℤ :=
  (A n X x z u).linearization.index -
    gaugeDimension n X (rawConfiguration D K φ F n X x z u)

/-- Every isolated orbit has a regular interior representative of quotient index zero;
every interior index-zero or index-one problem is regular. No boundary chart at the
artificial output-angle cut is asserted. -/
def Regularity (A : NativeAnalyticData D K φ F) : Prop :=
  (∀ n X x z (q : NativeModuli D K φ F (n + 1) X x z),
    IsOpen ({q} : Set (NativeModuli D K φ F (n + 1) X x z)) →
      ∃ u : NativeConfiguration D K φ F (n + 1) X x z,
        Quotient.mk _ u = q ∧ GoodRepresentative D K φ F u ∧
        Surjective (A (n + 1) X x z u).linearization ∧ quotientIndex D K φ F A u = 0) ∧
    ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u →
        (quotientIndex D K φ F A u = 0 ∨ quotientIndex D K φ F A u = 1) →
          Surjective (A (n + 1) X x z u).linearization

/-- The actual native Fredholm index fixes ALL corner and Morse parities, in every arity. -/
def IndexGrading (A : NativeAnalyticData D K φ F) : Prop :=
  MorseGrading D ∧
    ∀ n X x z (u : NativeConfiguration D K φ F (n + 1) X x z),
      GoodRepresentative D K φ F u → (quotientIndex D K φ F A u : ZMod 2) =
        (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
          D.degree (X 0) (X (Fin.last (n + 1))) z + 2 - (n + 1 : ℕ)

end JainFirst.Floer.V5_1
