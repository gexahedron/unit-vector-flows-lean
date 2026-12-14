module

public import JainFirst.Unconditional.SelectedVertexZero.Matrix
public import JainFirst.Pairwise.GraphNativeFiniteCount
public import JainFirst.Pairwise.OrdinarySplitSquare
public import JainFirst.Pairwise.TorusChordBound
public import JainFirst.Unconditional.FirstTorusOrder.Linear
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeGraphStrips

/-! Apply the zero local matrices to the original split count. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedBaseZero

open SelectedVertexQuadratic SelectedVertexDiagonal SelectedVertexZero
open JainFirst.Pairwise.GenericCirculation

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option quotPrecheck false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (hb : G.Bridgeless) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {a : HilbertParameters} (P : OrdinaryStageFamily G φ axes F a)
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

local notation "Ch" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

open JainFirst.Pairwise.TrineReindex JainFirst.Unconditional.PSS
  JainFirst.Unconditional.MovingTotalHomotopy

local notation "Loc" => HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)
local notation "ord" => (fun x y : Ch ↦ IsolatedStrip x y)
local notation "terms" f:max => (fun q ↦ (stageModuliWeight G φ f q.val : Coeff E))

variable [rigid : ∀ i o : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true),
    Fintype (IsolatedStrip i o)]

local notation "generic" => circulation G hb

theorem base_zero (hp : OriginalLocalPacket ε hε hπ rate δ F a)
    (h : Vanishes G hb φ F a) [fo : ∀ x y, Fintype (ord x y)] :
    count ord (terms generic) = 0 := by
  let e := nativeHeightFourChordEquiv ε (F.data a) (F.height a) hε hπ
  let chords := Fintype.ofEquiv _ e
  let C := nativeBaseCounts G φ (fun _ ↦ F.data a) (P.data ∅)
    (baseHamiltonian G φ axes F a P) (baseComplexStructure G φ axes F a P)
    (fun _ ↦ chords) (fun _ ↦ rigid)
  have hc : C.matrixOver generic = 0 := by
    refine nativeBaseCounts_matrixOver_zero G φ (fun _ ↦ F.data a) (P.data ∅)
      (baseHamiltonian G φ axes F a P) (baseComplexStructure G φ axes F a P)
      (chords := fun _ ↦ chords) (rigid := fun _ ↦ rigid) generic ?_
    intro v i o
    obtain ⟨x,rfl⟩ := e.surjective i
    obtain ⟨y,rfl⟩ := e.surjective o
    exact congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) (Coeff E) ↦ M y x)
      (matrix_zero G hb φ F a hp h v)
  have hj : fo = C.rigid := Subsingleton.elim _ _
  subst fo
  exact hc

end JainFirst.Unconditional.SelectedBaseZero
