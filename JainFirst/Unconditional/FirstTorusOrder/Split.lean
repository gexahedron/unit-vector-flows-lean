module

public import JainFirst.Unconditional.SelectedTorusError.Crossing
public import JainFirst.Pairwise.OrdinarySplitSquare
public import JainFirst.Pairwise.TorusChordBound
public import JainFirst.Unconditional.FirstTorusOrder.Linear
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeGraphStrips

/-! The actual ordinary square has the selected vertex sum in any finite enumeration. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.FirstTorusOrder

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

variable {V E k : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field k]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {a : HilbertParameters} (P : OrdinaryStageFamily G φ axes F a)
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

local notation "Ch" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

open JainFirst.Pairwise.TrineReindex JainFirst.Unconditional.PSS
  JainFirst.Unconditional.MovingTotalHomotopy

local notation "Loc" => HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)
local notation "ord" => (fun x y : Ch ↦ IsolatedStrip x y)
local notation "valAt" f:max v:max => (fun i ↦ f (φ v i).val.1)
local notation "terms" f:max => (fun q ↦ (stageModuliWeight G φ f q.val : k))

theorem full_chords (hpos : 0 < ε) (hlt : ε < Real.pi) :
    Nat.card Ch = 4 ^ Fintype.card V := by
  classical
  let e := (blockChordEquiv (vertexDartEquiv G φ) (fun _ ↦ piData (F.data a)) (P.data ∅)
      (baseHamiltonian G φ axes F a P) (mem_vertexConstraint_iff G φ) (mem_base_torus G φ)).trans
    (Equiv.piCongrRight fun _ ↦ chordEquiv (F.data a))
  let m := nativeHeightFourChordEquiv ε (F.data a) (F.height a) hpos hlt
  let g : Ch ≃ (V → Bool × Bool) := e.trans (Equiv.piCongrRight fun _ ↦ m.symm)
  rw [Nat.card_congr g,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_bool]

variable [rigid : ∀ i o : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true),
    Fintype (IsolatedStrip i o)]

variable (F a) in
def diagonal (x : Fin 3 → kˣ) : k :=
  let M := nativeHeightFiniteMatrix ε (F.data a) (F.height a) (fun i ↦ (x i)⁻¹)
  (M * M) (false,false) (false,false)

variable (F a) in
def vertexSum (f : E → kˣ) : k :=
  ∑ v, diagonal F a (valAt f v)

theorem split_square [CharP k 2] (hp : OriginalLocalPacket ε hε hπ rate δ F a)
    (f : E → kˣ) [fx : Fintype Ch] [fo : ∀ x y, Fintype (ord x y)] :
    Scalar (count ord (terms f)) (vertexSum G φ F a f) := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hPar,_⟩ := hp
  let chords := Fintype.ofEquiv _ (nativeHeightFourChordEquiv ε (F.data a) (F.height a) hε hπ)
  let C := nativeBaseCounts G φ (fun _ ↦ F.data a) (P.data ∅)
    (baseHamiltonian G φ axes F a P) (baseComplexStructure G φ axes F a P)
    (fun _ ↦ chords) (fun _ ↦ rigid)
  have hc : C.matrixOver f * C.matrixOver f =
      (vertexSum G φ F a f) • (1 : Matrix C.Gen C.Gen k) :=
    nativeBaseCounts_split_square G φ F a (P.data ∅)
      (baseHamiltonian G φ axes F a P) (baseComplexStructure G φ axes F a P)
      hε hπ chords hPar f
  have he : Scalar (C.matrixOver f) (vertexSum G φ F a f) := by
    intro x
    rw [Matrix.mulVec_mulVec,hc,Matrix.smul_mulVec,Matrix.one_mulVec]
  have hi : fx = C.chords := Subsingleton.elim _ _
  have hj : fo = C.rigid := Subsingleton.elim _ _
  subst fx fo
  exact he

end JainFirst.Unconditional.FirstTorusOrder
