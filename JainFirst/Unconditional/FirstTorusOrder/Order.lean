module

public import JainFirst.Unconditional.SelectedTorusError.Crossing
public import JainFirst.Pairwise.OrdinarySplitSquare
public import JainFirst.Pairwise.TorusChordBound
public import JainFirst.Unconditional.FirstTorusOrder.Receiver
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeGraphStrips

/-! The same received square cancels all unaffected vertex contributions. -/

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

open JainFirst.Unconditional.CompactChainMaps
  JainFirst.Unconditional.AutonomousContinuationWeights.Compact
  JainFirst.Unconditional.ContinuationBoundaryWeights
  JainFirst.Pairwise.GraphTrace

variable {r : ℝ} (hR : 0 < r) (small : r < 1 / 8) (edge : E) (f : E → kˣ)
local notation "Data" => StripData (sphereProductForm (Dart E))

def transposition : Bool → Equiv.Perm (Fin 3)
  | false => Equiv.swap 0 1
  | true => Equiv.swap 1 2

def orders (j : Option (V × Bool)) : ∀ v, Fin 3 ≃ G.Incident v := by
  classical
  exact match j with
  | none => φ
  | some (v,t) => Function.update φ v ((transposition t).trans (φ v))

variable [rigid : ∀ i o : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true),
    Fintype (IsolatedStrip i o)] [CharP k 2]

variable (F a) in
def Invariant : Prop :=
  ∀ v : V, ∀ t : Bool,
    diagonal F a (valAt f v) = diagonal F a ((valAt f v) ∘ transposition t)

theorem change_one (B : Data) (ψ : ∀ v, Fin 3 ≃ G.Incident v)
    (v : V) (fixed : ∀ w, w ≠ v → φ w = ψ w)
    (h : Received G φ hR small edge f B (vertexSum G φ F a f))
    (h' : Received G ψ hR small edge f B (vertexSum G ψ F a f)) :
    diagonal F a (valAt f v) = diagonal F a (fun i ↦ f (ψ v i).val.1) := by
  classical
  have he := same_scalar G φ hR small edge f ψ B h h'
  let q (κ : ∀ u, Fin 3 ≃ G.Incident u) (w : V) :=
    diagonal F a (fun i ↦ f (κ w i).val.1)
  have rest : (∑ w ∈ Finset.univ.erase v, q φ w) =
      ∑ w ∈ Finset.univ.erase v, q ψ w := by
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    dsimp only [q]
    rw [fixed w (Finset.mem_erase.mp hw).1]
  change (∑ w, q φ w) = ∑ w, q ψ w at he
  rw [← Finset.add_sum_erase _ (q φ) (Finset.mem_univ v),
    ← Finset.add_sum_erase _ (q ψ) (Finset.mem_univ v), rest] at he
  exact add_right_cancel he

theorem incidence_order (B : Data)
    (h : ∀ j, Received G (orders G φ j) hR small edge f B
      (vertexSum G (orders G φ j) F a f)) :
    Invariant G φ F a f := by
  classical
  intro v t
  have hf (w : V) (hw : w ≠ v) : φ w = orders G φ (some (v,t)) w := by
    simp [orders,hw]
  have hv : orders G φ (some (v,t)) v = (transposition t).trans (φ v) := by
    simp [orders]
  have hh := change_one G φ hR small edge f B (orders G φ (some (v,t))) v hf
    (h none) (h (some (v,t)))
  rw [hv] at hh
  exact hh

end JainFirst.Unconditional.FirstTorusOrder
