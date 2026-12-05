module

public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Unconditional.OrdinaryStage.BaseStage

/-!
# Whole original base-stage isolated fibres from the same local packet

The original local selector already makes every native trine isolated fibre
finite. The actual protected base member is the vertex product of precisely
that local datum. Its existing one-moving-factor quotient equivalence therefore
gives finiteness of the complete original isolated fibre. The inactive openness
needed by an isolated product point is derived from that point itself; no
stationary-isolation, weighted index or base inverse hypothesis is added.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Manifold

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.SplitProduct GraphCoefficients NativeTorusWeights TrineAmbient NativeBaseStage
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Every complete original base isolated fibre is finite for every member
of the same local packet. All local finite carriers, the literal base datum
and its split Hamiltonian and structure are those already selected. -/
theorem originalPacket_nativeBase_isolated_finite
    {axes : Dart E → Vec3} {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (input output : mixedStageChord G (P.data ∅) ∅) :
    Finite (IsolatedStrip input output) := by
  obtain ⟨_, _, _, _, _, _, _, hFinite, _⟩ := hPacket
  let : ∀ (_v : V) (x y : HamiltonianChord (F.data aL) (nativeLabels false) (nativeLabels true)),
      Finite (IsolatedStrip x y) := fun _ x y ↦ hFinite x y
  exact finite_nativeBase_isolated G φ (fun _ ↦ F.data aL) (P.data ∅)
    (baseHamiltonian G φ axes F aL P) (baseComplexStructure G φ axes F aL P) input output

end JainFirst.Pairwise.NativeBaseStageRetained
