module

public import JainFirst.Pairwise.PairSquareSupport
public import JainFirst.Pairwise.NativeHeightFiniteVertex
public import JainFirst.Pairwise.VertexInvariantQuadratic
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.PairSquareSupport

/-! Evaluate all six degrees on the actual finite matrix at the prescribed height. -/

@[expose] public noncomputable section

open CategoryTheory Function Filter Set TauCeti Topology
open scoped Manifold BigOperators

namespace JainFirst.Unconditional.RetainedPairSquare

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.NativeTorusWeights JainFirst.Pairwise.NativeTorusWeights.PairSquare
  JainFirst.NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1200
set_option linter.unusedSectionVars false

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)

def Six : Prop :=
  ∀ [_rigid : ∀ i o : Chord (F.data a), Fintype (IsolatedStrip i o)],
    ∃ c d : Fin 3 → ZMod 2, ∀ (k : Type) [Field k] [CharP k 2] (x : Fin 3 → kˣ),
      let M := nativeHeightFiniteMatrix ε (F.data a) (F.height a) (fun j ↦ (x j)⁻¹)
      (M * M) (false,false) (false,false) =
        VertexQuadratic.sixTerms c d (x 0 : k) (x 1) (x 2)

theorem six_terms (hε : 0 < ε) (hπ : ε < Real.pi)
    (H : ∀ j : HamiltonianChord (F.data a) globalTrine globalEquators,
      ∃ I : StripModuli (nativeLabelChord j) (nativeLabelChord j) → Prop,
      Nonempty (Ends I (fun q ↦ q.polygonClass) (total (a := nativeLabelChord j)) Minimal)) :
    Six F a := by
  intro rigid
  let ch := nativeHeightFourChordEquiv ε (F.data a) (F.height a) hε hπ
  let y := prescribedHeightChord (F.data a) ε (F.height a) false false
  let z := ch (false,false)
  let : Fintype (Chord (F.data a)) := Fintype.ofEquiv _ ch
  obtain ⟨I,⟨ends⟩⟩ := H y
  obtain ⟨c,d,hc⟩ := pairSquare_six_terms rigid z I ends
  refine ⟨c,d,fun k _ _ x ↦ ?_⟩
  exact (ch.sum_comp (fun j ↦ weighted rigid x z j * weighted rigid x j z)).trans (hc k x)

end JainFirst.Unconditional.RetainedPairSquare
