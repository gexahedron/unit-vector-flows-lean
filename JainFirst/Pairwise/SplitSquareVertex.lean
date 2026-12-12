module

public import JainFirst.Pairwise.NativeHeightReversedProduct
public import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
public import JainFirst.Pairwise.TrineNativeStationaryIsolation
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Floer.V4.PairExistence.StationaryStripIsolation
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineReindexedModuli
import all JainFirst.Floer.Strip

/-!
# The scalar square on a selected height factor

The crossing product is evaluated at the positive maximum. The same
height data also isolate every stationary strip used in an inactive factor.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Classical

namespace JainFirst.Pairwise.NativeTorusWeights

open JainFirst.Analysis Floer Floer.V4 Floer.SplitProduct TrineAmbient
  NativeTrineWeights TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 190000

variable {K : Type} [Field K]

private theorem four_square (M : Matrix (Bool × Bool) (Bool × Bool) K)
    (hs : ∀ y x : Bool × Bool, y ≠ (!x.1,x.2) → M y x = 0)
    (hr : M (true,false) (false,false) * M (false,false) (true,false) =
      M (true,true) (false,true) * M (false,true) (true,true))
    (y x : Bool × Bool) :
    (M * M) y x = if y = x then (M * M) (false,false) (false,false) else 0 := by
  have h (z w : Bool × Bool) : (M * M) z w =
      M z (!w.1,w.2) * M (!w.1,w.2) w := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (!w.1,w.2)]
    · intro a _ ha
      rw [hs a w ha, mul_zero]
    · exact fun hn ↦ (hn (Finset.mem_univ _)).elim
  rw [h, h]
  split
  · subst y
    rcases x with ⟨o,b⟩
    cases o <;> cases b
    · rfl
    · exact (mul_comm _ _).trans (hr.symm.trans (mul_comm _ _))
    · exact mul_comm _ _
    · exact hr.symm.trans (mul_comm _ _)
  · rename_i hne
    rw [hs y (!x.1,x.2) (by simpa using hne),zero_mul]

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
  (hε : 0 < ε) (hπ : ε < Real.pi)

local notation "D" => F.data a
local notation "Chord" => HamiltonianChord D (nativeLabels false) (nativeLabels true)
local notation "B" => trineArcBrane

section Isolation

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

include hε hπ in
/-- Transfer the open singleton from the original transverse pair to the
indexed three-sphere datum without changing the height or the member. -/
theorem selectedHeight_stationary_open
    (x : HamiltonianChord (piData D) (piLabels false) (piLabels true)) :
    IsOpen ({chordStationaryStrip (piData D) x} : Set (Strip (piData D) x x)) := by
  have ho : ∀ y : HamiltonianChord D globalTrine globalEquators,
      IsOpen ({chordStationaryStrip D y} : Set (Strip D y y)) := by
    have h₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
    have h₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
    rw [← h₀, ← h₁]
    intro y
    exact isOpen_singleton_chordStationaryStrip D isSymplectic_trineProductForm
      (prescribedHeight_nativeNondegenerate D ε (F.height a) hε hπ) y
  have hn : ∀ y : Chord, IsOpen ({chordStationaryStrip D y} : Set (Strip D y y)) := by
    intro y
    obtain ⟨z,rfl⟩ := nativeLabelChordEquiv.surjective y
    have hm := nativeLabelStripHomeomorph.isOpenMap _ (ho z)
    rw [Set.image_singleton] at hm
    change IsOpen ({nativeLabelStrip (chordStationaryStrip D z)} :
      Set (Strip D (nativeLabelChord z) (nativeLabelChord z))) at hm
    rw [nativeLabelStrip_stationary] at hm
    exact hm
  apply (tupleStrip_isOpen_singleton_iff D _).1
  rw [tupleStrip_stationary]
  exact hn _

end Isolation

/-- All four diagonal entries coincide for the same finite vertex datum.
Only the prescribed parity of isolated strips is supplied. -/
theorem selectedHeight_scalar_square [CharP K 2]
    [rigid : ∀ input output : Chord, Fintype (IsolatedStrip input output)]
    (hParity : ∀ input output : Chord, IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1)
    (f : Fin 3 → Kˣ) (y x : Bool × Bool) :
    let M := nativeHeightFiniteMatrix ε D (F.height a) f
    (M * M) y x = if y = x then (M * M) (false,false) (false,false) else 0 :=
  four_square _
    (nativeHeightFiniteMatrix_support ε D (F.height a) (F.antipode a) hε hπ hParity f)
    (nativeHeightFiniteMatrix_reversed_product ε D (F.height a) (F.antipode a) f false) y x

end JainFirst.Pairwise.NativeTorusWeights
