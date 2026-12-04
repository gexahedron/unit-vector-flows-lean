module

public import JainFirst.Pairwise.NativeCylindricalGraphMaps
public import JainFirst.Native.GluingConstantStrip
import all JainFirst.Floer.StripCore

/-! The complete native chord carriers under the constructed full-dart
coordinate map.  The zero Hamiltonian is that of the original final frame. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer NativeCylindricalReindex NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  (hP : ∀ t x, P.hamiltonian (t, x) = 0)
  (L₀ L₁ : Set (Dart E → UnitSphere))

/-- Assemble every original compact end chord, retaining its full constant path. -/
def fullChord (c : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)) : HamiltonianChord P L₀ L₁ :=
  Native.Gluing.constantChord P hP ⟨assemble edge (c.val chordStart), c.property.1, by
    have h := c.property.2.1
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian (compactData edge P)
      (compactData_hamiltonian edge P) c chordFinish] at h
    exact h⟩

@[simp] theorem fullChord_val (c : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)) (t : ChordInterval) :
    (fullChord edge P hP L₀ L₁ c).val t = assemble edge (c.val t) := by
  change assemble edge (c.val chordStart) = assemble edge (c.val t)
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian (compactData edge P)
    (compactData_hamiltonian edge P) c t]

/-- Read every original full-dart chord in the same compact coordinates. -/
def compactChord (c : HamiltonianChord P L₀ L₁) : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁) :=
  Native.Gluing.constantChord (compactData edge P) (compactData_hamiltonian edge P)
    ⟨coordinates edge (c.val chordStart),
      (coordinates_mem_compactSupport edge L₀ _).mpr c.property.1, by
        apply (coordinates_mem_compactSupport edge L₁ _).mpr
        have h := c.property.2.1
        rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hP c chordFinish] at h
        exact h⟩

@[simp] theorem compactChord_val (c : HamiltonianChord P L₀ L₁) (t : ChordInterval) :
    (compactChord edge P hP L₀ L₁ c).val t = coordinates edge (c.val t) := by
  change coordinates edge (c.val chordStart) = coordinates edge (c.val t)
  rw [Native.Gluing.chord_constant_of_zeroHamiltonian P hP c t]

@[simp] theorem fullChord_compactChord (c : HamiltonianChord P L₀ L₁) :
    fullChord edge P hP L₀ L₁ (compactChord edge P hP L₀ L₁ c) = c := by
  apply Subtype.ext
  ext t : 1
  rw [fullChord_val, compactChord_val, assemble_coordinates]

@[simp] theorem compactChord_fullChord (c : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)) :
    compactChord edge P hP L₀ L₁ (fullChord edge P hP L₀ L₁ c) = c := by
  apply Subtype.ext
  ext t : 1
  rw [compactChord_val, fullChord_val, coordinates_assemble]

/-- The original Hamiltonian-chord carriers, with no regularity or finiteness input. -/
def chordEquiv : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁) ≃ HamiltonianChord P L₀ L₁ where
  toFun := fullChord edge P hP L₀ L₁
  invFun := compactChord edge P hP L₀ L₁
  left_inv := compactChord_fullChord edge P hP L₀ L₁
  right_inv := fullChord_compactChord edge P hP L₀ L₁

end JainFirst.Pairwise.NativeCylindricalGraph
