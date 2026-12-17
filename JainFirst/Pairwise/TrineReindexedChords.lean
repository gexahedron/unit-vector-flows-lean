module

public import JainFirst.Pairwise.TrineReindexedData
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Floer.StripCore

/-! The concrete three-sphere regrouping identifies the actual Hamiltonian
chords, with their boundary values, smoothness and Hamiltonian equations. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineReindex

open Floer NativeTorusWeights

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)

set_option backward.isDefEq.respectTransparency false

/-- The continuous native coordinate map. -/
def toTupleC : C(Fin 3 → UnitSphere,TrineProduct) :=
  ⟨toTuple,contMDiff_toTuple.continuous⟩

/-- The continuous inverse coordinate map. -/
def toPiC : C(TrineProduct,Fin 3 → UnitSphere) :=
  ⟨toPi,contMDiff_toPi.continuous⟩

variable (D : StripData trineProductForm)

/-- A chord in indexed coordinates is the same actual native chord. -/
def tupleChord (c : HamiltonianChord (piData D) (piLabels false) (piLabels true)) :
    HamiltonianChord D (nativeLabels false) (nativeLabels true) :=
  ⟨toTupleC.comp c.val,
    (toTuple_mem_nativeLabels false _).mpr c.property.1,
    (toTuple_mem_nativeLabels true _).mpr c.property.2.1,
    contMDiff_toTuple.comp_contMDiffOn c.property.2.2.1,fun t ht ↦ by
      have hc := (c.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt
        (Icc_mem_nhds ht.1 ht.2)
      change mfderiv 𝓘(ℝ) I₃ (toTuple ∘ (c.val ∘ chordParameter)) t (1 : ℝ) = _
      rw [mfderiv_comp_apply t (contMDiff_toTuple.mdifferentiable (by simp) _) hc,
        c.property.2.2.2 t ht]
      exact piData_hamiltonianVectorField D t (c.val (chordParameter t))⟩

@[simp] theorem tupleChord_val
    (c : HamiltonianChord (piData D) (piLabels false) (piLabels true)) (t : ChordInterval) :
    (tupleChord D c).val t = toTuple (c.val t) := rfl

/-- A native chord gives an indexed chord for the constructed transported datum. -/
def piChord (c : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    HamiltonianChord (piData D) (piLabels false) (piLabels true) := by
  have hs : ContMDiffOn 𝓘(ℝ) Iπ ∞ ((toPiC.comp c.val) ∘ chordParameter) (Icc 0 1) :=
    contMDiff_toPi.comp_contMDiffOn c.property.2.2.1
  refine ⟨toPiC.comp c.val,
    (toPi_mem_piLabels false _).mpr c.property.1,
    (toPi_mem_piLabels true _).mpr c.property.2.1,hs,?_⟩
  intro t ht
  have hc := (hs.mdifferentiableOn (by simp)).mdifferentiableAt (Icc_mem_nhds ht.1 ht.2)
  have hinj := (coordinateDiffeomorph.isInvertible_mfderiv (by simp)
    (x := toPi (c.val (chordParameter t)))).injective
  change Function.Injective (mfderiv Iπ I₃ toTuple (toPi (c.val (chordParameter t)))) at hinj
  apply hinj
  change mfderiv Iπ I₃ toTuple (toPi (c.val (chordParameter t)))
    (mfderiv 𝓘(ℝ) Iπ ((toPiC.comp c.val) ∘ chordParameter) t (1 : ℝ)) =
      mfderiv Iπ I₃ toTuple (toPi (c.val (chordParameter t)))
        ((sphereProductForm (Fin 3)).hamiltonianVectorField
          (fun y ↦ (piData D).hamiltonian (t,y)) (toPi (c.val (chordParameter t))))
  rw [piData_hamiltonianVectorField,toTuple_toPi]
  have hcomp : toTuple ∘ ((toPiC.comp c.val) ∘ chordParameter) = c.val ∘ chordParameter := by
    funext r
    exact toTuple_toPi _
  have hd := mfderiv_comp_apply t (contMDiff_toTuple.mdifferentiable (by simp) _) hc (1 : ℝ)
  rw [hcomp] at hd
  exact hd.symm.trans (c.property.2.2.2 t ht)

@[simp] theorem piChord_val
    (c : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (t : ChordInterval) :
    (piChord D c).val t = toPi (c.val t) := rfl

@[simp] theorem tupleChord_piChord
    (c : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    tupleChord D (piChord D c) = c := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact toTuple_toPi _

@[simp] theorem piChord_tupleChord
    (c : HamiltonianChord (piData D) (piLabels false) (piLabels true)) :
    piChord D (tupleChord D c) = c := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact toPi_toTuple _

/-- The exact native Hamiltonian-chord equivalence used by the product endpoint. -/
def chordEquiv : HamiltonianChord (piData D) (piLabels false) (piLabels true) ≃
    HamiltonianChord D (nativeLabels false) (nativeLabels true) where
  toFun := tupleChord D
  invFun := piChord D
  left_inv := piChord_tupleChord D
  right_inv := tupleChord_piChord D

end JainFirst.Pairwise.TrineReindex
