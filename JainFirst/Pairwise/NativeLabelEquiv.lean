module

public import JainFirst.Pairwise.TrineLowEnergyWeights
public import JainFirst.Unconditional.PSS.NaryFilteredCounts
import all JainFirst.Floer.StripTopologyCore
import Mathlib.Topology.Homeomorph.Quotient

/-! The two descriptions of the trine boundary labels determine the same
native chord and strip spaces. The comparison keeps the literal strip map,
the quotient topology, the geometric energy, and the native coefficient. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.SplitProduct NativeTorusWeights
set_option backward.isDefEq.respectTransparency false

variable {D : StripData trineProductForm}

/-- Restoring either notation for the boundary subsets gives inverse maps
on the actual Hamiltonian chords. -/
def nativeLabelChordEquiv : HamiltonianChord D globalTrine globalEquators ≃
    HamiltonianChord D (nativeLabels false) (nativeLabels true) where
  toFun := nativeLabelChord
  invFun x := ⟨x.val,by rw [globalTrine_eq_nativeLabels]; exact x.property.1,
    by rw [globalEquators_eq_nativeLabels]; exact x.property.2.1,
    x.property.2.2.1,x.property.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {x y : HamiltonianChord D globalTrine globalEquators}

/-- The parametrized strip spaces are homeomorphic by the identity on maps. -/
def nativeLabelStripHomeomorph : Strip D x y ≃ₜ
    Strip D (nativeLabelChord x) (nativeLabelChord y) where
  toFun := nativeLabelStrip
  invFun u := {
    map := u.map
    atOutput := u.atOutput
    atInput := u.atInput
    atLower := fun s ↦ by rw [globalTrine_eq_nativeLabels]; exact u.atLower s
    atUpper := fun s ↦ by rw [globalEquators_eq_nativeLabels]; exact u.atUpper s
    smooth := u.smooth
    equation := u.equation
    finiteEnergy := u.finiteEnergy }
  left_inv u := by cases u; rfl
  right_inv u := by cases u; rfl
  continuous_toFun := continuous_induced_rng.2 continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_induced_dom

/-- Nonstationarity depends only on the underlying map. -/
def nativeLabelNonstationaryHomeomorph : {u : Strip D x y // u.Nonstationary} ≃ₜ
    {u : Strip D (nativeLabelChord x) (nativeLabelChord y) // u.Nonstationary} :=
  nativeLabelStripHomeomorph.subtype fun _ ↦ Iff.rfl

/-- Equality up to translation is unchanged by the boundary notation. -/
theorem nativeLabel_translation_iff (u v : {u : Strip D x y // u.Nonstationary}) :
    (stripTranslation x y).r u v ↔
      (stripTranslation (nativeLabelChord x) (nativeLabelChord y)).r
        (nativeLabelNonstationaryHomeomorph u) (nativeLabelNonstationaryHomeomorph v) :=
  Iff.rfl

/-- The actual translation quotients have the same topology after relabelling. -/
def nativeLabelModuliHomeomorph : StripModuli x y ≃ₜ
    StripModuli (nativeLabelChord x) (nativeLabelChord y) where
  toEquiv := Quotient.congr nativeLabelNonstationaryHomeomorph.toEquiv nativeLabel_translation_iff
  continuous_toFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint D x y).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint D (nativeLabelChord x)
      (nativeLabelChord y)).continuous.comp nativeLabelNonstationaryHomeomorph.continuous
  continuous_invFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint D
      (nativeLabelChord x) (nativeLabelChord y)).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint D x y).continuous.comp
      nativeLabelNonstationaryHomeomorph.symm.continuous

@[simp] theorem nativeLabelModuliHomeomorph_apply (q : StripModuli x y) :
    nativeLabelModuliHomeomorph q=nativeLabelModuli q := rfl

/-- Relabelling preserves geometric energy on the actual quotient. -/
@[simp] theorem nativeLabelModuli_energy (q : StripModuli x y) :
    (nativeLabelModuli q).energy=q.energy := by
  induction q using Quotient.inductionOn with
  | h u => rfl

/-- The same identity preserves isolation in the full quotient. -/
def nativeLabelIsolatedHomeomorph : IsolatedStrip x y ≃ₜ
    IsolatedStrip (nativeLabelChord x) (nativeLabelChord y) :=
  nativeLabelModuliHomeomorph.subtype fun q ↦ by
    change IsOpen ({q} : Set _) ↔ IsOpen ({nativeLabelModuliHomeomorph q} : Set _)
    rw [← nativeLabelModuliHomeomorph.isOpen_image, image_singleton]

/-- Relabelling restricts to any geometric energy window. -/
def nativeLabelFilteredHomeomorph (B : ℝ) : FilteredIsolatedStrip B x y ≃ₜ
    FilteredIsolatedStrip B (nativeLabelChord x) (nativeLabelChord y) :=
  nativeLabelIsolatedHomeomorph.subtype fun q ↦ by
    change q.val.energy ≤ B ↔ (nativeLabelModuli q.val).energy ≤ B
    rw [nativeLabelModuli_energy]

/-- The coefficient comparison is literal on the underlying polygon class. -/
@[simp] theorem nativeLabelFilteredHomeomorph_weight {F : Type} [Field F]
    (lambda : Fin 3 → Fˣ) (B : ℝ) (q : FilteredIsolatedStrip B x y) :
    NativeTorusWeights.nativeModuliWeight lambda
        (nativeLabelFilteredHomeomorph B q).val.val=
      trineModuliWeight lambda q.val.val := rfl

end JainFirst.Pairwise.TrineAmbient
