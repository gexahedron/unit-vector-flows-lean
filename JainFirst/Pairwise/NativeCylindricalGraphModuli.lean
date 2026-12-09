module

public import JainFirst.Pairwise.NativeCylindricalGraphStrips
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Floer.StripOrbitEnergy
public import Mathlib.Topology.Homeomorph.Quotient
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! The constructed full-dart regrouping on the actual native translation quotients and their isolated points. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalGraph

open Floer Floer.SplitProduct NativeCylindricalOriginalEnds

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  (hP : ∀ t x, P.hamiltonian (t, x) = 0)
  (L₀ L₁ : Set (Dart E → UnitSphere))
  {x y : HamiltonianChord (compactData edge P)
    (compactSupport edge L₀) (compactSupport edge L₁)}

/-- The actual nonstationary strip carriers are homeomorphic. -/
def movingStripHomeomorph : {u : Strip (compactData edge P) x y // u.Nonstationary} ≃ₜ
    {u : Strip P (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y) // u.Nonstationary} :=
  (stripHomeomorph edge P hP L₀ L₁).subtype (fun u ↦ (fullStrip_nonstationary_iff edge P hP L₀ L₁ u).symm)

/-- This homeomorphism identifies the native translation equivalence relations. -/
theorem movingStrip_translation_iff
    (u v : {u : Strip (compactData edge P) x y // u.Nonstationary}) :
    (stripTranslation x y).r u v ↔
      (stripTranslation (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y)).r
        (movingStripHomeomorph edge P hP L₀ L₁ u) (movingStripHomeomorph edge P hP L₀ L₁ v) := by
  change (∃ a : ℝ, ∀ s t, u.val.map (stripParameter s,t)=v.val.map (stripParameter (s+a),t)) ↔
    (∃ a : ℝ, ∀ s t, (fullStrip edge P hP L₀ L₁ u.val).map (stripParameter s,t)=
      (fullStrip edge P hP L₀ L₁ v.val).map (stripParameter (s+a),t))
  exact exists_congr fun a ↦ (fullStrip_translation_iff edge P hP L₀ L₁ u.val v.val a).symm

/-- Reindexing is a homeomorphism of the genuine native moduli spaces. -/
def moduliHomeomorph : StripModuli x y ≃ₜ
    StripModuli (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y) where
  toEquiv := Quotient.congr (movingStripHomeomorph edge P hP L₀ L₁).toEquiv (movingStrip_translation_iff edge P hP L₀ L₁)
  continuous_toFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint (compactData edge P) x y).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint P (fullChord edge P hP L₀ L₁ x)
      (fullChord edge P hP L₀ L₁ y)).continuous.comp (movingStripHomeomorph edge P hP L₀ L₁).continuous
  continuous_invFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint P
      (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y)).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint (compactData edge P) x y).continuous.comp
      (movingStripHomeomorph edge P hP L₀ L₁).symm.continuous

/-- Its value is represented by the literally reindexed compactified map. -/
@[simp] theorem moduliHomeomorph_mk
    (u : {u : Strip (compactData edge P) x y // u.Nonstationary}) :
    moduliHomeomorph edge P hP L₀ L₁ (Quotient.mk _ u) =
      Quotient.mk _ (movingStripHomeomorph edge P hP L₀ L₁ u) := rfl

/-- Isolation is preserved and reflected in the unchanged quotient topology. -/
theorem moduliHomeomorph_isolated_iff (q : StripModuli x y) :
    IsOpen ({moduliHomeomorph edge P hP L₀ L₁ q} : Set (StripModuli (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y))) ↔
      IsOpen ({q} : Set (StripModuli x y)) := by
  simpa only [Set.image_singleton] using
    ((moduliHomeomorph edge P hP L₀ L₁).isOpen_image (s := {q}))

/-- The exact isolated-strip carrier required by the product construction. -/
def isolatedStripHomeomorph : IsolatedStrip x y ≃ₜ
    IsolatedStrip (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y) :=
  (moduliHomeomorph edge P hP L₀ L₁).subtype (fun q ↦ (moduliHomeomorph_isolated_iff edge P hP L₀ L₁ q).symm)

/-- Finiteness of the actual isolated carrier transports without constructing
an auxiliary set of formal strips. -/
theorem finite_isolatedStrip_iff :
    Finite (IsolatedStrip x y) ↔ Finite (IsolatedStrip (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y)) :=
  (isolatedStripHomeomorph edge P hP L₀ L₁).toEquiv.finite_iff

/-- Openness of any individual strip is also unchanged, for use with
stationary strips in the product construction. -/
theorem fullStrip_isOpen_singleton_iff (u : Strip (compactData edge P) x y) :
    IsOpen ({fullStrip edge P hP L₀ L₁ u} : Set (Strip P (fullChord edge P hP L₀ L₁ x) (fullChord edge P hP L₀ L₁ y))) ↔
      IsOpen ({u} : Set (Strip (compactData edge P) x y)) := by
  have h := (stripHomeomorph edge P hP L₀ L₁).isOpen_image (s := {u})
  rw [Set.image_singleton] at h
  exact h

/-- Physical energy descends unchanged to the original translation quotient. -/
theorem moduliHomeomorph_energy (q : StripModuli x y) :
    (moduliHomeomorph edge P hP L₀ L₁ q).energy = q.energy := by
  induction q using Quotient.inductionOn with
  | h u => exact fullStrip_energy edge P hP L₀ L₁ u.val

end JainFirst.Pairwise.NativeCylindricalGraph
