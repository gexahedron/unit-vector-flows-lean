module

public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Floer.IsolatedStripCore
public import Mathlib.Topology.Homeomorph.Quotient
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! Reindexing on native translation quotients and their isolated points. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineReindex

open Floer Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false

variable (D : StripData trineProductForm)
  {x y : HamiltonianChord (piData D) (piLabels false) (piLabels true)}

/-- The actual nonstationary strip carriers are homeomorphic. -/
def movingStripHomeomorph : {u : Strip (piData D) x y // u.Nonstationary} ≃ₜ
    {u : Strip D (tupleChord D x) (tupleChord D y) // u.Nonstationary} :=
  (stripHomeomorph D).subtype (fun u ↦ (tupleStrip_nonstationary_iff D u).symm)

/-- This homeomorphism identifies the native translation equivalence relations. -/
theorem movingStrip_translation_iff
    (u v : {u : Strip (piData D) x y // u.Nonstationary}) :
    (stripTranslation x y).r u v ↔
      (stripTranslation (tupleChord D x) (tupleChord D y)).r
        (movingStripHomeomorph D u) (movingStripHomeomorph D v) := by
  change (∃ a : ℝ, ∀ s t, u.val.map (stripParameter s,t)=v.val.map (stripParameter (s+a),t)) ↔
    (∃ a : ℝ, ∀ s t, (tupleStrip D u.val).map (stripParameter s,t)=
      (tupleStrip D v.val).map (stripParameter (s+a),t))
  exact exists_congr fun a ↦ (tupleStrip_translation_iff D u.val v.val a).symm

/-- Reindexing is a homeomorphism of the genuine native moduli spaces. -/
def moduliHomeomorph : StripModuli x y ≃ₜ
    StripModuli (tupleChord D x) (tupleChord D y) where
  toEquiv := Quotient.congr (movingStripHomeomorph D).toEquiv (movingStrip_translation_iff D)
  continuous_toFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint (piData D) x y).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint D (tupleChord D x)
      (tupleChord D y)).continuous.comp (movingStripHomeomorph D).continuous
  continuous_invFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint D
      (tupleChord D x) (tupleChord D y)).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint (piData D) x y).continuous.comp
      (movingStripHomeomorph D).symm.continuous

/-- Its value is represented by the literally reindexed compactified map. -/
@[simp] theorem moduliHomeomorph_mk
    (u : {u : Strip (piData D) x y // u.Nonstationary}) :
    moduliHomeomorph D (Quotient.mk _ u) =
      Quotient.mk _ (movingStripHomeomorph D u) := rfl

/-- Isolation is preserved and reflected in the unchanged quotient topology. -/
theorem moduliHomeomorph_isolated_iff (q : StripModuli x y) :
    IsOpen ({moduliHomeomorph D q} : Set (StripModuli (tupleChord D x) (tupleChord D y))) ↔
      IsOpen ({q} : Set (StripModuli x y)) := by
  simpa only [Set.image_singleton] using
    ((moduliHomeomorph D).isOpen_image (s := {q}))

/-- The exact isolated-strip carrier required by the product construction. -/
def isolatedStripHomeomorph : IsolatedStrip x y ≃ₜ
    IsolatedStrip (tupleChord D x) (tupleChord D y) :=
  (moduliHomeomorph D).subtype (fun q ↦ (moduliHomeomorph_isolated_iff D q).symm)

/-- Finiteness of the actual isolated carrier transports without constructing
an auxiliary set of formal strips. -/
theorem finite_isolatedStrip_iff :
    Finite (IsolatedStrip x y) ↔ Finite (IsolatedStrip (tupleChord D x) (tupleChord D y)) :=
  (isolatedStripHomeomorph D).toEquiv.finite_iff

/-- Openness of any individual strip is also unchanged, for use with
stationary strips in the product construction. -/
theorem tupleStrip_isOpen_singleton_iff (u : Strip (piData D) x y) :
    IsOpen ({tupleStrip D u} : Set (Strip D (tupleChord D x) (tupleChord D y))) ↔
      IsOpen ({u} : Set (Strip (piData D) x y)) := by
  have h := (stripHomeomorph D).isOpen_image (s := {u})
  rw [Set.image_singleton] at h
  exact h

end JainFirst.Pairwise.TrineReindex
