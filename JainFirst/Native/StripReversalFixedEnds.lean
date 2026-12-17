module

public import JainFirst.Native.StripReversalClass
public import JainFirst.Native.StripReversalFreeness
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Native.StripReversalTopology
import all JainFirst.Floer.StripClassCore

/-!
# Reversal on an actual antipodally paired end fibre

When the two full Hamiltonian chords are exchanged by the target involution,
source reversal acts on one native moduli space. It is an involution on the
whole isolated translation quotient, and it is free whenever the target action
has no fixed point. No index, regularity, or finiteness premise is used.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.StripAntiSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  (A : StripAntiSymmetry D L₀ L₁) (x : HamiltonianChord D L₀ L₁)

/-- The actual reversed strip with its double-transformed end identified. -/
def fixedEndStrip (u : Strip D x (A.chord x)) : Strip D x (A.chord x) where
  map := (A.strip u).map
  atOutput := (A.strip u).atOutput
  atInput t := by simpa only [A.chord_twice] using (A.strip u).atInput t
  atLower := (A.strip u).atLower
  atUpper := (A.strip u).atUpper
  smooth := (A.strip u).smooth
  equation := (A.strip u).equation
  finiteEnergy := (A.strip u).finiteEnergy

@[simp] theorem fixedEndStrip_map (u : Strip D x (A.chord x)) :
    (A.fixedEndStrip x u).map = A.compactMap u.map := rfl

/-- Applying the physical reversal twice gives exactly the original strip. -/
theorem fixedEndStrip_involutive : Involutive (A.fixedEndStrip x) := by
  intro u
  apply strip_ext_map
  exact A.compactMap_twice u.map

/-- The native nonstationary condition is unchanged. -/
theorem fixedEndStrip_nonstationary_iff (u : Strip D x (A.chord x)) :
    (A.fixedEndStrip x u).Nonstationary ↔ u.Nonstationary :=
  A.strip_nonstationary_iff u

/-- Reversal is a self-homeomorphism of the actual fixed-ended strip space. -/
def fixedEndStripHomeomorph : Strip D x (A.chord x) ≃ₜ Strip D x (A.chord x) where
  toFun := A.fixedEndStrip x
  invFun := A.fixedEndStrip x
  left_inv := A.fixedEndStrip_involutive x
  right_inv := A.fixedEndStrip_involutive x
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact A.continuous_compactMap.comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact A.continuous_compactMap.comp continuous_induced_dom

/-- The same self-homeomorphism on nonstationary representatives. -/
def fixedEndNonstationaryHomeomorph :
    {u : Strip D x (A.chord x) // u.Nonstationary} ≃ₜ
      {u : Strip D x (A.chord x) // u.Nonstationary} :=
  (A.fixedEndStripHomeomorph x).subtype (fun u ↦ (A.fixedEndStrip_nonstationary_iff x u).symm)

/-- The actual translation relation is preserved, with the shift negated. -/
theorem fixedEndTranslation_iff
    (u v : {u : Strip D x (A.chord x) // u.Nonstationary}) :
    (stripTranslation x (A.chord x)).r u v ↔
      (stripTranslation x (A.chord x)).r
        (A.fixedEndNonstationaryHomeomorph x u) (A.fixedEndNonstationaryHomeomorph x v) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, fun s t ↦ ?_⟩
    change A.compactMap u.val.map (stripParameter s, t) =
      A.compactMap v.val.map (stripParameter (s + -a), t)
    simpa only [compactMap_finite, neg_add, neg_neg] using congrArg A.map (ha (-s) t)
  · rintro ⟨a, ha⟩
    refine ⟨-a, fun s t ↦ ?_⟩
    have he := ha (-s) t
    change A.compactMap u.val.map (stripParameter (-s), t) =
      A.compactMap v.val.map (stripParameter (-s + a), t) at he
    apply A.involutive.injective
    simpa only [compactMap_finite, neg_add, neg_neg] using he

/-- The physical reversal on the full fixed-ended translation quotient. -/
@[no_expose] def fixedEndModuliHomeomorph :
    StripModuli x (A.chord x) ≃ₜ StripModuli x (A.chord x) := by
  unfold StripModuli
  exact Homeomorph.Quotient.congr (A.fixedEndNonstationaryHomeomorph x)
    (A.fixedEndTranslation_iff x)

@[simp] theorem fixedEndModuliHomeomorph_mk
    (u : {u : Strip D x (A.chord x) // u.Nonstationary}) :
    A.fixedEndModuliHomeomorph x (Quotient.mk (stripTranslation x (A.chord x)) u) =
      Quotient.mk (stripTranslation x (A.chord x)) (A.fixedEndNonstationaryHomeomorph x u) :=
  Quotient.congr_mk (A.fixedEndNonstationaryHomeomorph x).toEquiv
    (A.fixedEndTranslation_iff x) u

/-- Reversal squares to the identity on the original moduli space itself. -/
theorem fixedEndModuliHomeomorph_involutive : Involutive (A.fixedEndModuliHomeomorph x) := by
  intro q
  induction q using Quotient.inductionOn with
  | h u =>
    rw [fixedEndModuliHomeomorph_mk, fixedEndModuliHomeomorph_mk]
    congr 1
    apply Subtype.ext
    exact A.fixedEndStrip_involutive x u.val

/-- The quotient homeomorphism preserves and reflects every isolated orbit. -/
theorem fixedEnd_isolated_iff (q : StripModuli x (A.chord x)) :
    IsOpen ({A.fixedEndModuliHomeomorph x q} : Set (StripModuli x (A.chord x))) ↔
      IsOpen ({q} : Set (StripModuli x (A.chord x))) := by
  simpa only [Set.image_singleton] using
    ((A.fixedEndModuliHomeomorph x).isOpen_image (s := {q}))

/-- Restrict the physical involution to the complete isolated carrier. -/
def fixedEndIsolatedHomeomorph :
    SplitProduct.IsolatedStrip x (A.chord x) ≃ₜ SplitProduct.IsolatedStrip x (A.chord x) :=
  (A.fixedEndModuliHomeomorph x).subtype (fun q ↦ (A.fixedEnd_isolated_iff x q).symm)

/-- This is an involution on the full isolated carrier, without an index filter. -/
theorem fixedEndIsolatedHomeomorph_involutive :
    Involutive (A.fixedEndIsolatedHomeomorph x) := by
  intro q
  apply Subtype.ext
  exact A.fixedEndModuliHomeomorph_involutive x q.val

/-- A fixed-point-free target makes reversal free on every actual isolated orbit. -/
theorem fixedEndIsolatedHomeomorph_ne_self (hfree : ∀ p, A.map p ≠ p)
    (q : SplitProduct.IsolatedStrip x (A.chord x)) :
    A.fixedEndIsolatedHomeomorph x q ≠ q := by
  intro he
  have hq := congrArg Subtype.val he
  change A.fixedEndModuliHomeomorph x q.val = q.val at hq
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  rw [← hu, fixedEndModuliHomeomorph_mk] at hq
  exact A.strip_not_translation hfree u.val (Quotient.exact hq)

/-- The native signed class formula is unchanged by identifying the paired ends. -/
theorem fixedEndStrip_polygonClass (u : Strip D x (A.chord x)) :
    (A.fixedEndStrip x u).polygonClass = -A.labelledClassMap u.polygonClass := by
  have h := A.strip_polygonClass u
  rw [Strip.polygonClass_eq_signedSquareClass] at h ⊢
  exact h

/-- The same actual signed class action holds on the quotient. -/
theorem fixedEndModuliHomeomorph_polygonClass (q : StripModuli x (A.chord x)) :
    (A.fixedEndModuliHomeomorph x q).polygonClass = -A.labelledClassMap q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    rw [fixedEndModuliHomeomorph_mk, StripModuli.polygonClass_mk,
      StripModuli.polygonClass_mk]
    exact A.fixedEndStrip_polygonClass x u.val

/-- Every isolated orbit has the same physical signed class transformation. -/
theorem fixedEndIsolatedHomeomorph_polygonClass
    (q : SplitProduct.IsolatedStrip x (A.chord x)) :
    (A.fixedEndIsolatedHomeomorph x q).val.polygonClass = -A.labelledClassMap q.val.polygonClass :=
  A.fixedEndModuliHomeomorph_polygonClass x q.val

end JainFirst.Floer.StripAntiSymmetry
