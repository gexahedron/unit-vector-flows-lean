module

public import JainFirst.Pairwise.NativeVertexAntipodalDegrees
import all JainFirst.Pairwise.NativeTrineSymmetry
import all TauCeti.Topology.Category.TopPair

/-!
# The completed coefficient comparison for antipodal reversal

Both actual boundary characters are inverted by target antipodal composition.
The sign from longitudinal source reversal cancels this inversion. Thus the
comparison holds on every closed labelled class, and its open discrepancy is
constant on a complete end-chain fibre. The coefficient field is arbitrary,
so the result applies directly to the Laurent field with rescaled edge units.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels

/-- The actual target antipode preserves both retained native boundary labels. -/
theorem nativeLabels_antipode_mem (b : Bool) :
    MapsTo trineAmbientAntipode (nativeLabels b) (nativeLabels b) := by
  cases b
  · exact fun p hp ↦ trineAmbientAntipode_mem ⟨p, hp⟩
  · exact fun _ hp ↦ nativeTorus_antipode_mem hp

/-- The target antipode on actual labelled integral classes. -/
def nativeAntipodalLabelledClassMap : P ⟶ P :=
  PolygonClass.map (X := TopCat.of TrineProduct) (Y := TopCat.of TrineProduct)
    nativeLabels nativeLabels (TopCat.ofHom trineAmbientAntipode) id nativeLabels_antipode_mem

/-- The labelled action restricts to the literal relative map on each boundary. -/
theorem nativeAntipodalLabelledClassMap_disc (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativeAntipodalLabelledClassMap (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
      PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom trineAmbientAntipode) (nativeLabels_antipode_mem b))
          Zₘ 2 B) :=
  Native.Slice.Block.polygonClass_map_disc (X := TopCat.of TrineProduct)
    (Y := TopCat.of TrineProduct) nativeLabels nativeLabels
    (TopCat.ofHom trineAmbientAntipode) (id : Bool → Bool) nativeLabels_antipode_mem b B

variable {K : Type} [Field K]

/-- Both genuine relative characters invert under the same actual target map. -/
theorem nativeLabelCharacter_antipode (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativeLabelCharacter lambda b
      (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom trineAmbientAntipode) (nativeLabels_antipode_mem b))
        Zₘ 2 B) = -nativeLabelCharacter lambda b B := by
  cases b
  · have hm : TopPair.ofSubsetMap (TopCat.ofHom trineAmbientAntipode)
        (nativeLabels_antipode_mem false) = trineAntipodalPairMap := by
      apply TopPair.hom_ext_of_fst
      rfl
    rw [hm]
    exact nativeTrineCharacter_antipode lambda B
  · exact nativeTorusCharacter_antipode lambda B

/-- The actual source-reversal sign cancels inversion on every disc summand. -/
theorem nativeAntipodalEvaluation_disc (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonEvaluation lambda
      (-nativeAntipodalLabelledClassMap
        (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B)) =
      nativeLabelCharacter lambda b B := by
  rw [map_neg, nativeAntipodalLabelledClassMap_disc,
    nativePolygonEvaluation_disc, nativeLabelCharacter_antipode, neg_neg]

/-- Any chosen evaluation with the genuine disc characters is invariant under
signed antipodal action on closed classes. This includes the single integer
specialization used for completed counts. -/
theorem nativeEvaluation_antipode_closed (lambda : Fin 3 → Kˣ)
    (E : P →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool) (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    (a : P) (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    E (-nativeAntipodalLabelledClassMap a) = E a := by
  let F : P →ₗ[ℤ] Additive Kˣ := E.comp (-nativeAntipodalLabelledClassMap.hom)
  have hF : ∀ (b : Bool) (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)),
      F (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B := by
    intro b B
    change E (-nativeAntipodalLabelledClassMap
      (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B)) = _
    rw [map_neg, nativeAntipodalLabelledClassMap_disc, hdisc,
      nativeLabelCharacter_antipode, neg_neg]
  exact (nativeEvaluation_agree_closed lambda F hF a ha).trans
    (nativeEvaluation_agree_closed lambda E hdisc a ha).symm

/-- The signed antipodal discrepancy of a chosen evaluation is constant on
an actual end-chain fibre. -/
theorem nativeEvaluation_antipode_same_boundary (lambda : Fin 3 → Kˣ)
    (E : P →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool) (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    (a b : P) (hab : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    E (-nativeAntipodalLabelledClassMap a) - E a =
      E (-nativeAntipodalLabelledClassMap b) - E b := by
  have hz : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  let F : P →ₗ[ℤ] Additive Kˣ := E.comp (-nativeAntipodalLabelledClassMap.hom)
  have he := nativeEvaluation_antipode_closed lambda E hdisc (a - b) hz
  change F (a - b) = E (a - b) at he
  rw [map_sub, map_sub] at he
  exact sub_eq_sub_iff_add_eq_add.mpr
    ((sub_eq_sub_iff_add_eq_add.mp he).trans (add_comm _ _))

/-- Antipodal reversal preserves the actual coefficient on closed labelled classes. -/
theorem nativePolygonEvaluation_antipode_closed (lambda : Fin 3 → Kˣ) (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativePolygonEvaluation lambda (-nativeAntipodalLabelledClassMap a) =
      nativePolygonEvaluation lambda a :=
  nativeEvaluation_agree_closed lambda
    ((nativePolygonEvaluation lambda).comp (-nativeAntipodalLabelledClassMap.hom))
    (nativeAntipodalEvaluation_disc lambda) a ha

/-- The open-class reversal discrepancy depends only on the complete end chain. -/
theorem nativePolygonEvaluation_antipode_same_boundary (lambda : Fin 3 → Kˣ) (a b : P)
    (h : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativePolygonEvaluation lambda (-nativeAntipodalLabelledClassMap a) -
        nativePolygonEvaluation lambda a =
      nativePolygonEvaluation lambda (-nativeAntipodalLabelledClassMap b) -
        nativePolygonEvaluation lambda b :=
  nativeEvaluation_difference_same_boundary lambda
    ((nativePolygonEvaluation lambda).comp (-nativeAntipodalLabelledClassMap.hom))
    (nativeAntipodalEvaluation_disc lambda) a b h

/-- One actual reference class determines the unit ratio on its entire end-chain fibre. -/
theorem nativePolygonWeight_antipode_ratio (lambda : Fin 3 → Kˣ) (a b : P)
    (h : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativePolygonWeight lambda (-nativeAntipodalLabelledClassMap a) /
        nativePolygonWeight lambda a =
      nativePolygonWeight lambda (-nativeAntipodalLabelledClassMap b) /
        nativePolygonWeight lambda b := by
  exact congrArg Additive.toMul (nativePolygonEvaluation_antipode_same_boundary lambda a b h)

/-- The full fixed-ended coefficient relation, over the given field itself. -/
theorem exists_nativePolygonWeight_antipode_scalar (lambda : Fin 3 → Kˣ) (a : P) :
    ∃ c : Kˣ, ∀ b : P,
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b =
        PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a →
      nativePolygonWeight lambda (-nativeAntipodalLabelledClassMap b) =
        c * nativePolygonWeight lambda b := by
  refine ⟨nativePolygonWeight lambda (-nativeAntipodalLabelledClassMap a) /
    nativePolygonWeight lambda a, fun b hb ↦ ?_⟩
  exact (div_eq_iff_eq_mul).mp (nativePolygonWeight_antipode_ratio lambda b a hb)

end JainFirst.Pairwise.NativeTorusWeights
