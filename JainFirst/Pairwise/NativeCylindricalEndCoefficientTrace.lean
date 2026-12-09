module

public import JainFirst.Pairwise.NativeCylindricalEndCoefficients
public import JainFirst.Pairwise.NativeStageDegreeArea
import all JainFirst.Pairwise.NativeCylindricalEndCoefficients
import all JainFirst.Pairwise.NativeCylindricalEndAmbientMap
import all JainFirst.Pairwise.NativeCylindricalTraceSphereEnds
import all JainFirst.Pairwise.NativeGraphDegrees
import all JainFirst.Pairwise.HomeomorphCoefficientTransport

/-!
# The actual outgoing selected-edge lift has the trace normalization

Read the full outgoing sphere from the literal upper label. Its local inverse
sphere transport commutes with the full-dart inverse and the original active
stage projection. The existing antidiagonal/off-diagonal degree bridge then
identifies the selected integer component with the actual trace half-Maslov
character. No desired character comparison is an input. All remaining
components retain the actual returned stage class; the return fixes every
remaining dart. This is a relative-disc character identity, not an equality of
independently chosen open-polygon normalizations.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti

namespace JainFirst.Pairwise.GraphCoefficients

open CoefficientTransport GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Pair" => (UnitSphere × UnitSphere)

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)

/-- Read the literal selected pair from the complete actual outgoing upper
label, including the native polar caps and all unchanged remaining factors. -/
def nativeTraceEndOutgoingSphereProjection (s : Finset E) :
    nativeTraceEndUpperPair hR hsmall e (insert e s, true) ⟶ nativeOutgoingSpherePair R :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ((ContinuousMap.eval (e, false)).prodMk (ContinuousMap.eval (e, true))))
    (fun x hx ↦ by
      have h : x ∈ nativeTraceOutgoingStage R s e :=
        (nativeTraceEndUpperSupport_outgoing hR hsmall e s) ▸ hx
      exact h.1)

/-- The selected-pair inverse is exactly the selected part of the full-dart
return. The target is the ORIGINAL parameterized antidiagonal pair. -/
theorem nativeTraceEndOutgoingSphereProjection_return (s : Finset E) :
    nativeTraceEndOutgoingSphereProjection hR hsmall e s ≫
        (nativeTraceSphereEndPairIso hR hsmall).inv =
      (imagePairIso (edgeStage (insert e s))
        (nativeTraceEdgeEndHomeomorph hR hsmall e)).inv ≫
          stageAntidiagonalPairMap (insert e s) e (Finset.mem_insert_self e s) := by
  apply TopPair.hom_ext_of_fst
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, imagePairIso_inv_fst]
  dsimp only [nativeTraceEndOutgoingSphereProjection, nativeTraceSphereEndPairIso,
    stageAntidiagonalPairMap]
  erw [TopPair.ofSubsetMap_fst]
  dsimp only [TopPair.ofHom, TopPair.Hom.fst]
  apply TopCat.ext
  intro x
  erw [TopCat.comp_app, TopCat.comp_app]
  change (nativeSphereEndHomeomorph (nativeTraceSphereEndData hR hsmall)).symm
      (x (e, false), x (e, true)) =
    (nativeTraceEdgeEndHomeomorphInv hR hsmall e x (e, false),
      nativeTraceEdgeEndHomeomorphInv hR hsmall e x (e, true))
  exact (nativeTraceEdgeEndHomeomorphInv_at_edge hR hsmall e x).symm

/-- The normalized literal outgoing sphere degree is the chosen active stage
diagonal degree of the actual returned class. The existing antidiagonal-to-
off-diagonal bridge supplies the normalization, with no new sign choice. -/
theorem nativeTraceEndOutgoingSphereProjection_degree (s : Finset E) :
    TopPair.singularHomologyMap (nativeTraceEndOutgoingSphereProjection hR hsmall e s) Zₘ 2 ≫
        cylindricalTraceOutgoingSphereDegree hR hsmall =
      TopPair.singularHomologyMap
        (imagePairIso (edgeStage (insert e s))
          (nativeTraceEdgeEndHomeomorph hR hsmall e)).inv Zₘ 2 ≫
        stageDiagonalDegree (insert e s) e (Finset.mem_insert_self e s) := by
  rw [cylindricalTraceOutgoingSphereDegree, ← Category.assoc,
    ← TopPair.singularHomologyMap_comp, nativeTraceEndOutgoingSphereProjection_return,
    TopPair.singularHomologyMap_comp, Category.assoc,
    stageAntidiagonalDegree_eq_stageDiagonalDegree]

/-- On every actual outgoing upper relative class the selected component of
the transported integral lift is twice the normalized outgoing sphere degree. -/
theorem nativeTraceEndUpperBrane_outgoing_selectedDegree (s : Finset E)
    (B : ↥((nativeTraceEndUpperPair hR hsmall e (insert e s, true)).singularHomology Zₘ 2)) :
    (nativeTraceEndUpperBrane G φ hR hsmall e (insert e s, true)).evaluate B e =
      2 * cylindricalTraceOutgoingSphereDegree hR hsmall
        (TopPair.singularHomologyMap
          (nativeTraceEndOutgoingSphereProjection hR hsmall e s) Zₘ 2 B) := by
  let B' := TopPair.singularHomologyMap
    (imagePairIso (edgeStage (insert e s))
      (nativeTraceEdgeEndHomeomorph hR hsmall e)).inv Zₘ 2 B
  have hnormalized : cylindricalTraceOutgoingSphereDegree hR hsmall
      (TopPair.singularHomologyMap
        (nativeTraceEndOutgoingSphereProjection hR hsmall e s) Zₘ 2 B) =
      stageDiagonalDegree (insert e s) e (Finset.mem_insert_self e s) B' :=
    ConcreteCategory.congr_hom (nativeTraceEndOutgoingSphereProjection_degree hR hsmall e s) B
  have hdegree : stageDegrees (insert e s) B' e =
      2 * stageDiagonalDegree (insert e s) e (Finset.mem_insert_self e s) B' := by
    rw [stageDegrees]
    erw [ModuleCat.ofHom_apply, LinearMap.pi_apply]
    rw [dite_eq_left (Finset.mem_insert_self e s), LinearMap.smul_apply, zsmul_eq_mul]
    norm_num [ModuleCat.Hom.hom]
    rfl
  rw [nativeTraceEndUpperBrane_evaluate_true]
  exact hdegree.trans (congrArg (fun z : ℤ ↦ 2 * z) hnormalized.symm)

/-- The selected integral upper character is the actual half-Maslov character
after the full outgoing sphere projection and its genuine trace inclusion. -/
theorem nativeTraceEndUpperBrane_outgoing_selectedHalfMaslov (s : Finset E)
    (B : ↥((nativeTraceEndUpperPair hR hsmall e (insert e s, true)).singularHomology Zₘ 2)) :
    (nativeTraceEndUpperBrane G φ hR hsmall e (insert e s, true)).evaluate B e =
      cylindricalTraceHalfMaslov hR hsmall
        (TopPair.singularHomologyMap (cylindricalTraceOutgoingSpherePairMap hR hsmall) Zₘ 2
          (TopPair.singularHomologyMap
            (nativeTraceEndOutgoingSphereProjection hR hsmall e s) Zₘ 2 B)) := by
  exact (nativeTraceEndUpperBrane_outgoing_selectedDegree G φ hR hsmall e s B).trans
    (cylindricalTraceHalfMaslov_outgoingSphere hR hsmall _).symm

/-- Every remaining integer component is still evaluated on the ACTUAL
returned class. No replacement by a separately chosen end character occurs. -/
theorem nativeTraceEndUpperBrane_outgoing_rest (s : Finset E)
    (B : ↥((nativeTraceEndUpperPair hR hsmall e (insert e s, true)).singularHomology Zₘ 2))
    (f : E) (_hf : f ≠ e) :
    (nativeTraceEndUpperBrane G φ hR hsmall e (insert e s, true)).evaluate B f =
      stageDegrees (insert e s) (TopPair.singularHomologyMap
        (imagePairIso (edgeStage (insert e s))
          (nativeTraceEdgeEndHomeomorph hR hsmall e)).inv Zₘ 2 B) f :=
  congrFun (nativeTraceEndUpperBrane_evaluate_true G φ hR hsmall e (insert e s) B) f

/-- The actual return used in all those remaining stage components fixes each
remaining original dart, on the full ambient space, not only on its support. -/
theorem nativeTraceEndOutgoingReturn_away (s : Finset E) (x : Ambient E)
    (d : Dart E) (hd : d.1 ≠ e) :
    (TopPair.Hom.fst
      (imagePairIso (edgeStage (insert e s))
        (nativeTraceEdgeEndHomeomorph hR hsmall e)).inv) x d = x d := by
  rw [imagePairIso_inv_fst]
  erw [TopCat.ofHom_apply]
  change nativeTraceEdgeEndHomeomorphInv hR hsmall e x d = x d
  exact nativeTraceEdgeEndHomeomorphInv_away hR hsmall e x d hd

end JainFirst.Pairwise.GraphCoefficients
