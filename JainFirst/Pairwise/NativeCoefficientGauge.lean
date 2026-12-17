module

public import JainFirst.Pairwise.NativeCoefficientAssembly
public import JainFirst.StripCompactnessRelativeCyclesCore

/-! The ambiguity of the constructed native evaluation is confined to the
actual open end chain. Reference changes therefore give the usual gauge
formula without constructing a local system on a separate path space. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels

variable {K : Type} [Field K]

/-- The actual singular chain complex is exact in degree one. -/
theorem nativeAmbient_chains_exact_one :
    ((TopCat.toSSet.obj (TopCat.of TrineProduct)).chainComplex Zₘ).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact nativeAmbient_homologyOne_zero

/-- Any evaluation with the same native disc restrictions agrees on every closed labelled class. -/
theorem nativeEvaluation_agree_closed (lambda : Fin 3 → Kˣ) (E : P →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool) (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    (a : P) (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    E a = nativePolygonEvaluation lambda a := by
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero
    (X := TopCat.of TrineProduct) nativeLabels false nativeAmbient_chains_exact_one a ha
  rw [hz, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hdisc, nativePolygonEvaluation_disc]

/-- The difference between two admissible evaluations depends only on the actual end chain. -/
theorem nativeEvaluation_difference_same_boundary (lambda : Fin 3 → Kˣ)
    (E : P →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool) (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    (a b : P) (hboundary : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    E a - nativePolygonEvaluation lambda a = E b - nativePolygonEvaluation lambda b := by
  have hz : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels (a - b) = 0 := by
    rw [map_sub, hboundary, sub_self]
  have h := nativeEvaluation_agree_closed lambda E hdisc (a - b) hz
  rw [map_sub, map_sub] at h
  exact sub_eq_sub_iff_add_eq_add.mpr
    ((sub_eq_sub_iff_add_eq_add.mp h).trans (add_comm _ _))

/-- The gauge at an endpoint is read from its actual reference polygon class. -/
def nativeReferenceGauge {ι : Type} (lambda : Fin 3 → Kˣ)
    (E : P →ₗ[ℤ] Additive Kˣ) (reference : ι → P) (i : ι) : Kˣ :=
  (E (reference i) - nativePolygonEvaluation lambda (reference i)).toMul

/-- Changing the common evaluation changes a represented strip by endpoint gauge factors.
The premise is only its actual boundary relation to the two reference classes. -/
theorem nativeEvaluation_reference_gauge {ι : Type} (lambda : Fin 3 → Kˣ)
    (E : P →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool) (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    (reference : ι → P) (i j : ι) (a : P)
    (hboundary : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels (reference j - reference i)) :
    (E a).toMul = nativeReferenceGauge lambda E reference j * nativePolygonWeight lambda a *
      (nativeReferenceGauge lambda E reference i)⁻¹ := by
  have h := nativeEvaluation_difference_same_boundary lambda E hdisc a
    (reference j - reference i) hboundary
  rw [map_sub, map_sub] at h
  have he : E a = (E (reference j) - nativePolygonEvaluation lambda (reference j)) +
      nativePolygonEvaluation lambda a -
        (E (reference i) - nativePolygonEvaluation lambda (reference i)) := by
    apply sub_eq_iff_eq_add.mp at h
    rw [h]
    abel
  rw [he]
  rfl

end JainFirst.Pairwise.NativeTorusWeights
