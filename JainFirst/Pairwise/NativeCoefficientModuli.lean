module

public import JainFirst.Pairwise.NativeCoefficientStrips
public import JainFirst.Floer.StripQuotientClass

/-! The constructed local trine--torus weights descend to actual strip orbits. -/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer

variable {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
  {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The previously constructed trine--torus character on an actual strip orbit. -/
def nativeModuliWeight (q : StripModuli input output) : Kˣ :=
  nativePolygonWeight lambda q.polygonClass

@[simp] theorem nativeModuliWeight_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    nativeModuliWeight lambda (Quotient.mk (stripTranslation input output) u) =
      nativeStripWeight lambda u.val := rfl

/-- Literal longitudinal translation leaves the native local coefficient unchanged. -/
theorem nativeStripWeight_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t) = v.map (stripParameter (s+a),t)) :
    nativeStripWeight lambda u = nativeStripWeight lambda v := by
  unfold nativeStripWeight
  rw [u.polygonClass_eq_of_translation v a ha]

/-- The established endpoint gauge comparison also holds on unparametrized strips. -/
theorem nativeModuliEvaluation_ratio_same_chords
    (E : PolygonClass (TopCat.of TrineProduct) nativeLabels →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool)
      (B : ↥((nativeLabelPair b).singularHomology (ModuleCat.of ℤ ℤ) 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    (q r : StripModuli input output) :
    (E q.polygonClass).toMul / nativeModuliWeight lambda q =
      (E r.polygonClass).toMul / nativeModuliWeight lambda r := by
  induction q using Quotient.inductionOn with
  | h u =>
    induction r using Quotient.inductionOn with
    | h v => exact nativeStripEvaluation_ratio_same_chords lambda E hdisc u.val v.val

end JainFirst.Pairwise.NativeTorusWeights
