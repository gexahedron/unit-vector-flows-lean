module

public import JainFirst.Pairwise.NativeCoefficientTopology
public import JainFirst.Pairwise.NativeTorusCircleCap
public import JainFirst.RelativeEvaluationCore
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

/-! Native relative characters assemble into one actual labelled-chain evaluation.
The degree-one vanishing theorem gives the required universal coefficient
isomorphism for the original coefficient group; no algebraic closure, divisible
envelope, or additional local-system existence certificate is required. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Uₘ" K => ModuleCat.of ℤ (Additive Kˣ)

/-- The actual two native boundary conditions, with labels retained at their intersections. -/
def nativeLabels (b : Bool) : Set TrineProduct :=
  Bool.rec {x | trineMomentCoordinates x = 0} nativeTorus b

/-- The actual native pair corresponding to a retained boundary label. -/
abbrev nativeLabelPair (b : Bool) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of TrineProduct) (nativeLabels b)

/-- The constructed native character on either of the actual relative groups. -/
def nativeLabelCharacter {K : Type} [Field K] (lambda : Fin 3 → Kˣ) :
    (b : Bool) → ↥((nativeLabelPair b).singularHomology Zₘ 2) →+ Additive Kˣ
  | false => nativeTrineCharacter lambda
  | true => nativeTorusCharacter lambda

/-- The first relative group vanishes for either actual boundary condition. -/
theorem nativeLabel_homologyOne_zero (b : Bool) :
    IsZero ((nativeLabelPair b).singularHomology Zₘ 1) := by
  cases b
  · exact nativeTrine_relativeHomologyOne_zero
  · exact nativeTorus_relativeHomologyOne_zero

variable {K : Type} [Field K]

/-- The two existing integral-linear category instances agree by uniqueness of integer scalar multiplication. -/
theorem moduleCat_intLinear_eq :
    (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear := by
  cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) with
  | mk h h₁ h₂ =>
    cases (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) with
    | mk h' h₁' h₂' =>
      have hh : h = h' := by funext X Y; exact Subsingleton.elim _ _
      cases hh
      rfl

/-- The existing integral universal coefficient theorem, over the original unit group. -/
def nativeRelativeKronecker (b : Bool) :
    (nativeLabelPair b).singularCohomology Zₘ ℤ (Uₘ K) 2 ≃ₗ[ℤ]
      ((nativeLabelPair b).singularHomology Zₘ 2 ⟶ Uₘ K) := by
  let := (nativeLabel_homologyOne_zero b).projective
  apply LinearEquiv.ofBijective ((nativeLabelPair b).singularKronecker ℤ 2)
  have h := (nativeLabelPair b).singularKronecker_bijective_succ_of_projective_homology
    Zₘ (Uₘ K) 1
  rw [← moduleCat_intLinear_eq] at h
  exact h

/-- The native additive character, with the existing module structures on its actual homology. -/
def nativeLabelLinearCharacter (lambda : Fin 3 → Kˣ) (b : Bool) :
    ↥((nativeLabelPair b).singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ where
  toFun := nativeLabelCharacter lambda b
  map_add' := (nativeLabelCharacter lambda b).map_add
  map_smul' z B := by
    simpa only [Int.cast_id, RingHom.id_apply] using
      map_intCast_smul (nativeLabelCharacter lambda b) ℤ ℤ z B

/-- The actual relative cohomology class dual to the constructed native character. -/
def nativeRelativeBackground (lambda : Fin 3 → Kˣ) (b : Bool) :
    (nativeLabelPair b).singularCohomology Zₘ ℤ (Uₘ K) 2 :=
  (nativeRelativeKronecker b).symm
    (ModuleCat.ofHom (nativeLabelLinearCharacter lambda b))

/-- Kronecker evaluation recovers the native character on every relative class. -/
theorem nativeRelativeBackground_kronecker (lambda : Fin 3 → Kˣ) (b : Bool) :
    (nativeLabelPair b).singularKronecker ℤ 2
      (nativeRelativeBackground lambda b) =
        ModuleCat.ofHom (nativeLabelLinearCharacter lambda b) :=
  (nativeRelativeKronecker b).apply_symm_apply _

/-- The ambient class furnished by either relative lift. -/
def nativeOwnAmbientBackground (lambda : Fin 3 → Kˣ) (b : Bool) :
    CohomologyTwo (Uₘ K) (TopCat.of TrineProduct) :=
  (nativeLabelPair b).singularCohomologyπ Zₘ ℤ (Uₘ K) 2
    (nativeRelativeBackground lambda b)

/-- The actual relative lift, initially considered over its own ambient image. -/
def nativeOwnBrane (lambda : Fin 3 → Kˣ) (b : Bool) :
    BackgroundBrane (nativeLabelPair b) (Uₘ K)
      (nativeOwnAmbientBackground lambda b) :=
  ⟨nativeRelativeBackground lambda b, rfl⟩

/-- The actual relative lift evaluates by the constructed homology character. -/
theorem nativeOwnBrane_evaluate (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    (nativeOwnBrane lambda b).evaluate B = nativeLabelCharacter lambda b B := by
  change ((nativeLabelPair b).singularKronecker ℤ 2
    (nativeRelativeBackground lambda b)).hom B = _
  rw [nativeRelativeBackground_kronecker]
  rfl

/-- Ambient degree-two cohomology is detected by integral degree-two homology. -/
theorem nativeAmbient_kronecker_injective : Function.Injective
    ((TopCat.of TrineProduct).singularKronecker (R := Zₘ) (M := Uₘ K) ℤ 2) := by
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).obj
      (TopCat.of TrineProduct)) := nativeAmbient_homologyOne_zero.projective
  have h := (TopCat.of TrineProduct).singularKronecker_bijective_succ_of_projective_homology
    Zₘ (Uₘ K) 1
  rw [← moduleCat_intLinear_eq] at h
  exact h.1

/-- Agreement on every absolute class makes the two actual cohomology backgrounds identical. -/
theorem nativeOwnAmbientBackground_eq (lambda : Fin 3 → Kˣ) (b : Bool) :
    nativeOwnAmbientBackground lambda b = nativeOwnAmbientBackground lambda false := by
  cases b
  · rfl
  · apply nativeAmbient_kronecker_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    erw [← (nativeOwnBrane lambda true).evaluate_absolute,
      ← (nativeOwnBrane lambda false).evaluate_absolute,
      nativeOwnBrane_evaluate, nativeOwnBrane_evaluate]
    exact (nativeCharacters_agree_absolute lambda s).symm

/-- The common native degree-two background over K itself. -/
def nativeAmbientBackground (lambda : Fin 3 → Kˣ) :
    CohomologyTwo (Uₘ K) (TopCat.of TrineProduct) :=
  nativeOwnAmbientBackground lambda false

/-- The native trine and torus are actual relative lifts of one common background. -/
def nativeBranes (lambda : Fin 3 → Kˣ) (b : Bool) :
    BackgroundBrane (nativeLabelPair b) (Uₘ K) (nativeAmbientBackground lambda) :=
  ⟨nativeRelativeBackground lambda b, nativeOwnAmbientBackground_eq lambda b⟩

/-- The common-background lifts preserve every value of the native characters. -/
theorem nativeBranes_evaluate (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    (nativeBranes lambda b).evaluate B = nativeLabelCharacter lambda b B :=
  nativeOwnBrane_evaluate lambda b B

/-- One actual evaluation for mixed native chains, constructed by the existing cone theorem. -/
def nativePolygonEvaluation (lambda : Fin 3 → Kˣ) :
    PolygonClass (TopCat.of TrineProduct) nativeLabels →ₗ[ℤ] Additive Kˣ :=
  PolygonClass.evaluate (X := TopCat.of TrineProduct) (M := Uₘ K)
    (χ := nativeAmbientBackground lambda) nativeLabels (nativeBranes lambda)

/-- Single-boundary pieces retain their actual native relative character. -/
theorem nativePolygonEvaluation_disc (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonEvaluation lambda (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
      nativeLabelCharacter lambda b B := by
  rw [nativePolygonEvaluation, PolygonClass.evaluate_disc, nativeBranes_evaluate]

/-- Every sphere contribution has its prescribed actual factor degrees. -/
theorem nativePolygonEvaluation_absolute (lambda : Fin 3 → Kˣ)
    (s : IntegralSecondHomology TrineProduct) :
    nativePolygonEvaluation lambda (PolygonClass.absolute (X := TopCat.of TrineProduct) nativeLabels s) =
      CanonicalDoubleWeights.sphereRootCharacter (fun i => lambda i ^ 2)
        (trineProjectionDegrees s) := by
  erw [nativePolygonEvaluation, PolygonClass.evaluate_absolute]
  erw [← (nativeBranes lambda false).evaluate_absolute, nativeBranes_evaluate]
  exact nativeTrineCharacter_sphere lambda s

/-- Multiplicative weights on actual labelled chains. -/
def nativePolygonWeight (lambda : Fin 3 → Kˣ)
    (a : PolygonClass (TopCat.of TrineProduct) nativeLabels) : Kˣ :=
  (nativePolygonEvaluation lambda a).toMul

/-- Composition of represented pieces multiplies weights. -/
theorem nativePolygonWeight_add (lambda : Fin 3 → Kˣ)
    (a b : PolygonClass (TopCat.of TrineProduct) nativeLabels) :
    nativePolygonWeight lambda (a + b) = nativePolygonWeight lambda a * nativePolygonWeight lambda b := by
  simp [nativePolygonWeight]

/-- Attaching an actual relative disc contributes its already constructed native character. -/
theorem nativePolygonWeight_attach_disc (lambda : Fin 3 → Kˣ)
    (a : PolygonClass (TopCat.of TrineProduct) nativeLabels) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonWeight lambda (a + PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
      nativePolygonWeight lambda a * (nativeLabelCharacter lambda b B).toMul := by
  rw [nativePolygonWeight_add]
  unfold nativePolygonWeight
  rw [nativePolygonEvaluation_disc]

/-- The actual two cap pieces cancel in the common labelled-chain character. -/
theorem nativePolygonEvaluation_commonCircle_caps (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    nativePolygonEvaluation lambda
      (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels false (commonCircleCapClass reverse) -
        PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels true (commonCircleTorusCapClass reverse)) = 0 := by
  erw [map_sub, nativePolygonEvaluation_disc, nativePolygonEvaluation_disc]
  exact sub_eq_zero.mpr (nativeCharacters_commonCircleCap_eq lambda reverse)

end JainFirst.Pairwise.NativeTorusWeights
