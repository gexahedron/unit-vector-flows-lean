module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalCompatibility
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# The fixed round principal coefficient in the actual spatial frame

Both the strip transport and the forward height flow are literal product
rotations. Their composition intertwines the round structure with one
fixed model matrix. In particular all frozen round tails have this exact
same coefficient, not merely a limiting conjugate.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "U" => heightGraphStripStraightenedMap G X Y φ u
local notation "J₀" => potentialProductStructure D
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "Jmodel" => StripProductTransport.modelStructure (u := U)
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)

/-- The original centre frame intertwines the fixed round model at
every point of the compactified strip. -/
theorem roundGraphSpatialCentreFrame_intertwines_round (q : Square) (v : Fibre) :
    roundGraphSpatialCentreFrame G φ u T q (Jmodel v) =
      (J₀).toEndomorphism (u.map q) (roundGraphSpatialCentreFrame G φ u T q v) := by
  let R := fun d : D ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y d) (q.2 : ℝ)
  let H := TiltedTorus.productRotation R
  have hp : H (U q) = u.map q := by
    have h := heightGraphStripStraightenedMap_forward G X Y φ u q
    rw [chordFlow_eq_productRotation_of_height A₀ _
      (roundGraphHeightPairData_vectorField G φ X Y), sub_zero] at h
    exact h
  have hc := ((SmoothAlmostComplexStructure.eq_pullback_iff H J₀).1
    (TiltedTorus.pullback_productRotation_J₀ R).symm) (U q) (T.tangentFromModel q v)
  calc
    (show Fibre from roundGraphSpatialCentreFrame G φ u T q (Jmodel v)) =
        (mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q (Jmodel v)) : Fibre) :=
      roundGraphSpatialCentreFrame_apply G φ u T q (Jmodel v)
    _ = mfderiv Iₛ Iₛ H (U q) ((J₀).toEndomorphism (U q) (T.tangentFromModel q v)) :=
      congrArg (mfderiv Iₛ Iₛ H (U q)) (T.tangentFromModel_intertwines q v)
    _ = (J₀).toEndomorphism (H (U q)) (show Fibre from mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)) := hc
    _ = (J₀).toEndomorphism (u.map q) (show Fibre from mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)) :=
      congrArg (fun y : P ↦
        ((J₀).toEndomorphism y (show Fibre from mfderiv Iₛ Iₛ H (U q) (T.tangentFromModel q v)) : Fibre)) hp
    _ = (J₀).toEndomorphism (u.map q) (roundGraphSpatialCentreFrame G φ u T q v) :=
      congrArg (fun a : Fibre ↦ (J₀).toEndomorphism (u.map q) a)
        (roundGraphSpatialCentreFrame_apply G φ u T q v).symm

/-- Wherever the chosen structure is round at the actual strip point,
the principal coefficient in the original frame is exactly constant. -/
theorem roundGraphSpatialCentrePrincipal_eq_model_of_round
    (A : StripData (I := Iₛ) (sphereProductForm D)) (z : Point)
    (hRound : A.complexStructure.tangentEndomorphism (z.2, u.map (Q z)) =
      (J₀).toEndomorphism (u.map (Q z))) :
    (roundGraphSpatialCentreComplex G φ u T A z).toLinearMap.toContinuousLinearMap = Jmodel := by
  apply ContinuousLinearMap.ext
  intro v
  apply (roundGraphSpatialCentreFrame G φ u T (Q z)).injective
  change roundGraphSpatialCentreFrame G φ u T (Q z)
      (roundGraphSpatialCentreComplex G φ u T A z v) =
    roundGraphSpatialCentreFrame G φ u T (Q z) (Jmodel v)
  rw [roundGraphSpatialCentreComplex_apply, ContinuousLinearEquiv.apply_symm_apply, hRound]
  exact (roundGraphSpatialCentreFrame_intertwines_round G φ u T (Q z) v).symm

/-- The model almost complex structure selected from the same actual
frame and the round pair. -/
def roundGraphSpatialReferenceComplex : AlmostComplexStructure Fibre :=
  roundGraphSpatialCentreComplex G φ u T A₀ 0

theorem roundGraphSpatialReferenceComplex_compatible :
    (StripProductTransport.modelSymplecticForm U).Compatible
      (roundGraphSpatialReferenceComplex G φ u T) :=
  roundGraphSpatialCentreComplex_compatible G φ u T A₀ 0

theorem roundGraphSpatialReferenceComplex_matrix :
    (roundGraphSpatialReferenceComplex G φ u T).toLinearMap.toContinuousLinearMap = Jmodel :=
  roundGraphSpatialCentrePrincipal_eq_model_of_round G φ u T A₀ 0
    (roundGraphHeightPairData_complexStructure G φ X Y _ _)

/-- The actual round reference principal field is constant everywhere. -/
theorem roundGraphSpatialCentreComplex_round_eq_reference (z : Point) :
    roundGraphSpatialCentreComplex G φ u T A₀ z = roundGraphSpatialReferenceComplex G φ u T := by
  apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
  exact (roundGraphSpatialCentrePrincipal_eq_model_of_round G φ u T A₀ z
    (roundGraphHeightPairData_complexStructure G φ X Y _ _)).trans
      (roundGraphSpatialReferenceComplex_matrix G φ u T).symm

end JainFirst.Floer.V4
