module

public import JainFirst.Pairwise.TrineKleinHilbertSpatialCoefficients
public import JainFirst.Pairwise.TrineSpatialResidualIdentification
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Varying the datum on one fixed trine tube

The original strip supplies the transport and finite features. Each other
datum is evaluated on that same tube. The reference strip need not solve
the equation for the varied datum in order to identify its coefficients.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => Fin 3 → Vec3
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Point" => ℝ × ℝ
local notation "dι" => mfderiv I₃ Iₐ trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ}
  (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

local notation "features" => trineSpatialResidualFeatureMap u.map T
local notation "tubeAmbient" => trineSpatialResidualAmbient u.map

include hTube in
private theorem trineSpatialResidualComplex_eq_otherPair
    (A : StripData trineProductForm) (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (v : TangentSpace I₃ (S.tube (w, x))) :
    trineSpatialAmbientComplex A ((features w).1, tubeAmbient (features w, x))
        (dι (S.tube (w, x)) v) =
      dι (S.tube (w, x)) (A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x)) v) := by
  rw [trineSpatialResidualFeatureMap_time u.map T hw,
    trineSpatialResidualAmbient_eq_tube u T S hTube]
  exact trineSpatialAmbientComplex_inclusion A w.2 _ v

include hTube in
/-- The principal coefficient for any varied datum is the physical
principal coefficient on the original tube. -/
theorem trineSpatialResidualPrincipal_eq_otherPair
    (A : StripData trineProductForm) (w : Point) (hw : w ∈ closedStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (features w, x) ∈ trineSpatialResidualDomain u.map) :
    trineSpatialResidualPrincipal u.map A (trineSpatialResidualJetAt u.map T w, x) =
      S.pairPrincipalInFrame A w x := by
  simp only [SpatialStripTube.pairPrincipalInFrame, dite_eq_left hx]
  apply ContinuousLinearMap.ext
  intro v
  change trineSpatialResidualRead u.map (features w, x)
      (trineSpatialAmbientComplex A ((features w).1, tubeAmbient (features w, x))
        (fiberDerivative tubeAmbient (features w, x) v)) =
    S.tube_frame w x hx
      (A.complexStructure.tangentEndomorphism (w.2, S.tube (w, x))
        ((S.tube_frame w x hx).symm v))
  rw [trineSpatialResidualVertical_eq_tube u T S hTube w x hx,
    trineSpatialResidualComplex_eq_otherPair u T S hTube A w hw,
    trineSpatialResidualRead_eq_tube u T S hTube w x hx hq]

include hTube in
/-- The full zeroth residual of the varied datum uses the unchanged
horizontal derivatives and frame of the original tube. -/
theorem trineSpatialResidualZeroth_eq_otherPair
    (A : StripData trineProductForm) (w : Point) (hw : w ∈ openStrip) (x : Fibre)
    (hx : x ∈ ball 0 S.radius) (hq : (features w, x) ∈ trineSpatialResidualDomain u.map) :
    trineSpatialResidualZeroth u.map A (trineSpatialResidualJetAt u.map T w, x) =
      S.pairZerothResidualInFrame A w x := by
  simp only [SpatialStripTube.pairZerothResidualInFrame, dite_eq_left hx]
  let y := S.tube (w, x)
  let a : Fibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, x)) w (1, 0)
  let b : Fibre := mfderiv 𝓘(ℝ, Point) I₃ (fun z ↦ S.tube (z, x)) w (0, 1)
  let c : Fibre := chordVectorField A w.2 y
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (w.2, y)
  let Lι : Fibre →L[ℝ] Ambient := dι y
  let L := trineSpatialAmbientComplex A ((features w).1, tubeAmbient (features w, x))
  have hw' : w ∈ closedStrip := Ioo_subset_Icc_self hw
  change trineSpatialResidualRead u.map (features w, x)
    (trineSpatialResidualHorizontal u.map (features w, x)
        (fderivWithin ℝ features closedStrip w (1, 0)) +
      L (trineSpatialResidualHorizontal u.map (features w, x)
        (fderivWithin ℝ features closedStrip w (0, 1)) -
        trineSpatialAmbientHamiltonian A ((features w).1, tubeAmbient (features w, x)))) =
      S.tube_frame w x hx (a + J (b - c))
  have hX : trineSpatialAmbientHamiltonian A ((features w).1, tubeAmbient (features w, x)) = Lι c := by
    rw [trineSpatialResidualFeatureMap_time u.map T hw',
      trineSpatialResidualAmbient_eq_tube u T S hTube]
    exact trineSpatialAmbientHamiltonian_inclusion A w.2 y
  have hₛ : trineSpatialResidualHorizontal u.map (features w, x)
      (fderivWithin ℝ features closedStrip w (1, 0)) = Lι a :=
    trineSpatialResidualHorizontal_eq_tube u T S hTube w hw x hx (1, 0)
  have hₜ : trineSpatialResidualHorizontal u.map (features w, x)
      (fderivWithin ℝ features closedStrip w (0, 1)) = Lι b :=
    trineSpatialResidualHorizontal_eq_tube u T S hTube w hw x hx (0, 1)
  have hJ : L (Lι (b - c)) = Lι (J (b - c)) :=
    trineSpatialResidualComplex_eq_otherPair u T S hTube A w hw' x (b - c)
  rw [hₛ, hₜ, hX, ← map_sub, hJ, ← map_add]
  exact trineSpatialResidualRead_eq_tube u T S hTube w x hx hq _

end JainFirst.Pairwise.TrineAmbient
