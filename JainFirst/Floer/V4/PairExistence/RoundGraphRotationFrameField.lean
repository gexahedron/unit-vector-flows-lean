module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTransition
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPrincipalCompatibility
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
public import JainFirst.Native.StripAnalysis.GeometricTailFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTransition
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# The smooth normalized chart transition on the actual strip

In the normalized end chart the transition is the composition of the
actual spatial rotation and the chart frame. Where the selected structure
is frozen to round, it intertwines the literal principal fields.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)

variable (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

include G φ u T ψ in
/-- The literal fibre transition function on the cylindrical coordinates. -/
@[expose] def roundGraphRotationChartField (z : Point) : Fibre →L[ℝ] Fibre :=
  roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T (Q z))

/-- The transition is a genuine linear equivalence wherever the strip
point belongs to the actual chart source. -/
theorem roundGraphRotationChartField_eq_equiv {z : Point}
    (hz : stripMap v z ∈ ψ.source) :
    roundGraphRotationChartField G φ u T ψ z =
      ((T.tangentFromModel (Q z)).trans (partialChartFrame ψ (stripMap v z) hz)).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun a ↦ roundGraphRotationChartTransition_eq G φ u T ψ (Q z) hz a

theorem roundGraphRotationChartField_inverse {z : Point}
    (hz : stripMap v z ∈ ψ.source) :
    let K : Fibre →L[ℝ] Fibre := roundGraphRotationChartField G φ u T ψ z
    LeftInverse K.inverse K ∧ RightInverse K.inverse K := by
  let e := (T.tangentFromModel (Q z)).trans (partialChartFrame ψ (stripMap v z) hz)
  have h : roundGraphRotationChartField G φ u T ψ z = e.toContinuousLinearMap :=
    roundGraphRotationChartField_eq_equiv G φ u T ψ hz
  change LeftInverse (roundGraphRotationChartField G φ u T ψ z).inverse
    (roundGraphRotationChartField G φ u T ψ z) ∧ RightInverse
      (roundGraphRotationChartField G φ u T ψ z).inverse (roundGraphRotationChartField G φ u T ψ z)
  rw [h, ContinuousLinearMap.inverse_equiv]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩

/-- The direct and inverse transitions are smooth within the closed strip
on every part of the chosen end chart. -/
theorem roundGraphRotationChartField_smooth {U : Set Point}
    (hU : ∀ z ∈ U ∩ closedStrip, stripMap v z ∈ ψ.source) :
    let K : Point → Fibre →L[ℝ] Fibre := roundGraphRotationChartField G φ u T ψ
    ContDiffOn ℝ ∞ K (U ∩ closedStrip) ∧
      ContDiffOn ℝ ∞ (fun z ↦ (K z).inverse) (U ∩ closedStrip) := by
  let K := roundGraphRotationChartField G φ u T ψ
  let R := fun z : Point ↦ fun d : D ↦ ofLp (stripMap v z d : Vec3)
  let M := stripMap T.matrixMap
  let f := fun z : Point ↦ (R z, M z)
  have hu := heightGraphStripStraightenedMap_smooth G X Y φ u
  have hR : ContDiffOn ℝ ∞ R closedStrip := by
    apply contDiffOn_pi.2
    intro d
    have hd : ContMDiff Iₛ (𝓡 2) ∞ (fun q : P ↦ q d) := contMDiff_apply (i := d)
    exact ((contMDiff_unitSphere_raw.comp hd).comp_contMDiffOn hu).contDiffOn
  have hf : ContDiffOn ℝ ∞ f (U ∩ closedStrip) := (hR.prodMk T.matrixMap_smooth).mono inter_subset_right
  have hK : ContDiffOn ℝ ∞ K (U ∩ closedStrip) := by
    intro z hz
    have hRead : ContDiffAt ℝ ∞ (roundGraphRotationChartTransition G φ u ψ) (f z) :=
      contDiffAt_roundGraphRotationChartTransition G φ u T ψ (Q z) (hU z hz)
    exact hRead.comp_contDiffWithinAt z (hf z hz)
  refine ⟨hK, fun z hz ↦ ?_⟩
  have hInv : (K z).IsInvertible :=
    ⟨_, (roundGraphRotationChartField_eq_equiv G φ u T ψ (hU z hz)).symm⟩
  exact (hK z hz).clm_inverse hInv

/-- On the frozen-round part of the genuine height strip, the actual
chart transition intertwines the chart and nonlinear centre principal fields. -/
theorem roundGraphRotationChartField_intertwines
    (A : StripData (I := Iₛ) (sphereProductForm D)) (hH : A.hamiltonian = (A₀).hamiltonian)
    {z : Point} (hz : z ∈ closedStrip) (hψ : stripMap v z ∈ ψ.source)
    (hRound : A.complexStructure.tangentEndomorphism (z.2, u.map (Q z)) =
      (J₀).toEndomorphism (u.map (Q z))) (a : Fibre) :
    let K : Fibre →L[ℝ] Fibre := roundGraphRotationChartField G φ u T ψ z
    stripEndChartPrincipal J₀ ψ (stripMap v) z (K a) =
      K (roundGraphSpatialCentreComplex G φ u T A z a) := by
  let q := Q z
  let x := v q
  let y := u.map q
  let t := z.2
  let K := roundGraphRotationChartField G φ u T ψ z
  let C := partialChartFrame ψ x hψ
  let e := chordFlowTangentTransport A (hσ).isNondegenerate x t
  let B := T.tangentFromModel q
  let S := roundGraphSpatialCentreFrame G φ u T q
  let J := A.complexStructure.tangentEndomorphism (t, y)
  have ht : (q.2 : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hHeight : chordVectorField A =
      fun _ ↦ (sphereProductForm D).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
    have he : chordVectorField A = chordVectorField A₀ := by
      unfold chordVectorField
      rw [hH]
    exact he.trans (roundGraphHeightPairData_vectorField G φ X Y)
  have hFlow : chordFlow A 0 t = TiltedTorus.productRotation
      (fun d : D ↦ sphereHeightRotation (roundGraphHeightAxes G φ X Y d) (q.2 : ℝ)) := by
    rw [chordFlow_eq_productRotation_of_height A _ hHeight, sub_zero, ht]
  have hpoint : chordFlow A 0 t x = y := by
    have h : chordFlow A 0 t x = chordFlow A₀ 0 t x := by
      unfold chordFlow chordVectorField
      rw [hH]
    rw [h, ← ht]
    exact heightGraphStripStraightenedMap_forward G X Y φ u q
  have hS (a : Fibre) : (e (B a) : Fibre) = (S a : Fibre) := by
    have he := chordFlowTangentTransport_apply A (hσ).isNondegenerate x t (B a)
    change (e (B a) : Fibre) = mfderiv Iₛ Iₛ (chordFlow A 0 t) x (B a) at he
    rw [hFlow] at he
    exact he.trans (roundGraphSpatialCentreFrame_apply G φ u T q a).symm
  have hJ : A.complexStructure.tangentEndomorphism (t, chordFlow A 0 t x) =
      (J₀).toEndomorphism (chordFlow A 0 t x) := by
    rw [hpoint]
    exact hRound
  have hComm (b : Fibre) : (e ((J₀).toEndomorphism x b) : Fibre) = J (e b) := by
    have h := chordFlowPulledStructure_eq_round_at_height A _ hHeight t x hJ b
    change e.symm (A.complexStructure.tangentEndomorphism (t, chordFlow A 0 t x) (e b)) =
      (J₀).toEndomorphism x b at h
    have he := congrArg (fun a : Fibre ↦ (e a : Fibre)) h
    rw [ContinuousLinearEquiv.apply_symm_apply] at he
    exact he.symm.trans (congrArg (fun p : P ↦ (A.complexStructure.tangentEndomorphism (t, p) (e b) : Fibre)) hpoint)
  have hPrincipal : B (roundGraphSpatialCentreComplex G φ u T A z a) = (J₀).toEndomorphism x (B a) := by
    apply e.injective
    calc
      _ = S (roundGraphSpatialCentreComplex G φ u T A z a) := hS _
      _ = J (S a) := by
        rw [roundGraphSpatialCentreComplex_apply, ContinuousLinearEquiv.apply_symm_apply]
      _ = J (e (B a)) := congrArg (fun b : Fibre ↦ (J b : Fibre)) (hS a).symm
      _ = _ := (hComm (B a)).symm
  have hChart (b : Fibre) :
      stripEndChartPrincipal J₀ ψ (stripMap v) z (C b) = C ((J₀).toEndomorphism x b) := by
    change mfderiv Iₛ 𝓘(ℝ, Fibre) ψ (ψ.symm (ψ x))
      ((J₀).toEndomorphism (ψ.symm (ψ x)) (mfderiv 𝓘(ℝ, Fibre) Iₛ ψ.symm (ψ x) (C b))) = _
    erw [ψ.left_inv hψ, ← partialChartFrame_symm_apply ψ x hψ (C b),
      ← partialChartFrame_toContinuousLinearMap ψ x hψ, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hk (b : Fibre) : K b = C (B b) := roundGraphRotationChartTransition_eq G φ u T ψ q hψ b
  change stripEndChartPrincipal J₀ ψ (stripMap v) z (K a) =
    K (roundGraphSpatialCentreComplex G φ u T A z a)
  rw [hk, hk, hChart, hPrincipal]

end JainFirst.Floer.V4

