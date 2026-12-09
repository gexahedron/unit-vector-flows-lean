module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryOrientation
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordSign
public import JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Native.StripAnalysis.StripUnitaryRealFrames
public import JainFirst.Native.StripAnalysis.StripOrientedPairing
public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.Strip

/-! The two unitary end determinants of the actual strip compare to the fixed geometric chord degrees. -/

public noncomputable section

open Complex Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 1800
set_option maxHeartbeats 10500000

variable {V E : Type} [Fintype V] [Fintype E] [Nonempty (Dart E)] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (X Y : Option V2.Label)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "L" X:max => V2.decoratedLabels G X
local notation "ref" => roundGraphHeightPairData G φ X Y
local notation "B" b:max => (graphBranes G φ (V2.decoration (ite (b = true) Y X)))
local notation "F" b:max => (roundGraphUntwistedBraneEmbedding G φ X Y b)
local notation "cap" b:max => (ite (b = true) chordFinish chordStart : ChordInterval)
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "R" n:max => ((Fin n → ℝ))

variable (pair : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hH : pair.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
variable (input output : HamiltonianChord (I := sphereProductModel (Dart E)) pair
  (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) (u : Strip pair input output)

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u
local notation "w" => heightGraphStripStraightenedMap G X Y φ u₀
local notation "g" d:max => (roundGraphHeightChordOfSameHamiltonian G φ X Y pair hH (ite (d = true) input output))

omit [Nonempty (Dart E)] in
private theorem roundGraphSpatialChordEnd_value (d : Bool) (t : ChordInterval) :
    w (cap d, t) = (g d).val chordStart := by
  let hform := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hw : w = chordFlowStraightenedMap hform u := by
    apply ContinuousMap.ext
    intro q
    change chordFlow ref (q.2 : ℝ) 0 (u.map q) = chordFlow pair (q.2 : ℝ) 0 (u.map q)
    unfold chordFlow chordVectorField
    rw [hH]
  rw [hw]
  cases d
  · exact chordFlowStraightenedMap_atOutput hform u t
  · exact chordFlowStraightenedMap_atInput hform u t

/-- The same compactified frames used for the strip index have the same
product of end signs as the two fixed oriented physical chord intersections. -/
theorem roundGraphSpatial_endDeterminant_mul_pos_iff
    (T : StripProductTransport w)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix)
    {n : ℕ} (hCard : n + 1 = Fintype.card D) (e : Fibre ≃L[ℝ] H (n + 1))
    (hΩ : ∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w x y)
    (W : Bool → Bool → U (n + 1))
    (C : Bool → C(ChordInterval, R (n + 1) →L[ℝ] H (n + 1)))
    (hCi : ∀ b t, Injective (C b t))
    (hCPlane : ∀ b s, (C b (stripParameter s)).range = (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap)
    (hC : ∀ b d, C b (cap d) = stripMatrixRealFrame (W b d : Mat (n + 1))) :
    let md (d : Bool) := (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).map Complex.im
    let geom (d : Bool) := roundGraphHeightChordIntersectionDeterminant G φ X Y (g d)
    0 < (md false).det * (md true).det ↔ 0 < geom false * geom true := by
  classical
  choose p β M hp hβ hM hMsign using fun b ↦
    exists_roundGraphSpatial_boundaryFrameChange G φ u₀ T hCard e b (C b) (hCi b) (hCPlane b)
  let hform := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  let ω₁ (d : Bool) := hform.symplecticFormAt ((g d).val chordStart)
  let T₀ (d b : Bool) : R (n + 1) →ₗ[ℝ] Fibre :=
    (T.tangentFromModel (cap d, cap b)).toLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ (C b (cap d)).toLinearMap
  let DD (d b : Bool) : R (n + 1) →ₗ[ℝ] Fibre :=
    (mfderiv (B b).model Iₛ (F b) (p b (cap d))).toLinearMap ∘ₗ (β b (cap d)).equivFun.symm.toLinearMap
  let md (d : Bool) := (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).map Complex.im
  let geom (d : Bool) := roundGraphHeightChordIntersectionDeterminant G φ X Y (g d)
  have hT (d b : Bool) : T₀ d b = DD d b ∘ₗ (M b (cap d)).toLinearMap :=
    LinearMap.ext (hM b (cap d))
  let Ω₁ := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
  have hΩ₁ (x y : H (n + 1)) : (inner ℂ x y).im = Ω₁ x y := by
    rw [show Ω₁ x y = StripProductTransport.modelSymplecticForm w (e.symm x) (e.symm y) from
      SymplecticForm.transport_apply _ _ _ _, ← hΩ, e.apply_symm_apply, e.apply_symm_apply]
  have hPair (d : Bool) : md d = symplecticBoundaryPairingMatrix (ω₁ d) (T₀ d false) (T₀ d true) := by
    ext i j
    rw [show md d = _ from map_imaginary_stripUnitaryRelative_eq_symplecticPairing Ω₁ hΩ₁ (W false d) (W true d)]
    have hRead (b : Bool) (i : Fin (n + 1)) : C b (cap d) (Pi.single i 1) =
        stripUnitaryBoundaryColumn (W b d) i := by
      rw [hC b d, stripMatrixRealFrame_single]
    change StripProductTransport.modelSymplecticForm w (e.symm (stripUnitaryBoundaryColumn (W false d) i))
      (e.symm (stripUnitaryBoundaryColumn (W true d) j)) =
      (ω₁ d) (T₀ d false (Pi.single i 1)) (T₀ d true (Pi.single j 1))
    rw [← hRead false i, ← hRead true j]
    let x := e.symm (C false (cap d) (Pi.single i 1))
    let y := e.symm (C true (cap d) (Pi.single j 1))
    have he := roundGraphSpatialChordEnd_value G φ X Y pair hH input output u d
    have hf := stripProductTransport_tangentFromModel_const_end w T hCert d he chordFinish chordStart y
    let q := (cap d, chordStart)
    let a : Fibre := T.tangentFromModel q x
    let b : Fibre := T.tangentFromModel q y
    let c : Fibre := T.tangentFromModel (cap d, chordFinish) y
    let eval (p₁ : P) (x₁ x₂ : Fibre) := (σ).eval₂ p₁ x₁ x₂
    have hEval : (ω₁ d) (T₀ d false (Pi.single i 1)) (T₀ d true (Pi.single j 1)) =
        eval ((g d).val chordStart) a c :=
      hform.symplecticFormAt_apply ((g d).val chordStart) a c
    refine Eq.trans ?_ hEval.symm
    change StripProductTransport.modelSymplecticForm w x y = eval ((g d).val chordStart) a c
    calc
      _ = eval (w q) a b := (StripProductTransport.tangentFromModel_eval₂ w T q x y).symm
      _ = eval ((g d).val chordStart) a b := congrArg (fun p ↦ eval p a b) (he chordStart)
      _ = eval ((g d).val chordStart) a c := congrArg (eval ((g d).val chordStart) a) hf.symm
  have hPositive (d : Bool) : ∃ c > (0 : ℝ),
      (symplecticBoundaryPairingMatrix (ω₁ d) (DD d false) (DD d true)).det = c * geom d := by
    let a : (B false).carrier := roundGraphHeightChordLowerParam G φ X Y (g d)
    let b : (B true).carrier := roundGraphHeightChordUpperParam G φ X Y (g d)
    have ha : p false (cap d) = a := by
      apply (roundGraphUntwistedBraneEmbedding_lagrangian G φ X Y false).isEmbedding.injective
      rw [hp false (cap d), roundGraphUntwistedBraneEmbedding_false, roundGraphHeightChordLowerParam_image]
      exact roundGraphSpatialChordEnd_value G φ X Y pair hH input output u d chordStart
    have hb : p true (cap d) = b := by
      apply (roundGraphUntwistedBraneEmbedding_lagrangian G φ X Y true).isEmbedding.injective
      rw [hp true (cap d), roundGraphHeightChordUpperParam_untwisted_image]
      exact roundGraphSpatialChordEnd_value G φ X Y pair hH input output u d chordFinish
    let a₀ := graphBraneChordPositiveBasis G φ (V2.decoration X) a
    let b₀ := graphBraneChordPositiveBasis G φ (V2.decoration Y) b
    let a₁ : Basis (Fin (n + 1)) ℝ (TangentSpace (B false).model a) := β false (cap d)
    let b₁ : Basis (Fin (n + 1)) ℝ (TangentSpace (B true).model b) := β true (cap d)
    have hA : (a₀.reindex (finCongr hCard.symm)).orientation = a₁.orientation := by
      rw [Basis.orientation_reindex, graphBraneChordPositiveBasis_orientation]
      change _ = (β false (cap d)).orientation
      rw [hβ false, ha]
      rfl
    have hB : (b₀.reindex (finCongr hCard.symm)).orientation = b₁.orientation := by
      rw [Basis.orientation_reindex, graphBraneChordPositiveBasis_orientation]
      change _ = (β true (cap d)).orientation
      rw [hβ true, hb]
      rfl
    let A₀ := (mfderiv (B false).model Iₛ (F false) a).toLinearMap
    let A₁ := (mfderiv (B true).model Iₛ (F true) b).toLinearMap
    have hA₀ : DD d false = A₀ ∘ₗ a₁.equivFun.symm.toLinearMap := by
      change (mfderiv (B false).model Iₛ (F false) (p false (cap d))).toLinearMap ∘ₗ
        a₁.equivFun.symm.toLinearMap = _
      rw [ha]
    have hA₁ : DD d true = A₁ ∘ₗ b₁.equivFun.symm.toLinearMap := by
      change (mfderiv (B true).model Iₛ (F true) (p true (cap d))).toLinearMap ∘ₗ
        b₁.equivFun.symm.toLinearMap = _
      rw [hb]
    have hx₀ : A₀ ∘ₗ a₀.equivFun.symm.toLinearMap = roundGraphHeightChordLowerFrame G φ X Y (g d) := by
      apply LinearMap.ext
      intro x
      unfold A₀
      rw [roundGraphUntwistedBraneEmbedding_false]
      rfl
    have hx₁ : A₁ ∘ₗ b₀.equivFun.symm.toLinearMap = roundGraphHeightChordUpperFrame G φ X Y (g d) := by
      ext x
      rfl
    obtain ⟨c, hc, hh⟩ := exists_pos_mul_det_symplecticBoundaryPairingMatrix_of_orientedBases (ω₁ d)
      A₀ A₁ (finCongr hCard) a₀ b₀ a₁ b₁ hA hB
    rw [← hA₀, ← hA₁, hx₀, hx₁] at hh
    exact ⟨c, hc, hh⟩
  choose k hk hScale using hPositive
  let m (b d : Bool) := LinearMap.det (M b (cap d)).toLinearMap
  have hEnd (d : Bool) : (md d).det = m false d * (k d * geom d) * m true d := by
    rw [hPair, hT d false, hT d true, det_symplecticBoundaryPairingMatrix_comp, hScale d]
  let factor := (m false false * m false true) * (m true false * m true true) * (k false * k true)
  have hFactor : 0 < factor :=
    mul_pos (mul_pos (hMsign false) (hMsign true)) (mul_pos (hk false) (hk true))
  change 0 < (md false).det * (md true).det ↔ 0 < geom false * geom true
  rw [show (md false).det * (md true).det = factor * (geom false * geom true) by
    rw [hEnd false, hEnd true]
    dsimp only [factor]
    ring]
  exact mul_pos_iff_of_pos_left hFactor

end JainFirst.Floer.V4

