module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryData
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialBoundaryData
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex

/-! The physical graph strip's round-principal native index is computed from the actual two boundary ends. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "L" X:max => V2.decoratedLabels G X
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "Pt" => (ℝ × ℝ)
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "tail" d:max => ((ite (d = true) (atTop : Filter ℝ) atBot))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] JainFirst.Native.StripAnalysis.complexEuclideanRealInnerProduct

/-- The common signed end inverse interval suffices for the actual boundary index
on the identical native weighted carrier. The determinant signs use the actual
oriented end frames of the moving Lagrangian pair. -/
theorem exists_roundGraphRelativePair_uniform_spatialBoundaryIndex [Nonempty (Dart E)] :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair) (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∀ (T : StripProductTransport w)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix)
        (δ : ℝ), 0 ≤ δ → δ < ε →
        let P' := roundGraphSpatialPlanes G φ u₀ T
        let J := StripProductTransport.modelStructure (u := w)
        let D' := stripConstantPrincipal J δ P' 4
        D'.IsFredholm →
        ∃ (n : ℕ) (e : Fibre ≃L[ℝ] H (n + 1))
          (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
          (c : Bool → StripTransverseModel Fibre) (C : Bool → (Fibre ≃L[ℝ] H (n + 1)))
          (A : Pt → H (n + 1) →L[ℝ] H (n + 1))
          (U₁ : Bool → ℝ → U (n + 1)) (W : Bool → Bool → U (n + 1)) (R N κ : ℝ),
          n + 1 = Fintype.card D ∧
          (∀ x, e (J x) = stripEuclideanPrincipal (n + 1) (e x)) ∧
          (∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w x y) ∧
          (∀ d b, Q d b = ((c d).planes b 0).map (C d).toLinearMap) ∧
          0 < R ∧ 0 ≤ N ∧ 0 < κ ∧ ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
          (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-κ * |s|)) ∧
          (∀ b, ContDiff ℝ ∞ (fun s ↦ (U₁ b s : Mat (n + 1)))) ∧
          (∀ b s, (U₁ b s : Mat (n + 1)).realImage =
            ((P' b s).map e.toLinearMap).map (A (s, if b then 1 else 0)).toLinearMap) ∧
          (∀ b d, (W b d : Mat (n + 1)).realImage = Q d b) ∧
          (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → U₁ b s = W b d) ∧
          (∃ (q : Bool → Fin (n + 1) → ℝ) (m k : Fin (n + 1) → ℤ),
            D'.index = ∑ i, (⌊-(q false i + m i * (2 * Real.pi)) / Real.pi⌋ -
              ⌊-(q true i + k i * (2 * Real.pi)) / Real.pi⌋)) ∧
          (Even D'.index ↔
            0 < ((((W false false)⁻¹ * W true false : U (n + 1)) : Mat (n + 1)).map Complex.im).det *
                ((((W false true)⁻¹ * W true true : U (n + 1)) : Mat (n + 1)).map Complex.im).det) := by
  obtain ⟨ε, hε, hData⟩ := exists_roundGraphRelativePair_uniform_spatialBoundaryData_euclidean G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u ↦ ?_⟩
  intro u₀ w T hCert δ hδ hδε P' J D' hFred
  obtain ⟨n, e, Q, c, C, κ, hCard, hE, hEΩ, hQ, hκ, hσ₁, hC₁, hLag, hQLag, hProj, hTrans, hInv, hC1⟩ :=
    hData pair hH hRound X Y input output u T hCert
  let J₁ := stripEuclideanPrincipal (n + 1)
  let Ω₁ := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
  let P₁ := fun b s ↦ (P' b s).map e.toLinearMap
  have hF := stripConstantPrincipal_properties_of_constantFibreEquiv e J J₁ hE δ P' 4
  obtain ⟨A, U₁, W, R, N, hR, hN, hA, hIA, hNear, hU₁, hUP, hWQ, hUW, hIndex, hParity⟩ :=
    exists_index_stripEuclidean_of_movingBoundary Ω₁ hσ₁ hC₁ P₁ Q hLag hQLag hProj hTrans
      hκ hC1 hδ hδε hInv (hF.1.mp hFred)
  rw [hF.2.1] at hIndex hParity
  exact ⟨n, e, Q, c, C, A, U₁, W, R, N, κ, hCard, hE, hEΩ, hQ, hR, hN, hκ, hA, hIA, hNear,
    hU₁, hUP, hWQ, hUW, hIndex, hParity⟩

end JainFirst.Floer.V4

