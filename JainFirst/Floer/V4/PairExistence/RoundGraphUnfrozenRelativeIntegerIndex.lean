module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeIntegerIndex
public import JainFirst.Native.StripAnalysis.StripUnfrozenBoundaryWinding
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Actual native relative index in unfrozen boundary frames

Undoing the actual complex freezing gauges changes no winding. The remaining
axial unitary comparison aligns the two compactified native frames at the
common chords and cancels exactly from the scalar relative phase. The result
computes the actual section derivatives using frames of the original tangent
boundary planes in these aligned coordinates.
-/

public noncomputable section

open Complex Function Manifold Matrix Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 2200

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "edge" d:max => ite (d = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The actual native derivative index difference equals the winding of the
original unfrozen tangent boundary planes in common-end coordinates. The
extending complex boundary frames and the literal closed relative loop are
constructed from the strips, rather than supplied as index hypotheses. -/
theorem exists_roundGraphRelativePair_uniform_unfrozenIntegerIndexDifference [Nonempty D] :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u v : Strip (pair X Y) input output) (δ : ℝ), 0 < δ → δ < ε →
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let v₀ := HeightGraphStripMap.ofStrip G X Y v
      let w₀ := heightGraphStripStraightenedMap G X Y φ u₀
      let w₁ := heightGraphStripStraightenedMap G X Y φ v₀
      ∃ (T : StripProductTransport w₀) (S : StripProductTransport w₁)
        (c₀ c₁ : StripSectionChart (pair X Y) input output 4 δ)
        (n : ℕ) (e f : Fibre ≃L[ℝ] H (n + 1)) (C : C(unitInterval, U (n + 1)))
        (E₀ E₁ : Bool → unitInterval → H (n + 1) ≃L[ℂ] H (n + 1)) (Γ : Path (1 : Circle) 1),
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w₀ d) (T.coords d).matrix) ∧
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w₁ d) (S.coords d).matrix) ∧
        c₀.planes = roundGraphSpatialPlanes G φ u₀ T ∧
        c₁.planes = roundGraphSpatialPlanes G φ v₀ S ∧
        c₀.SectionRealized (pair X Y) input output (B X) (B Y) ∧
        c₁.SectionRealized (pair X Y) input output (B X) (B Y) ∧
        0 ∈ c₀.core ∧ 0 ∈ c₁.core ∧ c₀.map 0 = u.map ∧ c₁.map 0 = v.map ∧
        c₀.sectionMap 0 = 0 ∧ c₁.sectionMap 0 = 0 ∧
        DifferentiableAt ℝ c₀.sectionMap 0 ∧ DifferentiableAt ℝ c₁.sectionMap 0 ∧
        (fderiv ℝ c₀.sectionMap 0).IsFredholm ∧ (fderiv ℝ c₁.sectionMap 0).IsFredholm ∧
        n + 1 = Fintype.card D ∧
        (∀ x, e (StripProductTransport.modelStructure (u := w₀) x) = Complex.I • e x) ∧
        (∀ x, f (StripProductTransport.modelStructure (u := w₁) x) = Complex.I • f x) ∧
        (∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm w₀ x y) ∧
        (∀ x y, (inner ℂ (f x) (f y)).im = StripProductTransport.modelSymplecticForm w₁ x y) ∧
        (∀ d x, Matrix.UnitaryGroup.toLinearIsometryEquiv (C (edge d)) (e x) =
          f (StripProductTransport.modelComparison T S
            (edge d, stripTransportMidpoint) (edge d, stripTransportMidpoint) x)) ∧
        (∀ b, Continuous fun t ↦ (E₀ b t : H (n + 1) →L[ℂ] H (n + 1))) ∧
        (∀ b, Continuous fun t ↦ (E₁ b t : H (n + 1) →L[ℂ] H (n + 1))) ∧
        (∀ b s, (realSubspace (Fin (n + 1))).map
          ((E₀ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          ((roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap).map
            ((stripUnitaryComplexFrame (C (stripParameter s))).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
        (∀ b s, (realSubspace (Fin (n + 1))).map
          ((E₁ b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          (roundGraphSpatialPlanes G φ v₀ S b s).map f.toLinearMap) ∧
        (∀ b, (realSubspace (Fin (n + 1))).map
          ((E₀ b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          (realSubspace (Fin (n + 1))).map ((E₁ b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
        (∀ b, (realSubspace (Fin (n + 1))).map
          ((E₀ b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
          (realSubspace (Fin (n + 1))).map ((E₁ b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
        (∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) ∧
        (fderiv ℝ c₀.sectionMap 0).index - (fderiv ℝ c₁.sectionMap 0).index = Circle.degree Γ := by
  obtain ⟨ε, hε, hNative⟩ := exists_roundGraphRelativePair_uniform_integerIndexDifference G φ
  refine ⟨ε, hε, fun pair hH hRound X Y input output u v δ hδ hδε ↦ ?_⟩
  intro u₀ v₀ w₀ w₁
  obtain ⟨T, S, c₀, c₁, n, e, f, A₀, A₁, F₀, F₁, W₀, W₁, C, K, κ, R, N₀, N₁, γ,
      hCert₀, hCert₁, hPlanes₀, hPlanes₁, hReal₀, hReal₁, hCore₀, hCore₁, hMap₀, hMap₁,
      hZero₀, hZero₁, hDiff₀, hDiff₁, hFred₀, hFred₁, hn, heJ, hfJ, heω, hfω,
      hκ, _, _, _, hA₀, hA₁, hIA₀, hIA₁, hAJ₀, hAJ₁, hUniform₀, hUniform₁, _, _,
      hFs₀, hFs₁, hFP₀, hFP₁, hTail₀, hTail₁, hCs, hCTail, hEnd, hCnative, hγ, hIndex⟩ :=
    hNative pair hH hRound X Y input output u v δ hδ hδε
  let P₀ (b : Bool) (s : ℝ) := (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
  let P₁ (b : Bool) (s : ℝ) := (roundGraphSpatialPlanes G φ v₀ S b s).map f.toLinearMap
  obtain ⟨E₀, E₁, Γ, hE₀, hE₁, hEP₀, hEP₁, hEL₀, hER₀, hEL₁, hER₁, hΓ, hDegree⟩ :=
    exists_unfrozen_stripRelativeLoop P₀ P₁ A₀ A₁ hA₀.continuous hA₁.continuous hIA₀ hIA₁ hAJ₀ hAJ₁
      hκ hκ hUniform₀ hUniform₁ F₀ F₁
      (fun b ↦ continuous_induced_rng.2 (hFs₀ b).continuous)
      (fun b ↦ continuous_induced_rng.2 (hFs₁ b).continuous) hFP₀ hFP₁ W₀ W₁ R hTail₀ hTail₁ γ hγ
  obtain ⟨Cbar, _, hCL, hCR⟩ := exists_stripPlateauCompactification C
    (continuous_induced_rng.2 hCs.continuous) (K false) (K true) R (hCTail false) (hCTail true)
  have hC0 : Cbar (0 : unitInterval) = K false := hCL
  have hC1 : Cbar (1 : unitInterval) = K true := hCR
  let E (b : Bool) (t : unitInterval) := (E₀ b t).trans (stripUnitaryComplexFrame (Cbar t))
  have hEc (b : Bool) : Continuous fun t ↦ (E b t : H (n + 1) →L[ℂ] H (n + 1)) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv.comp Cbar.continuous).clm_comp (hE₀ b)
  have hEPL (b : Bool) : (realSubspace (Fin (n + 1))).map
      ((E b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (realSubspace (Fin (n + 1))).map ((E₁ b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    change (realSubspace (Fin (n + 1))).map
      (((E₀ b 0).trans (stripUnitaryComplexFrame (Cbar 0))).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
    rw [complexFramePlane_trans, hEL₀, hEL₁, realSubspace_map_stripUnitaryComplexFrame,
      realSubspace_map_stripUnitaryComplexFrame, hC0]
    exact (realImage_unitary_mul (K false) (W₀ b false)).symm.trans (hEnd b false)
  have hEPR (b : Bool) : (realSubspace (Fin (n + 1))).map
      ((E b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      (realSubspace (Fin (n + 1))).map ((E₁ b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) := by
    change (realSubspace (Fin (n + 1))).map
      (((E₀ b 1).trans (stripUnitaryComplexFrame (Cbar 1))).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
    rw [complexFramePlane_trans, hER₀, hER₁, realSubspace_map_stripUnitaryComplexFrame,
      realSubspace_map_stripUnitaryComplexFrame, hC1]
    exact (realImage_unitary_mul (K true) (W₀ b true)).symm.trans (hEnd b true)
  refine ⟨T, S, c₀, c₁, n, e, f, Cbar, E, E₁, Γ,
    hCert₀, hCert₁, hPlanes₀, hPlanes₁, hReal₀, hReal₁, hCore₀, hCore₁, hMap₀, hMap₁,
    hZero₀, hZero₁, hDiff₀, hDiff₁, hFred₀, hFred₁, hn, heJ, hfJ, heω, hfω,
    ?_, hEc, hE₁, ?_, hEP₁, hEPL, hEPR, ?_, hIndex.trans hDegree⟩
  · intro d x
    cases d
    · change Matrix.UnitaryGroup.toLinearIsometryEquiv (Cbar chordStart) (e x) = _
      rw [hCL]
      have h := hCnative false (-R) le_rfl x
      rw [hCTail false (-R) le_rfl] at h
      exact h
    · change Matrix.UnitaryGroup.toLinearIsometryEquiv (Cbar chordFinish) (e x) = _
      rw [hCR]
      have h := hCnative true R le_rfl x
      rw [hCTail true R le_rfl] at h
      exact h
  · intro b s
    rw [show E b (stripParameter s) = (E₀ b (stripParameter s)).trans
      (stripUnitaryComplexFrame (Cbar (stripParameter s))) from rfl, complexFramePlane_trans, hEP₀]
  · intro t
    exact (hΓ t).trans
      (congrFun (relativeComplexFramePhase_left_axialFrame E₀ E₁
        (fun t ↦ stripUnitaryComplexFrame (Cbar t))) t).symm

end JainFirst.Floer.V4
