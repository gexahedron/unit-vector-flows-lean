module

public import JainFirst.Floer.V4.PairExistence.RoundGraphActualDerivativeIndexChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphCommonChordModels
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryDataInCharts
public import JainFirst.Floer.V4.PairExistence.RoundGraphCommonEndPlaneComparison
public import JainFirst.Native.StripAnalysis.StripEuclideanConjugateEndIndex
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Integer relative index of the actual native strip derivatives

The nonlinear sections, their actual Fréchet derivatives, and their geometric
moving-boundary domains are retained. The common chord charts identify the two
limiting plane pairs through the actual product-frame comparison. Freezing the
moving boundaries first then aligning their constant frames gives the complete
integer index difference as the degree of the actual relative boundary phase.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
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
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Pt" => ℝ × ℝ
local notation "edge" d:max => ite (d = true) chordFinish chordStart
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The full integer relative index of two actual native derivatives with the
same ordered chords. All section charts, transports, Euclidean coordinates,
freezing gauges, boundary frames, axial comparison, and the circle loop are
constructed. No Fredholm index or winding identification is an input. -/
theorem exists_roundGraphRelativePair_uniform_integerIndexDifference [Nonempty D] :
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
        (n : ℕ) (e f : Fibre ≃L[ℝ] H (n + 1))
        (A₀ A₁ : Pt → H (n + 1) →L[ℝ] H (n + 1))
        (F₀ F₁ : Bool → ℝ → U (n + 1)) (W₀ W₁ : Bool → Bool → U (n + 1))
        (C : ℝ → U (n + 1)) (K : Bool → U (n + 1)) (κ R N₀ N₁ : ℝ) (Γ : Path (1 : Circle) 1),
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
        0 < κ ∧ 0 < R ∧ 0 ≤ N₀ ∧ 0 ≤ N₁ ∧ ContDiff ℝ ∞ A₀ ∧ ContDiff ℝ ∞ A₁ ∧
        (∀ z, (A₀ z).IsInvertible) ∧ (∀ z, (A₁ z).IsInvertible) ∧
        (∀ z x, A₀ z (Complex.I • x) = Complex.I • A₀ z x) ∧
        (∀ z x, A₁ z (Complex.I • x) = Complex.I • A₁ z x) ∧
        (∀ z ∈ closedStrip, ‖A₀ z - 1‖ ≤ N₀ * Real.exp (-κ * |z.1|)) ∧
        (∀ z ∈ closedStrip, ‖A₁ z - 1‖ ≤ N₁ * Real.exp (-κ * |z.1|)) ∧
        (∀ (b : Bool) s, ‖A₀ (s, if b then 1 else 0) - 1‖ ≤ N₀ * Real.exp (-κ * |s|)) ∧
        (∀ (b : Bool) s, ‖A₁ (s, if b then 1 else 0) - 1‖ ≤ N₁ * Real.exp (-κ * |s|)) ∧
        (∀ b, ContDiff ℝ ∞ (fun s ↦ (F₀ b s : Mat (n + 1)))) ∧
        (∀ b, ContDiff ℝ ∞ (fun s ↦ (F₁ b s : Mat (n + 1)))) ∧
        (∀ b s, (F₀ b s : Mat (n + 1)).realImage =
          ((roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap).map
            (A₀ (s, if b then 1 else 0)).toLinearMap) ∧
        (∀ b s, (F₁ b s : Mat (n + 1)).realImage =
          ((roundGraphSpatialPlanes G φ v₀ S b s).map f.toLinearMap).map
            (A₁ (s, if b then 1 else 0)).toLinearMap) ∧
        (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₀ b s = W₀ b d) ∧
        (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₁ b s = W₁ b d) ∧
        ContDiff ℝ ∞ (fun s ↦ (C s : Mat (n + 1))) ∧
        (∀ (d : Bool) s, (if d then R ≤ s else s ≤ -R) → C s = K d) ∧
        (∀ b d, ((K d * W₀ b d : U (n + 1)) : Mat (n + 1)).realImage =
          (W₁ b d : Mat (n + 1)).realImage) ∧
        (∀ (d : Bool) s, (if d then R ≤ s else s ≤ -R) → ∀ x : Fibre,
          Matrix.UnitaryGroup.toLinearIsometryEquiv (C s) (e x) =
            f (StripProductTransport.modelComparison T S
              (edge d, stripTransportMidpoint) (edge d, stripTransportMidpoint) x)) ∧
        (∀ t, Γ t = stripPairSquaredDeterminant F₀ F₁ (stripFrameTime R t)) ∧
        (fderiv ℝ c₀.sectionMap 0).index - (fderiv ℝ c₁.sectionMap 0).index = Circle.degree Γ := by
  obtain ⟨ε₀, hε₀, hCharts⟩ := exists_roundGraphRelativePair_uniform_actualDerivativeIndexChart G φ
  obtain ⟨ε₁, hε₁, hCommon⟩ := exists_roundGraphRelativePair_uniform_commonChordModels G φ
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun pair hH hRound X Y input output u v δ hδ hδε ↦ ?_⟩
  intro u₀ v₀ w₀ w₁
  obtain ⟨T, c₀, hCert₀, hPlanes₀, hReal₀, hCore₀, hMap₀, hZero₀, hDiff₀, hFred₀, hIndex₀, hRoundFred₀⟩ :=
    hCharts pair hH hRound X Y input output u δ hδ (hδε.trans_le (min_le_left _ _))
  obtain ⟨S, c₁, hCert₁, hPlanes₁, hReal₁, hCore₁, hMap₁, hZero₁, hDiff₁, hFred₁, hIndex₁, hRoundFred₁⟩ :=
    hCharts pair hH hRound X Y input output v δ hδ (hδε.trans_le (min_le_left _ _))
  obtain ⟨γ, hγ, hModels⟩ := hCommon pair hH hRound
  let a : Bool → P := fun d ↦ (if d then input else output).val chordStart
  obtain ⟨ψ, c, haψ, ha₀, h₀, h₁, hc, hInv, hProfile⟩ := hModels X Y input output
  obtain ⟨haU, hProfileU⟩ := hProfile u
  obtain ⟨haV, hProfileV⟩ := hProfile v
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  let n := Fintype.card D - 1
  have hn : n + 1 = Fintype.card D := by
    have hPos := Fintype.card_pos (α := D)
    dsimp only [n]
    omega
  obtain ⟨e, hq₀, Q₀, hE, hEω, hQ₀, hσ₀, hComp₀, hLag₀, hQLag₀, hProj₀, _, _, hC₀⟩ :=
    exists_roundGraphSpatial_euclideanBoundaryData_in_charts G φ pair hH hRound X Y input output u T hCert₀
      hn ψ c a haU haψ ha₀ h₀ h₁ hc hκ hInv (fun d ↦ hProfileU d κ hκ hκγ)
  obtain ⟨f, hq₁, Q₁, hF, hFω, hQ₁, hσ₁, hComp₁, hLag₁, hQLag₁, hProj₁, hTrans₁, hInv₁, hC₁⟩ :=
    exists_roundGraphSpatial_euclideanBoundaryData_in_charts G φ pair hH hRound X Y input output v S hCert₁
      hn ψ c a haV haψ ha₀ h₀ h₁ hc hκ hInv (fun d ↦ hProfileV d κ hκ hκγ)
  have heJ (x : Fibre) : e (StripProductTransport.modelStructure (u := w₀) x) = Complex.I • e x :=
    (hE x).trans (AlmostComplexStructure.ofComplexModule_apply (e x))
  have hfJ (x : Fibre) : f (StripProductTransport.modelStructure (u := w₁) x) = Complex.I • f x :=
    (hF x).trans (AlmostComplexStructure.ofComplexModule_apply (f x))
  have hp (d : Bool) : w₀ (edge d, stripTransportMidpoint) = w₁ (edge d, stripTransportMidpoint) :=
    (haU d stripTransportMidpoint).trans (haV d stripTransportMidpoint).symm
  classical
  choose K hK hKPlane using fun d : Bool ↦
    exists_roundGraphSpatialLimitPlaneIn_unitaryComparison G φ u₀ v₀ T S e f heJ hfJ hEω hFω
      (ψ d) (hp d) (hq₀ d) (hq₁ d) (c d)
  have hKQ (d b : Bool) : (Q₀ d b).map
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv (K d)).toLinearEquiv.restrictScalars ℝ).toLinearMap = Q₁ d b := by
    rw [hQ₀, hQ₁]
    exact hKPlane d b
  let P₀ (b : Bool) (s : ℝ) := (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
  let P₁ (b : Bool) (s : ℝ) := (roundGraphSpatialPlanes G φ v₀ S b s).map f.toLinearMap
  let Ω₀ := (StripProductTransport.modelSymplecticForm w₀).transport e.toLinearEquiv
  let Ω₁ := (StripProductTransport.modelSymplecticForm w₁).transport f.toLinearEquiv
  have hFibre₀ := stripConstantPrincipal_properties_of_constantFibreEquiv e
    (StripProductTransport.modelStructure (u := w₀)) (stripEuclideanPrincipal (n + 1)) hE δ
    (roundGraphSpatialPlanes G φ u₀ T) 4
  have hFibre₁ := stripConstantPrincipal_properties_of_constantFibreEquiv f
    (StripProductTransport.modelStructure (u := w₁)) (stripEuclideanPrincipal (n + 1)) hF δ
    (roundGraphSpatialPlanes G φ v₀ S) 4
  obtain ⟨A₀, A₁, F₀, F₁, W₀, W₁, C, R, N₀, N₁, Γ,
      hR, hN₀, hN₁, hA₀, hA₁, hIA₀, hIA₁, hAJ₀, hAJ₁, hUniform₀, hUniform₁, hNear₀, hNear₁,
      hFs₀, hFs₁, hFP₀, hFP₁, hW₀, hW₁, hTail₀, hTail₁, hCs, hCTail, hΓ, hIndex⟩ :=
    exists_index_difference_stripEuclidean_of_unitary_endComparison Ω₀ Ω₁ hσ₀ hσ₁ hComp₀ hComp₁
      P₀ P₁ Q₀ Q₁ hLag₀ hLag₁ hQLag₀ hQLag₁ hProj₀ hProj₁ hTrans₁ hκ hκ hC₀ hC₁ K hKQ
      hδ.le (hδε.trans_le (min_le_right _ _)) hInv₁ (hFibre₀.1.mp hRoundFred₀) (hFibre₁.1.mp hRoundFred₁)
  have hEndPlane (b d : Bool) :
      ((K d * W₀ b d : U (n + 1)) : Mat (n + 1)).realImage = (W₁ b d : Mat (n + 1)).realImage := by
    rw [realImage_unitary_mul, hW₀, hW₁]
    exact hKQ d b
  refine ⟨T, S, c₀, c₁, n, e, f, A₀, A₁, F₀, F₁, W₀, W₁, C, K, κ, R, N₀, N₁, Γ,
    hCert₀, hCert₁, hPlanes₀, hPlanes₁, hReal₀, hReal₁, hCore₀, hCore₁, hMap₀, hMap₁,
    hZero₀, hZero₁, hDiff₀, hDiff₁, hFred₀, hFred₁, hn, heJ, hfJ, hEω, hFω,
    hκ, hR, hN₀, hN₁, hA₀, hA₁, hIA₀, hIA₁, hAJ₀, hAJ₁, hUniform₀, hUniform₁, hNear₀, hNear₁,
    hFs₀, hFs₁, hFP₀, hFP₁, hTail₀, hTail₁, hCs, hCTail, hEndPlane, ?_, hΓ, ?_⟩
  · intro d s hs x
    rw [hCTail d s hs]
    exact hK d x
  · rw [hIndex₀, hIndex₁, ← hFibre₀.2.1, ← hFibre₁.2.1]
    exact hIndex

end JainFirst.Floer.V4
