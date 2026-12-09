module

public import JainFirst.Unconditional.Polygon.Index.StripCappingModel
public import JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripMatrixGaugeIndex
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
import JainFirst.Unconditional.Polygon.Centre.SelectedEndModels

/-! The exact index of the rounded strip body after adjoining its two caps. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Metric Module Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator RealInnerProductSpace Topology

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 NativeInterface NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice Native.StripAnalysis
  Native.Slice.Block Analysis Caps Caps.Degree DiscSobolev
open AffineEndRadiiCaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 1800
set_option autoImplicit false

local notation "Vec" n:max => (Fin n → ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "J" n:max => (AlmostComplexStructure.ofComplexModule (Vec n))
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "JH" n:max => (AlmostComplexStructure.ofComplexModule (H n))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] JainFirst.Native.StripAnalysis.complexEuclideanRealInnerProduct

/-- The boundary loop used in exact strip excision, with the original physical
strip readout along the two sides and the common chord cap on each end. -/
structure StripCappingData {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
    {input output : HamiltonianChord (selectedPair G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    {m : ℕ} {d : Domain m} {hm : 1 ≤ m}
    (u : Strip (selectedPair G φ X Y) input output)
    (ref : ∀ b : Bool, ChordCapModel G φ X Y (selectedPair G φ X Y) (if b then input else output))
    (R₀ : AffineEndRadii d hm) where
  transport : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))
  certified : ∀ i, SphereStripCertifiedTails
    (stripSphereCoordinate (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) i)
    (transport.coords i).matrix
  euclidean : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (EuclideanSpace ℂ (Fin (Fintype.card (Dart E))))
  principal_intertwines : ∀ v, euclidean (StripProductTransport.modelStructure
    (u := heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) v) =
      stripEuclideanPrincipal (Fintype.card (Dart E)) (euclidean v)
  correction : ℝ × ℝ → EuclideanSpace ℂ (Fin (Fintype.card (Dart E)))
    →L[ℝ] EuclideanSpace ℂ (Fin (Fintype.card (Dart E)))
  correction_smooth : ContDiff ℝ ∞ correction
  correction_complex : ∀ z v,
    correction z ((AlmostComplexStructure.ofComplexModule
      (EuclideanSpace ℂ (Fin (Fintype.card (Dart E))))) v) =
      (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ (Fin (Fintype.card (Dart E)))))
        (correction z v)
  correction_small : ∀ (b : Bool) s, ‖correction (s, if b then 1 else 0) - 1‖ ≤ 1 / 2
  correction_decay : ∃ κ > (0 : ℝ), ∃ N ≥ (0 : ℝ), ∀ (b : Bool) s,
    ‖correction (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-κ * |s|)
  rate : ℝ
  rate_pos : 1 ≤ rate
  form : SymplecticForm (Fin (Fintype.card (Dart E)) → ℂ)
  compatible : form.Compatible (AlmostComplexStructure.ofComplexModule (Fin (Fintype.card (Dart E)) → ℂ))
  endPlane : Bool → Bool → Submodule ℝ (Fin (Fintype.card (Dart E)) → ℂ)
  sidePath : ∀ b : Bool, CapPath form (AlmostComplexStructure.ofComplexModule (Fin (Fintype.card (Dart E)) → ℂ))
    (endPlane false b) (endPlane true b)
  chordPath : ∀ b : Bool, CapPath form (AlmostComplexStructure.ofComplexModule (Fin (Fintype.card (Dart E)) → ℂ))
    (endPlane b false) (endPlane b true)
  sidePath_plane : ∀ (b : Bool) s, (sidePath b).plane s =
    (((roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) transport b (rate * s)).map
      euclidean.toLinearMap).map
      (correction (rate * s, if b then 1 else 0)).toLinearMap).map
        (stripEuclideanProductEquiv (Fintype.card (Dart E))).toLinearMap
  endPoint : ∀ (b : Bool) t,
    heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
        (if b then chordFinish else chordStart, t) =
      (if b then input else output).val chordStart
  chordPath_plane : ∀ (b : Bool) x,
    let q := ((if b then chordFinish else chordStart), stripTransportMidpoint)
    let frame := (roundGraphRotationChartEquiv G φ (HeightGraphStripMap.ofStrip G X Y u) transport (ref b).chart q
      ((endPoint b stripTransportMidpoint).symm ▸ (ref b).mem_source)).symm.trans
        (euclidean.trans (stripEuclideanProductEquiv (Fintype.card (Dart E))))
    (chordPath b).plane x = ((ref b).graphCap.plane x).map frame.toLinearMap
  loop : TotallyRealLoop (Fin (Fintype.card (Dart E)) → ℂ)
  loop_plane : ∀ z : Circle, circlePlanes loop z =
    gzPlanes R₀ (chordPath true) (capPathReverse (chordPath false)) (sidePath false) (sidePath true) 3 3 z

/-- Excision computes the index on the supplied geometric spatial chart, so
its index can be used on the same operator when a translation slice is available. -/
theorem exists_spatialLinearization_index_eq_cappedMaslov
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
    {input output : HamiltonianChord (selectedPair G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    {m : ℕ} {d : Domain m} {hm : 1 ≤ m}
    (u : Strip (selectedPair G φ X Y) input output)
    (ref : ∀ b : Bool, ChordCapModel G φ X Y (selectedPair G φ X Y) (if b then input else output))
    (R₀ : AffineEndRadii d hm)
    (T : StripProductTransport
      (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate
        (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) i)
      (T.coords i).matrix)
    (bg : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ z ∈ closedStrip, bg z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) (selectedWeight G φ)
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (U₀ : Set (RoundGraphSpatialJetFeatures E)) (hU₀ : IsOpen U₀)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (selectedPair G φ X Y).complexStructure) (U₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
      (selectedPair G φ X Y).complexStructure) (U₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius))
    (hBg : bg ∈ boundedCompositionDomain U₀)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) :
    let D := S.spatialLinearization bg U₀ hU₀ _ _ hG hF
    ∃ C : StripCappingData G φ u ref R₀,
      D.IsFredholm ∧ D.index = C.loop.maslovIndex + (ref false).index - (ref true).index ∧
      (D.index : ZMod 2) =
        roundGraphRelativeChordGeometricDegree G φ X Y (selectedPair G φ X Y)
          (selectedPair_hamiltonian G φ X Y) input -
        roundGraphRelativeChordGeometricDegree G φ X Y (selectedPair G φ X Y)
          (selectedPair_hamiltonian G φ X Y) output := by
  let pair := selectedPair G φ
  let pair₀ := roundGraphHeightPairData G φ
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let w := heightGraphStripStraightenedMap G X Y φ u₀
  let δ := selectedWeight G φ
  let rankₛ := Fintype.card (Dart E)
  let edge (b : Bool) := if b then chordFinish else chordStart
  have hH := selectedPair_hamiltonian G φ
  have hRound := selectedPair_roundNeighborhoods G φ
  have hδ := selectedWeight_pos G φ
  have hW := selectedWeight_heightWeightFacts G φ
  obtain ⟨hFD₁, hIndex, hRoundFred⟩ := Orbit.spatialLinearization_index_eq_round G φ hδ hW
    pair hH hRound X Y input output u T hCert bg hJet S U₀ hU₀ hG hF hBg hTube hMap
  obtain ⟨e, ψ, hψ, c, κ, hEnd, hE, hΩ, hM, hZero, hLower, hUpper, hCentre, hC, hLag, hQLag,
    hProj, hTrans, hInv, hκ, hAsymptotic⟩ :=
    exists_roundGraphStrip_endProjectors G φ hW pair hH hRound X Y input output u T hCert
  let Jh := JH rankₛ
  let Jv := J rankₛ
  let Ω := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
  let P := fun b s ↦ (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
  let C := fun d ↦ (roundGraphRotationChartEquiv G φ u₀ T (ψ d) (edge d, stripTransportMidpoint)
    ((hEnd d stripTransportMidpoint).symm ▸ hψ d)).symm.trans e
  let Q := fun d b ↦ ((c d).planes b 0).map (C d).toLinearMap
  have hIndexP := stripConstantPrincipal_properties_of_constantFibreEquiv e
    (StripProductTransport.modelStructure (u := w)) (stripEuclideanPrincipal rankₛ) hE δ
    (roundGraphSpatialPlanes G φ u₀ T) 4
  obtain ⟨A, U₁, W, R, hR, hA, hAC, hSmall, hNear, hU₁, hUP, hWQ, hTail, hUΩ, hBodyF, hBodyI⟩ :=
    exists_strip_boundaryPlateau_with_index Ω hΩ hM P Q hLag hQLag hProj hκ hAsymptotic hδ.le
      (hIndexP.1.mp hRoundFred)
  let eP := stripEuclideanProductEquiv rankₛ
  let Ωv := Ω.transport eP.toLinearEquiv
  let Qv := fun d b ↦ stripUnitaryPairPlanes (fun b _ ↦ W b d) b 0
  have hEV (v : H rankₛ) : eP (capJ Jh v) = capJ Jv (eP v) := by
    have h := stripEuclideanProductEquiv_intertwines rankₛ v
    change eP (capJ Jh v) = scalarStripDiagonalPrincipal (eP v) at h
    rw [h, scalarStripDiagonalPrincipal_apply]
    exact (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hJv : Jh.transport eP.toLinearEquiv = Jv := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    apply ContinuousLinearMap.ext
    intro x
    change (Jh.transport eP.toLinearEquiv) x = Jv x
    rw [AlmostComplexStructure.transport_apply]
    change eP (capJ Jh (eP.symm x)) = capJ Jv x
    rw [hEV, eP.apply_symm_apply]
  have hΩv : Ωv.Compatible Jv := by
    rw [← hJv]
    exact hΩ.transport eP.toLinearEquiv
  have hQmap (d b : Bool) : (Q d b).map eP.toLinearMap = Qv d b := by
    rw [← hWQ b d]
    exact stripEuclideanProductEquiv_map_realImage (W b d : Mat rankₛ)
  have hQLagV (d b : Bool) : Ωv.IsLagrangian (Qv d b) :=
    hQmap d b ▸ (hQLag d b).map_transport
  have hTransV (d : Bool) : Disjoint (Qv d false) (Qv d true) := by
    rw [← hQmap d false, ← hQmap d true]
    exact Submodule.disjoint_map eP.injective (hTrans d)
  have hInvV (d : Bool) : (pairOperator Jv (Qv d false) (Qv d true) δ).IsInvertible := by
    have h := (stripConstantPrincipal_properties_of_constantFibreEquiv eP
      (capJ Jh) (capJ Jv) hEV δ (fun b _ ↦ if b then Q d true else Q d false) 4).2.2.mp (hInv d)
    have hEq : (fun (b : Bool) (_ : ℝ) ↦ (if b then Q d true else Q d false).map eP.toLinearMap) =
        (fun (b : Bool) (_ : ℝ) ↦ if b then Qv d true else Qv d false) := by
      funext b s
      cases b
      · exact hQmap d false
      · exact hQmap d true
    rwa [hEq] at h
  have hLagV (b : Bool) (s : ℝ) : Ωv.IsLagrangian (stripUnitaryPairPlanes U₁ b s) := by
    have h := (hUΩ b s).map_transport (e := eP.toLinearEquiv)
    rw [stripEuclideanProductEquiv_map_realImage] at h
    exact h
  let Γ (d : Bool) := graphCapPath hΩv (hQLagV d false) (hQLagV d true) (hTransV d)
  let endCoord (d : Bool) := (roundGraphRotationChartEquiv G φ u₀ T (ref d).chart
    (edge d, stripTransportMidpoint) ((hEnd d stripTransportMidpoint).symm ▸ (ref d).mem_source)).symm.trans
      (e.trans eP)
  have hEndCoord (d : Bool) :
      (∀ v, endCoord d (capJ (ref d).model.complexStructure v) = capJ Jv (endCoord d v)) ∧
      (∀ b, ((ref d).model.planes b 0).map (endCoord d).toLinearMap = Qv d b) := by
    let p₀ := (if d then input else output).val chordStart
    let F := (partialChartFrame (ref d).chart p₀ (ref d).mem_source).symm.trans
      (partialChartFrame (ψ d) p₀ (hψ d))
    have hUpper' : (ψ d).toOpenPartialHomeomorph.IsImage
        (chordFlow (pair X Y) 0 1 ⁻¹' (V2.decoratedLabels G Y)) (c d).upperPlane := by
      rw [funext (Centre.chordFlow_congr_hamiltonian' (pair X Y) (pair₀ X Y) (hH X Y) 0 1)]
      exact hUpper d
    have hJ₀ : (potentialProductStructure (Dart E)).chartPushforward (ref d).chart.toOpenPartialHomeomorph ((ref d).chart p₀) =
        (ref d).model.principal 0 := by
      rw [(ref d).centred, (ref d).principal]
    have hJ₁ : (potentialProductStructure (Dart E)).chartPushforward (ψ d).toOpenPartialHomeomorph ((ψ d) p₀) = (c d).principal 0 := by
      rw [hZero d, hCentre d]
    obtain ⟨hFJ, hF₀, hF₁⟩ := chordEndChartEquiv_spec G φ X Y
      (pair X Y) (hH X Y) (if d then input else output)
      (ref d).chart (ψ d) (ref d).mem_source (hψ d) (ref d).model (c d)
      (ref d).lower (hLower d) (ref d).upper hUpper' hJ₀ hJ₁
    let q := (edge d, stripTransportMidpoint)
    have hP₀ : w q = p₀ := hEnd d _
    have hAr :
        (partialChartFrame (ref d).chart (w q) (hP₀.symm ▸ (ref d).mem_source) :
          (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) =
        partialChartFrame (ref d).chart p₀ (ref d).mem_source :=
      SpatialStripTube.partialChartFrame_eq_of_point_eq _ _ _ hP₀
    have hAc :
        (partialChartFrame (ψ d) (w q) (hP₀.symm ▸ hψ d) :
          (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) =
        partialChartFrame (ψ d) p₀ (hψ d) :=
      SpatialStripTube.partialChartFrame_eq_of_point_eq _ _ _ hP₀
    have hCoord : endCoord d = F.trans ((C d).trans eP) := by
      apply ContinuousLinearEquiv.ext
      funext v
      change eP (e ((T.tangentFromModel q).symm
        ((partialChartFrame (ref d).chart (w q) (hP₀.symm ▸ (ref d).mem_source)).symm v))) =
        eP (e ((T.tangentFromModel q).symm
          ((partialChartFrame (ψ d) (w q) (hP₀.symm ▸ hψ d)).symm (F v))))
      rw [hAr, hAc]
      let z := (partialChartFrame (ref d).chart p₀ (ref d).mem_source).symm v
      let f := partialChartFrame (ψ d) p₀ (hψ d)
      change eP (e ((T.tangentFromModel q).symm z)) =
        eP (e ((T.tangentFromModel q).symm (f.symm (f z))))
      exact congrArg (fun x ↦ eP (e ((T.tangentFromModel q).symm x)))
        (f.symm_apply_apply z).symm
    have hFPlane (b : Bool) :
        ((ref d).model.planes b 0).map F.toLinearMap = (c d).planes b 0 := by
      cases b
      · exact hF₀
      · exact hF₁
    change ∀ v, F ((ref d).model.principal 0 v) = (c d).principal 0 (F v) at hFJ
    change ∀ d v, C d ((c d).principal 0 v) = capJ Jh (C d v) at hC
    rw [hCoord]
    constructor
    · intro v
      change eP (C d (F ((ref d).model.principal 0 v))) =
        capJ Jv (eP (C d (F v)))
      rw [hFJ, hC, hEV]
    · intro b
      have hCompose : (F.trans ((C d).trans eP)).toLinearMap =
          eP.toLinearMap ∘ₗ ((C d).toLinearMap ∘ₗ F.toLinearMap) := rfl
      rw [hCompose, Submodule.map_comp, Submodule.map_comp, hFPlane, ← hQmap]
  have hΓ (d : Bool) (x : ℝ) :
      (Γ d).plane x = ((ref d).graphCap.plane x).map (endCoord d).toLinearMap :=
    (graphCapPath_plane_map (ref d).model.compatible (ref d).model.lowerLagrangian
      (ref d).model.upperLagrangian (ref d).model.transverse hΩv (hQLagV d false)
      (hQLagV d true) (hTransV d) (endCoord d) (hEndCoord d).1
      ((hEndCoord d).2 false) ((hEndCoord d).2 true) x).symm
  obtain ⟨r, σ₀, σ₁, Λl, hr, hσ, hLoop, hCapIndex⟩ :=
    stripConstantPrincipal_index_eq_cappedMaslov R₀ Ωv hΩv U₁ hU₁ W le_rfl le_rfl hTail hLagV hδ.le
      hBodyF hTransV hInvV (Γ true) (capPathReverse (Γ false))
  have hΓIndex (b : Bool) : (inCap R₀ (Γ b) (firstInput hm) 3 δ).index = (ref b).index := by
    have h := (inputCap_fibre_transport R₀ (ref b).graphCap (Γ b) (endCoord b)
      (hEndCoord b).1 (hΓ b) (firstInput hm) 3 δ).2
    exact h.symm.trans ((ref b).inCap_index_eq R₀ (firstInput hm) le_rfl)
  have hDim : finrank ℝ (Vec rankₛ) = 2 * rankₛ := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, Nat.mul_comm]
  have hComplement := inCap_add_outCap_index_reverse R₀ hΩv hDim
    (ContinuousLinearEquiv.refl ℝ (Vec rankₛ)) (fun v ↦ AlmostComplexStructure.ofComplexModule_apply v)
    (hQLagV false false) (hQLagV false true) (hTransV false) (Γ false)
    le_rfl le_rfl hδ.le (hInvV false)
  rw [hΓIndex true, hBodyI, hIndexP.2.1, ← hIndex] at hCapIndex
  rw [hΓIndex false] at hComplement
  let σ : ∀ b : Bool, CapPath Ωv Jv (Qv false b) (Qv true b) := fun b ↦ by
    cases b
    · exact σ₀
    · exact σ₁
  have hSide (b : Bool) (s : ℝ) : (σ b).plane s =
      (((roundGraphSpatialPlanes G φ u₀ T b (r * s)).map e.toLinearMap).map
        (A (r * s, if b then 1 else 0)).toLinearMap).map eP.toLinearMap := by
    have hp : (σ b).plane s = zPlanes σ₀ σ₁ b s := by cases b <;> rfl
    rw [hp, hσ, ← hUP]
    exact (stripEuclideanProductEquiv_map_realImage _).symm
  let result : StripCappingData G φ u ref R₀ :=
    ⟨T, hCert, e, hE, A, hA, hAC, hSmall, ⟨κ, hκ, hNear⟩, r, hr, Ωv, hΩv, Qv, σ, Γ, hSide, hEnd, hΓ, Λl, hLoop⟩
  refine ⟨result, hFD₁, ?_, ?_⟩
  · let body := S.spatialLinearization bg U₀ hU₀ _ _ hG hF
    let tail := (outCap R₀ (capPathReverse (Γ false)) 3 δ).index
    have hBody : body.index + ((ref true).index + tail) = (rankₛ : ℤ) + Λl.maslovIndex := hCapIndex
    have hOutgoing : (ref false).index + tail = (rankₛ : ℤ) := hComplement
    change body.index = Λl.maslovIndex + (ref false).index - (ref true).index
    calc
      _ = body.index + ((ref true).index + tail) - ((ref true).index + tail) := by abel
      _ = (rankₛ : ℤ) + Λl.maslovIndex - ((ref true).index + tail) := by rw [hBody]
      _ = _ := by rw [← hOutgoing]; abel
  · rw [hIndex]
    exact hW.2.2.2.2.1 pair hH hRound X Y input output u T hCert hRoundFred

/-- At the actual selected weight, excision computes the unquotiented section
derivative on the actual strip, with a single input-cap index for each chord. -/
theorem exists_stripSectionChart_index_eq_cappedMaslov
    {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
    {input output : HamiltonianChord (selectedPair G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    {m : ℕ} {d : Domain m} {hm : 1 ≤ m}
    (u : Strip (selectedPair G φ X Y) input output)
    (ref : ∀ b : Bool, ChordCapModel G φ X Y (selectedPair G φ X Y) (if b then input else output))
    (R₀ : AffineEndRadii d hm) :
    ∃ (C : StripCappingData G φ u ref R₀)
      (chart : StripSectionChart (selectedPair G φ X Y) input output 4 (selectedWeight G φ)),
      chart.SectionRealized (selectedPair G φ X Y) input output
        (graphBranes G φ (V2.decoration X)) (graphBranes G φ (V2.decoration Y)) ∧
      ∃ b ∈ chart.core, chart.map b = u.map ∧ chart.sectionMap b = 0 ∧
        (fderiv ℝ chart.sectionMap b).IsFredholm ∧
        (fderiv ℝ chart.sectionMap b).index = C.loop.maslovIndex + (ref false).index - (ref true).index ∧
        ((fderiv ℝ chart.sectionMap b).index : ZMod 2) =
          roundGraphRelativeChordGeometricDegree G φ X Y (selectedPair G φ X Y)
            (selectedPair_hamiltonian G φ X Y) input -
          roundGraphRelativeChordGeometricDegree G φ X Y (selectedPair G φ X Y)
            (selectedPair_hamiltonian G φ X Y) output := by
  let pair := selectedPair G φ
  obtain ⟨T, hCert, bg, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, _, hReal, hFD⟩ :=
    exists_roundGraphRelativePair_spatialSectionCharts G φ pair (selectedPair_hamiltonian G φ)
      (selectedPair_roundNeighborhoods G φ) X Y input output u (selectedWeight G φ)
      (selectedWeight_pos G φ)
  obtain ⟨C, hFred, hIndex, hParity⟩ := exists_spatialLinearization_index_eq_cappedMaslov G φ u ref R₀
    T hCert bg hJet S U hU hG hF hBg hTube hMap
  refine ⟨C, S.spatialSectionChart bg U hU _ _ hG hF (pair X Y) input output,
    hReal, 0, S.zero_mem_core, hMap, S.spatialSection_zero bg U hU _ _ hG hF, ?_⟩
  rw [hFD.fderiv]
  exact ⟨hFred, hIndex, hParity⟩

end JainFirst.Unconditional.Polygon.Index
