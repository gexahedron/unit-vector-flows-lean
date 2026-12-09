module

public import JainFirst.Pairwise.MixedStageEuclideanBoundary
public import JainFirst.Pairwise.MixedStageSpatialFredholm
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryRealFrames
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
import all JainFirst.NativeInterface.V2.Application

/-!
# Boundary index of the actual intermediate-stage strip section

The physical moving planes and their certified limiting chord models determine
the determinant parity of the completed native derivative.
The common weight interval is chosen before an incident strip. The Fredholm
property is supplied by the actual spatial section construction.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Ambient" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "data" axes:max => mixedStageRoundData axes
local notation "Ch" axes:max stage:max => mixedStageChord G (data axes) stage
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "tail" d:max => (ite (d = true) (atTop : Filter ℝ) atBot)
local notation "cap" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)

local instance mixedStageBoundaryIndexExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] JainFirst.Native.StripAnalysis.complexEuclideanRealInnerProduct

/-- A boundary realization of an integer index in the genuine spatial frame.
The unitary frames span the exact moving planes after a smooth gauge that
converges to the identity at both ends. -/
def MixedStageBoundaryIndexRealization (axes : Dt → Vec3)
    {stage : Finset E} {i o : Ch axes stage} (u : Strip (data axes) i o)
    (T : StripProductTransport (chordFlowStraightenedMap hω u)) (index : ℤ) : Prop :=
  let straight := chordFlowStraightenedMap hω u
  let planes := mixedStageSpatialPlanes G φ axes u T
  ∃ (n : ℕ) (e : Fibre ≃L[ℝ] H (n + 1))
    (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
    (A : Point → H (n + 1) →L[ℝ] H (n + 1))
    (U₁ : Bool → ℝ → U (n + 1)) (W : Bool → Bool → U (n + 1)) (R N κ : ℝ),
    n + 1 = Fintype.card Dt ∧
    (∀ d, Disjoint (Q d false) (Q d true)) ∧
    (∀ x y, (inner ℂ (e x) (e y)).im = StripProductTransport.modelSymplecticForm straight x y) ∧
    0 < R ∧ 0 ≤ N ∧ 0 < κ ∧ ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
    (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-κ * |s|)) ∧
    (∀ b, ContDiff ℝ ∞ (fun s ↦ (U₁ b s : Mat (n + 1)))) ∧
    (∀ b s, (U₁ b s : Mat (n + 1)).realImage =
      ((planes b s).map e.toLinearMap).map (A (s, if b then 1 else 0)).toLinearMap) ∧
    (∀ b d, (W b d : Mat (n + 1)).realImage = Q d b) ∧
    (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → U₁ b s = W b d) ∧
    (Even index ↔
      0 < ((((W false false)⁻¹ * W true false : U (n + 1)) : Mat (n + 1)).map Complex.im).det *
          ((((W false true)⁻¹ * W true true : U (n + 1)) : Mat (n + 1)).map Complex.im).det)

/-- The actual proper-stage moving-boundary operator has an intrinsic
end-sign formula on one common interval of weights. The endpoint planes
are those constructed from the genuine chord models. -/
theorem exists_mixedStage_uniform_spatialBoundaryIndex [Nonempty Dt] (axes : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (data axes) hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (data axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (Ch axes stage)) :
    ∃ ε > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage)
      (u : Strip (data axes) i o),
      let straight := chordFlowStraightenedMap hω u
      ∀ (T : StripProductTransport straight)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate straight d) (T.coords d).matrix)
        (δ : ℝ), 0 ≤ δ → δ < ε →
        let planes := mixedStageSpatialPlanes G φ axes u T
        let J := (mixedStageSpatialReferenceComplex G axes u).toLinearMap.toContinuousLinearMap
        let D := stripConstantPrincipal J δ planes 4
        D.IsFredholm →
        MixedStageBoundaryIndexRealization G φ axes u T D.index := by
  obtain ⟨ε, hε, κ, hκ, hData⟩ :=
    exists_mixedStage_uniform_euclidean_boundaryData G φ axes hnd hfinite
  refine ⟨ε, hε, fun stage i o u ↦ ?_⟩
  intro straight T hCert δ hδ hδε planes J D hFred
  obtain ⟨c, ψ, hModel⟩ := hData stage i o
  obtain ⟨n, e, Q, M, hCard, hE, hEΩ, _, _, _, hσ, hCompat, hLag, hQLag,
      hProj, hTrans, hInv, hC1⟩ := hModel u T hCert
  let J₁ := stripEuclideanPrincipal (n + 1)
  let Ω₁ := (StripProductTransport.modelSymplecticForm straight).transport e.toLinearEquiv
  let P₁ := fun b s ↦ (planes b s).map e.toLinearMap
  have hE' (x : Fibre) : e (J x) = J₁ (e x) := hE x
  have hF := stripConstantPrincipal_properties_of_constantFibreEquiv e J J₁ hE' δ planes 4
  obtain ⟨A, U₁, W, R, N, hR, hN, hA, hAi, hNear, hUS, hUP, hWQ, hTail, _, hParity⟩ :=
    exists_index_stripEuclidean_of_movingBoundary Ω₁ hσ hCompat P₁ Q hLag hQLag hProj hTrans
      hκ hC1 hδ hδε hInv (hF.1.mp hFred)
  rw [hF.2.1] at hParity
  exact ⟨n, e, Q, A, U₁, W, R, N, κ, hCard, hTrans, hEΩ, hR, hN, hκ, hA, hAi, hNear,
    hUS, hUP, hWQ, hTail, hParity⟩

/-- The parity witnesses extend to a single continuous frame on each
compactified boundary. Both signs therefore come from the same moving
planes, rather than independently chosen endpoint frames. -/
theorem MixedStageBoundaryIndexRealization.compactifiedFrames
    (axes : Dt → Vec3) {stage : Finset E} {i o : Ch axes stage}
    (u : Strip (data axes) i o)
    (T : StripProductTransport (chordFlowStraightenedMap hω u)) {index : ℤ}
    (h : MixedStageBoundaryIndexRealization G φ axes u T index) :
    ∃ (n : ℕ) (e : Fibre ≃L[ℝ] H (n + 1))
      (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
      (W : Bool → Bool → U (n + 1))
      (C : Bool → C(ChordInterval, (Fin (n + 1) → ℝ) →L[ℝ] H (n + 1))),
      n + 1 = Fintype.card Dt ∧
      (∀ d, Disjoint (Q d false) (Q d true)) ∧
      (∀ x y, (inner ℂ (e x) (e y)).im =
        StripProductTransport.modelSymplecticForm (chordFlowStraightenedMap hω u) x y) ∧
      (∀ b t, Injective (C b t)) ∧
      (∀ b s, (C b (stripParameter s)).range =
        (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap) ∧
      (∀ b d, (W b d : Mat (n + 1)).realImage = Q d b) ∧
      (∀ b d, C b (cap d) = stripMatrixRealFrame (W b d : Mat (n + 1))) ∧
      (Even index ↔
        0 < ((((W false false)⁻¹ * W true false : U (n + 1)) : Mat (n + 1)).map Complex.im).det *
            ((((W false true)⁻¹ * W true true : U (n + 1)) : Mat (n + 1)).map Complex.im).det) := by
  obtain ⟨n, e, Q, A, U₁, W, R, N, κ, hCard, hTrans, hΩ, _, _, hκ,
      hAS, hAi, hNear, hUS, hUP, hWQ, hTail, hParity⟩ := h
  have hAT (b d : Bool) : Tendsto (fun s : ℝ ↦ A (s, if b then 1 else 0)) (tail d) (𝓝 1) := by
    have hs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ := (Real.tendsto_exp_atBot.comp
      (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
    rw [mul_zero] at hρ
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hρ.eventually (Iio_mem_nhds hr)] with s hs
    rw [dist_eq_norm]
    exact (hNear b s).trans_lt hs
  have hUtail (b d : Bool) : ∀ᶠ s in tail d, U₁ b s = W b d := by
    cases d
    · exact (eventually_le_atBot (-R)).mono fun s hs ↦ hTail b false s hs
    · exact (eventually_ge_atTop R).mono fun s hs ↦ hTail b true s hs
  choose C hCi hCP hC₀ hC₁ using fun b ↦
    exists_compactified_stripUnitaryRealFrame_of_gauge
      (fun s ↦ (mixedStageSpatialPlanes G φ axes u T b s).map e.toLinearMap)
      (fun d ↦ Q d b) (fun s ↦ A (s, if b then 1 else 0))
      (hAS.comp (contDiff_id.prodMk contDiff_const)) (fun s ↦ hAi _) (hAT b)
      (U₁ b) (hUS b) (hUP b) (W b) (hWQ b) (hUtail b)
  refine ⟨n, e, Q, W, C, hCard, hTrans, hΩ, hCi, hCP, hWQ, ?_, hParity⟩
  intro b d
  cases d
  · exact hC₀ b
  · exact hC₁ b

open scoped Matrix.Norms.Operator

/-- On the original native full-state section the determinant formula is a
conclusion. The physical moving planes and the gauge are retained in the
conclusion; no Fredholm or index comparison hypothesis is required. -/
theorem exists_mixedStage_uniform_actualSectionBoundaryIndex [Nonempty Dt] :
    ∃ axes : Dt → Vec3, ∃ ε > (0 : ℝ), ∀ (stage : Finset E) (i o : Ch axes stage)
      (u : Strip (data axes) i o) (δ : ℝ), 0 < δ → δ < ε →
      ∃ (T : StripProductTransport (chordFlowStraightenedMap hω u)),
        (∀ d, SphereStripCertifiedTails
          (stripSphereCoordinate (chordFlowStraightenedMap hω u) d) (T.coords d).matrix) ∧
        ∃ c : StripSectionChart (data axes) i o 4 δ,
          c.SectionRealized (data axes) i o B₀ (nativeStageBrane stage) ∧
          ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
            (fderiv ℝ c.sectionMap b).IsFredholm ∧
            MixedStageBoundaryIndexRealization G φ axes u T (fderiv ℝ c.sectionMap b).index := by
  obtain ⟨axes, hnd, hfinite⟩ :=
    exists_mixedStage_nondegenerate_finite_chords G φ (roundReferenceStripData Dt)
  obtain ⟨ε₀, hε₀, hCharts⟩ :=
    exists_mixedStage_fredholm_spatialSectionCharts_of_nondegenerate G φ axes hnd hfinite
  obtain ⟨ε₁, hε₁, hBoundary⟩ := exists_mixedStage_uniform_spatialBoundaryIndex G φ axes hnd hfinite
  refine ⟨axes, min ε₀ ε₁, lt_min hε₀ hε₁, fun stage i o u δ hδ hδε ↦ ?_⟩
  obtain ⟨T, hCert, bg, _, S, domain, hU, hG, hF, _, _, hMap, hReal, hFD, hFred, hIndex, hRoundFred⟩ :=
    hCharts stage i o u δ hδ (hδε.trans_le (min_le_left _ _))
  let A := data axes
  let g := mixedStageSpatialPrincipal G φ axes u A.complexStructure
  let f := mixedStageSpatialZerothResidual G φ axes u A.complexStructure
  let c := S.spatialSectionChart bg domain hU g f hG hF A i o
  refine ⟨T, hCert, c, hReal, 0, S.zero_mem_core, hMap,
    S.spatialSection_zero bg domain hU g f hG hF, ?_, ?_⟩
  · rwa [hFD.fderiv]
  · rw [hFD.fderiv, hIndex]
    exact hBoundary stage i o u T hCert δ hδ.le
      (hδε.trans_le (min_le_right _ _)) hRoundFred

end JainFirst.Pairwise
