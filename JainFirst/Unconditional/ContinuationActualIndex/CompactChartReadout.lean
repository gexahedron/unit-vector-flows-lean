module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactMaslov
public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartIndex

/-! Retain the physical boundary and normalised index on this very chart. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open Floer.V4.StripProductTransport Native.StripAnalysis


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance compactReadIndexCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactReadIndexCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance compactReadIndexCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance compactReadIndexCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance compactReadIndexCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance compactReadIndexContinuationEndFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local instance compactReadIndexContinuationEndFeatureJetProper : ProperSpace Jet :=
  FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Sclosed" => Floer.closedStrip
local instance compactReadIndexFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K : Set (D → UnitSphere)}

open Native.Slice.Block

theorem actualCompactRetainedChart_attached
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft).matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (hMap : S.map 0 = u.map)
    (hFrame : ∀ z v (h0 : (0 : Fibre) ∈ ball 0 S.radius),
      ((S.tube_frame z 0 h0).symm v : Fibre) =
        (Ft.tangentFromModel (stripParameter z.1,chordParameter z.2) v : Fibre)) :
    let F := continuationRetainedCertFrameSphereProduct u.map Ft
    let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
    let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper →
    (∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius, T.smoothReadout ((χ z).2,x) = incl (S.tube (z,x))) →
    L.IsFredholm ∧ HasIndex (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) Pminus Pplus input.val output.val u.map L.index := by
  dsimp only
  intro hPlanes hbg hRead
  obtain ⟨g,Q,r,hr,h0,hg,hi,hσ,hm,hp,hQ₀,hQ₁,hF,hF',hk,hP,hQ,hT,Y,Z,hY,hZ,_,hZp,hSm,hRate⟩ :=
    actualCompactRetainedChart_normalizedIndex family a₀ j₀ j₁ hLag₀ hLag₁ input output u
      hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd S C Ft hCert T l hl hMap hFrame
      hPlanes hbg hRead
  refine ⟨hF,Ft,planes,g,Q,u.atLower,u.atUpper,⟨?_,?_⟩,⟨h0,hg,hi,hσ⟩,?_,?_,
    hF',hk,hP,hQ,hT,Y,Z,r,hr,hY,hZ,hZp,hSm,hRate⟩
  · intro s
    rw [hPlanes]
    change ((mfderiv I₀ I j₀ (u.atLower (stripParameter s)).choose).range.comap
      (Ft.tangentFromModel (stripParameter s,chordStart)).toLinearMap).map _ = _
    apply Submodule.map_comap_eq_self
    intro x _
    exact (Ft.tangentFromModel (stripParameter s,chordStart)).surjective x
  · intro s
    rw [hPlanes]
    change ((mfderiv I₁ I j₁ (u.atUpper (stripParameter s)).choose).range.comap
      (Ft.tangentFromModel (stripParameter s,chordFinish)).toLinearMap).map _ = _
    apply Submodule.map_comap_eq_self
    intro x _
    exact (Ft.tangentFromModel (stripParameter s,chordFinish)).surjective x
  · intro d
    cases d
    · exact hm
    exact hp
  · intro d b
    cases b
    · exact hQ₀ d
    exact hQ₁ d

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
