module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactActual

/-! Same-section Fredholmness at every literal compact continuation strip
with fixed embedded original branes and retained original spectral gaps.
Both end charts and the true compact interior are on the single checked
original weighted domain; no replacement derivative or weight. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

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
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre A
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmCompactExistenceContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (D → UnitSphere)}

theorem exists_actualCompactContinuationSection_fredholm
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
      (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧
      (∀ b t, S.map b (chordStart,t) = output.val t ∧ S.map b (chordFinish,t) = input.val t) ∧
      (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s,chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s,chordFinish) ∈ range j₁) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
        (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map b) (s,0)) v) ∧
      (∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
        (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map b) (s,1)) v) ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set HilbertParameters)) ∧
      Ψ (0,a₀) = 0 ∧ HasFDerivAt (fun b ↦ Ψ (b,a₀)) L 0 ∧
      HasFDerivAt Ψ (L.coprod B) (0,a₀) ∧
      Nonempty (ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L) ∧
      (fderiv ℝ (fun b ↦ Ψ (b,a₀)) 0).IsFredholm := by
  obtain ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,_,_,_,_,
      F,T,l,C,hPlanes,_,_,_,hl,hbg,hRead,Ft,hCert,hCanonical⟩ :=
    exists_fixedSphereProduct_nativeContinuationSection_withGeometry j₀ j₁ hω.isNondegenerate family a₀ u hWeightPlus.1.le hEnd
  subst F
  have hFred : L.IsFredholm := actualCompactRetainedChart_isFredholm hω family a₀ j₀ j₁ hLag₀ hLag₁ input output u hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd
    S C Ft hCert T l hl hSides hSide₀ hSide₁ hPlanes hbg hRead
  refine ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,⟨C⟩,?_⟩
  rw [hL.fderiv]
  exact hFred

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_actualCompactContinuationSection_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actualCompactContinuationSection_fredholm

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
