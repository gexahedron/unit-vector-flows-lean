module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.NativeForward
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.NativeReverse
public import JainFirst.StripCompactnessRescaling
import all JainFirst.StripCompactnessRescaling

/-! On the original fixed family, the unary configuration quotient and
the one-level compactified topology agree. The same ambient/brane maps
produce the needed labelled fixed-end neighborhood contractions. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 StripCompactness
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

variable {E H M O W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O} {input output : D.Generators a b}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "U" => D.Configurations ![a,b] (unaryInputs D a b input) output

/-- Exact equivalence between the existing one-level compactification
and the existing native quotient topology. The compactified maps,
true strip energies, and full integral class use the unchanged member. -/
theorem oneLevelFullConverges_iff_native_quotient_tendsto
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hω : form.IsSymplectic)
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L a = range j₀) (hL₁ : L b = range j₁)
    (hDisc : IsDiscrete (L a ∩ chordFlow (D.pairData a b) 0 1 ⁻¹' L b))
    (hMass : ∀ (u : ℕ → Strip (D.pairData a b) input output)
      (v : Strip (D.pairData a b) input output),
      TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v.complexMap atTop complexStrip →
      ∀ K : Set ℂ, IsCompact K → K ⊆ complexStrip →
      Tendsto (fun n ↦ ∫ z in K, (u n).complexDensity z) atTop
        (𝓝 (∫ z in K, v.complexDensity z)))
    (hEnergy : ∀ p q : Strip (D.pairData a b) input output,
      p.polygonClass = q.polygonClass → p.energy = q.energy)
    (hTP : TwoPointCharts I M) (hU : UnaryComponentStable D J)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a,b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (u : ℕ → U) (v : U) (hend : a ≠ b ∨ output.val ≠ input.val) :
    FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input] (singleLevel v))) ↔
    Tendsto (fun n ↦ moduliPoint D ![a,b] (unaryInputs D a b input) output (u n))
      atTop (𝓝 (moduliPoint D ![a,b] (unaryInputs D a b input) output v)) := by
  constructor
  · exact native_quotient_tendsto_of_oneLevelFullConverges he he' hω hj₀ hj₁ hL₀ hL₁
      hDisc hMass hTP hU hData UnaryStrip.canonicalDomain u v hend
  · intro h
    have hx₀ : output.val chordStart ∈ range j₀ := hL₀ ▸ output.property.1
    have hx₁ : output.val chordFinish ∈ range j₁ := hL₁ ▸ output.property.2.1
    let : Nonempty M := ⟨output.val chordStart⟩
    let : Nonempty N₀ := ⟨hx₀.choose⟩
    let : Nonempty N₁ := ⟨hx₁.choose⟩
    let Eₘ : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W :=
      ⟨⟨e,he'.contMDiff⟩,⟨he',he.isEmbedding⟩⟩
    let E₀ : SmoothEmbedding I₀ I ∞ N₀ M :=
      ⟨⟨j₀,hj₀.isSmoothEmbedding.contMDiff⟩,hj₀.isSmoothEmbedding⟩
    let E₁ : SmoothEmbedding I₁ I ∞ N₁ M :=
      ⟨⟨j₁,hj₁.isSmoothEmbedding.contMDiff⟩,hj₁.isSmoothEmbedding⟩
    obtain ⟨R,_⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding Eₘ E₀ E₁
    have : Nonempty (SquareNeighborhoodRetracts M W (L a) (L b)) := by
      rw [hL₀,hL₁]
      exact ⟨R⟩
    obtain ⟨R⟩ := this
    exact oneLevelFullConverges_of_native_quotient_tendsto he he' hω hj₀ hj₁ hL₀ hL₁
      R hEnergy hU hData UnaryStrip.canonicalDomain u v h

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevelFullConverges_iff_native_quotient_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevelFullConverges_iff_native_quotient_tendsto
