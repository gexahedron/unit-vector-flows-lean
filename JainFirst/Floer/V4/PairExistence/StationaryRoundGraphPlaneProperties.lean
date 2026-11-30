module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
public import JainFirst.Native.BlockF2CompatibleStripInverse
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.Strip

/-!
# Actual stationary principal planes on the selected graph pairs

The two coordinate submodules of the normalized stationary chart are
complementary Lagrangians for the symplectic form transported from the
chord's initial point. The frozen round structure is compatible with it.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {V D : Type} [Fintype V] [Fintype D] (G : Graph V D)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart D)
local notation "Eₛ" => (Dart D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (Dart D → UnitSphere)
local notation "P" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "C" => (fun X Y : Option V2.Label ↦ HamiltonianChord (P X Y) (L X) (L Y))
local notation "hω" => sphereProductForm_isSymplectic (Dart D)

/-- The round limiting structure in the actual chosen initial model. -/
def roundGraphHeight_stationaryStructure (X Y : Option V2.Label) (g : C X Y) :
    AlmostComplexStructure Eₛ :=
  ((potentialProductStructure (Dart D)).almostComplexStructureAt (g.val chordStart)).transport
    (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv

/-- The actual complementary coordinate planes are Lagrangian for the compatible
round structure at the normalized stationary center. -/
theorem roundGraphHeight_normalizedChart_complementaryLagrangians (X Y : Option V2.Label)
    (g : C X Y) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart))
    {Q₀ Q₁ : Submodule ℝ Eₛ}
    (hQ₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀)
    (hQ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁) :
    let Ω := ((hω).isNondegenerate.symplecticFormAt (g.val chordStart)).transport
      (tangentSpaceCastModel Iₛ (g.val chordStart)).toLinearEquiv
    IsCompl Q₀ Q₁ ∧ Ω.IsLagrangian Q₀ ∧ Ω.IsLagrangian Q₁ ∧
      Ω.Compatible (roundGraphHeight_stationaryStructure G φ X Y g) := by
  let x := g.val chordStart
  let j₁ := chordFlow (P X Y) 1 0 ∘ (j Y)
  have hnd := (decorated_nativeNondegenerate_iff G φ (P X Y)
    (V2.decoration X) (V2.decoration Y)).1 (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
  have hA : range (j X) = L X := range_decoratedBraneParam G φ (V2.decoration X)
  have hB : range (j Y) = L Y := range_decoratedBraneParam G φ (V2.decoration Y)
  have hB' : range j₁ = chordFlow (P X Y) 0 1 ⁻¹' L Y := by
    rw [chordFlowReverse_range (P X Y) hω, hB]
  have hP₀ : ψ.toOpenPartialHomeomorph.IsImage (range (j X)) Q₀ := hA.symm ▸ hQ₀
  have hP₁ : ψ.toOpenPartialHomeomorph.IsImage (range j₁) Q₁ := hB'.symm ▸ hQ₁
  obtain ⟨a, ha⟩ : x ∈ range (j X) := hA.symm ▸ g.property.1
  obtain ⟨b, hb⟩ : g.val chordFinish ∈ range (j Y) := hB.symm ▸ g.property.2.1
  have hab : chordFlow (P X Y) 0 1 ((j X) a) = (j Y) b := by
    rw [ha, hb]
    exact chord_eq_flow (P X Y) (hω).isNondegenerate g chordFinish
  have hab' : (j X) a = j₁ b := by
    change (j X) a = chordFlow (P X Y) 1 0 ((j Y) b)
    rw [← hab, chordFlow_trans (P X Y) (hω).isNondegenerate, chordFlow_self]
  have hxc : (j X) a ∈ ψ.source := ha ▸ hx
  have h := adaptedChart_complementary_lagrangian_planes (hω).isNondegenerate hnd.1
    (chordFlowReverse_lagrangianEmbedding (P X Y) hω hnd.2.1 1) hab'
    (chordFlowReverse_tangent_isCompl (P X Y) hω hnd a b hab) ψ hxc hP₀ hP₁
  dsimp only at h
  rw [partialChartFrame_eq_of_eq ψ hxc hx ha, hF] at h
  let S (y : Mₛ) : SymplecticForm Eₛ := (hω).isNondegenerate.symplecticFormAt y
  have hs : S ((j X) a) = S x := congrArg S ha
  change ((hω).isNondegenerate.symplecticFormAt ((j X) a) : SymplecticForm Eₛ) =
    (hω).isNondegenerate.symplecticFormAt x at hs
  rw [hs] at h
  exact ⟨h.1, h.2.1, h.2.2, ((Native.Slice.Block.productStructure_compatible
    (Dart D)).compatibleAt x).transport (tangentSpaceCastModel Iₛ x).toLinearEquiv⟩

/-- The normalized chart coefficient at zero is exactly the constant principal
structure in the original model norm. -/
theorem roundGraphHeight_normalizedChart_structure_zero (X Y : Option V2.Label) (g : C X Y)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞) (hx : g.val chordStart ∈ ψ.source)
    (h0 : ψ (g.val chordStart) = 0)
    (hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart)) :
    (potentialProductStructure (Dart D)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
      (roundGraphHeight_stationaryStructure G φ X Y g).toLinearMap.toContinuousLinearMap := by
  rw [partialChartStructure_center_of_frame _ ψ hx h0 _ hF]
  apply ContinuousLinearMap.ext
  intro v
  let x := g.val chordStart
  let e := tangentSpaceCastModel Iₛ x
  change e ((potentialProductStructure (Dart D)).toEndomorphism x (e.symm v)) =
    (roundGraphHeight_stationaryStructure G φ X Y g) v
  rw [roundGraphHeight_stationaryStructure, AlmostComplexStructure.transport_apply]
  change e ((potentialProductStructure (Dart D)).toEndomorphism x (e.symm v)) =
    e ((potentialProductStructure (Dart D)).almostComplexStructureAt x (e.symm v))
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]

private theorem heightNormalizedChart_planes_unique (X Y : Option V2.Label) (g : C X Y)
    (ψ χ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (hψ : g.val chordStart ∈ ψ.source) (hχ : g.val chordStart ∈ χ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hψ =
      partialChartFrame χ (g.val chordStart) hχ)
    {Q₀ Q₁ Q₀' Q₁' : Submodule ℝ Eₛ}
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁)
    (hχ₀ : χ.toOpenPartialHomeomorph.IsImage (L X) Q₀')
    (hχ₁ : χ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁') :
    Q₀ = Q₀' ∧ Q₁ = Q₁' := by
  let x := g.val chordStart
  let j₁ := chordFlow (P X Y) 1 0 ∘ (j Y)
  have hnd := (decorated_nativeNondegenerate_iff G φ (P X Y)
    (V2.decoration X) (V2.decoration Y)).1 (roundGraphHeightPairData_nativeNondegenerate G φ X Y)
  have hA : range (j X) = L X := range_decoratedBraneParam G φ (V2.decoration X)
  have hB : range (j Y) = L Y := range_decoratedBraneParam G φ (V2.decoration Y)
  have hB' : range j₁ = chordFlow (P X Y) 0 1 ⁻¹' L Y := by
    rw [chordFlowReverse_range (P X Y) hω, hB]
  obtain ⟨a, ha⟩ : x ∈ range (j X) := hA.symm ▸ g.property.1
  have hx₁ : x ∈ chordFlow (P X Y) 0 1 ⁻¹' L Y := by
    change chordFlow (P X Y) 0 1 x ∈ L Y
    exact chord_eq_flow (P X Y) (hω).isNondegenerate g chordFinish ▸ g.property.2.1
  obtain ⟨b, hb⟩ : x ∈ range j₁ := hB'.symm ▸ hx₁
  have hs₁ := chordFlowReverse_lagrangianEmbedding (P X Y) hω hnd.2.1 1
  have hψa : (j X) a ∈ ψ.source := ha ▸ hψ
  have hχa : (j X) a ∈ χ.source := ha ▸ hχ
  have hψb : j₁ b ∈ ψ.source := hb ▸ hψ
  have hχb : j₁ b ∈ χ.source := hb ▸ hχ
  have h₀ := adaptedChart_frame_tangent hnd.1.isSmoothEmbedding hψa (hA.symm ▸ hψ₀)
  have h₀' := adaptedChart_frame_tangent hnd.1.isSmoothEmbedding hχa (hA.symm ▸ hχ₀)
  have h₁ := adaptedChart_frame_tangent hs₁.isSmoothEmbedding hψb (hB'.symm ▸ hψ₁)
  have h₁' := adaptedChart_frame_tangent hs₁.isSmoothEmbedding hχb (hB'.symm ▸ hχ₁)
  rw [partialChartFrame_eq_of_eq ψ hψa hψ ha, hF,
    ← partialChartFrame_eq_of_eq χ hχa hχ ha] at h₀
  rw [partialChartFrame_eq_of_eq ψ hψb hψ hb, hF,
    ← partialChartFrame_eq_of_eq χ hχb hχ hb] at h₁
  exact ⟨h₀.symm.trans h₀', h₁.symm.trans h₁'⟩

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal completed stationary principal part at a selected graph chord
is invertible on a positive interval of growing weights, in the original norm. -/
theorem exists_roundGraphHeightChart_smallWeight_principal_isInvertible (X Y : Option V2.Label)
    (g : C X Y) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
    (hx : g.val chordStart ∈ ψ.source)
    (hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel Iₛ (g.val chordStart))
    {Q₀ Q₁ : Submodule ℝ Eₛ}
    (hQ₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀)
    (hQ₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, |δ| < ε →
      (Native.Slice.Block.stripConstantPrincipal
        (roundGraphHeight_stationaryStructure G φ X Y g).toLinearMap.toContinuousLinearMap
        δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  obtain ⟨hcomp, hL₀, hL₁, hJ⟩ :=
    roundGraphHeight_normalizedChart_complementaryLagrangians G φ X Y g ψ hx hF hQ₀ hQ₁
  exact Native.Slice.Block.exists_smallWeight_stripConstantPrincipal_isInvertible
    hJ hL₀ hL₁ hcomp.disjoint

/-- One positive weight interval works for the actual stationary principal
operators at all selected graph chords and all normalized adapted charts. -/
theorem exists_roundGraphHeight_uniform_smallWeight_principal_isInvertible :
    ∃ ε > (0 : ℝ), ∀ (X Y : Option V2.Label) (g : C X Y)
      (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞)
      (hx : g.val chordStart ∈ ψ.source),
      partialChartFrame ψ (g.val chordStart) hx =
        tangentSpaceCastModel Iₛ (g.val chordStart) →
      ∀ {Q₀ Q₁ : Submodule ℝ Eₛ},
        ψ.toOpenPartialHomeomorph.IsImage (L X) Q₀ →
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P X Y) 0 1 ⁻¹' L Y) Q₁ →
        ∀ δ : ℝ, |δ| < ε →
          (Native.Slice.Block.stripConstantPrincipal
            (roundGraphHeight_stationaryStructure G φ X Y g).toLinearMap.toContinuousLinearMap
            δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  classical
  let : ∀ X Y : Option V2.Label, Fintype (C X Y) := roundGraphHeightPairGenerators G φ
  let Ch := Σ X : Option V2.Label, Σ Y : Option V2.Label, C X Y
  let : Fintype Ch := inferInstance
  have hε (c : Ch) : ∃ r > (0 : ℝ),
      ∀ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Eₛ) Mₛ Eₛ ∞) (hx : c.2.2.val chordStart ∈ ψ.source),
        partialChartFrame ψ (c.2.2.val chordStart) hx =
          tangentSpaceCastModel Iₛ (c.2.2.val chordStart) →
        ∀ {Q₀ Q₁ : Submodule ℝ Eₛ},
          ψ.toOpenPartialHomeomorph.IsImage (L c.1) Q₀ →
          ψ.toOpenPartialHomeomorph.IsImage (chordFlow (P c.1 c.2.1) 0 1 ⁻¹' L c.2.1) Q₁ →
          ∀ δ : ℝ, |δ| < r →
            (Native.Slice.Block.stripConstantPrincipal
              (roundGraphHeight_stationaryStructure G φ c.1 c.2.1 c.2.2).toLinearMap.toContinuousLinearMap
                δ (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
    obtain ⟨χ, hχ, Q₀', Q₁', _, hF, hχ₀, hχ₁⟩ :=
      exists_normalized_roundGraphHeightChordChart G φ c.1 c.2.1 c.2.2
    obtain ⟨r, hr, hinv⟩ := exists_roundGraphHeightChart_smallWeight_principal_isInvertible
      G φ c.1 c.2.1 c.2.2 χ hχ hF hχ₀ hχ₁
    refine ⟨r, hr, fun ψ hx hψ Q₀ Q₁ hψ₀ hψ₁ δ hδ ↦ ?_⟩
    obtain ⟨e₀, e₁⟩ := heightNormalizedChart_planes_unique G φ c.1 c.2.1 c.2.2
      ψ χ hx hχ (hψ.trans hF.symm) hψ₀ hψ₁ hχ₀ hχ₁
    subst Q₀
    subst Q₁
    exact hinv δ hδ
  choose r hr hInv using hε
  by_cases h : (Finset.univ : Finset Ch).Nonempty
  · let m := Finset.univ.inf' h r
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun c _ ↦ hr c
    refine ⟨m, hm, fun X Y g ψ hx hψ Q₀ Q₁ hQ₀ hQ₁ δ hδ ↦ ?_⟩
    let c : Ch := ⟨X, Y, g⟩
    exact hInv c ψ hx hψ hQ₀ hQ₁ δ (hδ.trans_le (Finset.inf'_le r (Finset.mem_univ c)))
  · exact ⟨1, one_pos, fun X Y g ↦ (h ⟨⟨X, Y, g⟩, Finset.mem_univ _⟩).elim⟩

end JainFirst.Floer.V4
