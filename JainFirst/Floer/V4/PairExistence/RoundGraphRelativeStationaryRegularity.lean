module

public import JainFirst.Floer.V4.PairExistence.StationaryRoundGraphRegularity
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
public import JainFirst.NativeInterface.V2.StripSectionChartRelative
public import JainFirst.Floer.V4.PairExistence.StationaryTubeOpenChordNeighborhood
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
import all JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The actual relative stationary equation near its entire chord graph. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "Ref" => roundGraphHeightPairData G φ

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section SameHeight

variable (pair : Option V2.Label → Option V2.Label → StripData (sphereProductForm (Dart E)))
  (hH : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)

include hH in
/-- The selected relative pair has the native endpoint nondegeneracy of
its actual unchanged height Hamiltonian. -/
theorem roundGraphRelativePair_nativeNondegeneracy (X Y : Label) :
    NondegeneratePair (I₀ := (B X).model) (I₁ := (B Y).model) (pair X Y) hσ
      (B X).embedding (B Y).embedding (chordFlow (pair X Y) 0) :=
  roundGraphRelativePair_nativeNondegenerate G φ pair hH X Y

private def sameHeight_referenceChord (X Y : Label)
    (g : HamiltonianChord (pair X Y) (L X) (L Y)) : HamiltonianChord (Ref X Y) (L X) (L Y) :=
  ⟨g.val, by
    obtain ⟨h₀, h₁, hSmooth, hODE⟩ := g.property
    exact ⟨h₀, h₁, hSmooth, fun t ht ↦ by simpa only [hH X Y] using hODE t ht⟩⟩

omit [Fintype V] in
private theorem relative_stationary_compactMap (X Y : Label)
    {input output : HamiltonianChord (pair X Y) (L X) (L Y)}
    (u : Strip (pair X Y) input output) (hu : ¬ u.Nonstationary) (s t : ChordInterval) :
    u.map (s, t) = input.val t := by
  have hEq : (fun p : ChordInterval ↦ u.map (p, t)) = fun _ ↦ input.val t := by
    apply Native.Slice.Block.denseRange_stripParameter.equalizer
      (u.map.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    funext a
    have h := u.stripMap_eq_chord_of_not_nonstationary hu false (a, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem _ t.property
    change u.map (stripParameter a, chordParameter (t : ℝ)) = input.val (chordParameter (t : ℝ)) at h
    simpa only [ht, Function.comp_apply, id_eq] using h
  exact congrFun hEq s

end SameHeight

/-- For one positive weight interval independent of the relative selection,
every actual stationary strip has its native full-state chart and an
invertible derivative of its actual section. -/
theorem exists_roundGraphRelativePair_uniform_stationaryRegularity :
    ∃ ε > (0 : ℝ), ∀
      (pair : Label → Label → StripData (I := Iₛ) σ),
      (∀ X Y, (pair X Y).hamiltonian = (Ref X Y).hamiltonian) →
      RoundGraphChordGraphNeighborhoods G pair →
      ∀ (X Y : Label) (input output : HamiltonianChord (pair X Y) (L X) (L Y))
        (u : Strip (pair X Y) input output), ¬ u.Nonstationary →
        ∀ δ : ℝ, 0 < δ → δ < ε →
          ∃ c : StripSectionChart (pair X Y) input output 4 δ,
            c.SectionRealized (pair X Y) input output (B X) (B Y) ∧
            ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
              HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
              (fderiv ℝ c.sectionMap b).IsFredholm ∧
              Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 0 := by
  obtain ⟨ε, hε, hInverses⟩ := exists_roundGraphHeight_uniform_smallWeight_principal_isInvertible G φ
  refine ⟨ε, hε, ?_⟩
  intro pair hH hRound X Y input output u hu δ hδ hδε
  let g := sameHeight_referenceChord G φ pair hH X Y input
  let o := sameHeight_referenceChord G φ pair hH X Y output
  obtain ⟨ψ, hx, Q₀, Q₁, T, hball, h0, hframe, hL₀, hL₁, hT, hTF, hSide, _, hNorm⟩ :=
    exists_roundGraphHeight_stationaryStripTube G φ X Y g δ hδ.le
  have hBase : ψ.symm 0 = g.val chordStart := by
    rw [← h0]
    exact ψ.toPartialEquiv.left_inv hx
  have hTubeCenter (t : ChordInterval) : T.tube ((t : ℝ), 0) = input.val t := by
    rw [hT, chordFlowChartTube, hBase]
    exact chord_eq_flow (Ref X Y) hσ g t
  have hMap : T.map 0 = u.map := by
    apply ContinuousMap.ext
    rintro ⟨s, t⟩
    rw [T.map_zero_eq_tube, hTubeCenter t, relative_stationary_compactMap G pair X Y u hu s t]
  obtain ⟨W, hW, hChord, hJ⟩ := hRound X Y input
  have hWCenter (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, T.tube (t, 0)) ∈ W := by
    have hpar : (chordParameter t : ℝ) = t :=
      congrArg Subtype.val (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
    have he : T.tube (t, 0) = input.val (chordParameter t) := by
      simpa only [hpar] using hTubeCenter (chordParameter t)
    rw [he]
    exact hChord t ht
  obtain ⟨U, hU, h0U, hUsub, hMaps⟩ := T.exists_openRegion_into_timeTarget hW hWCenter
  let c₀ := T.stationarySectionChart J₀ ψ hball (Ref X Y) g o
  have hReal₀ : c₀.SectionRealized (Ref X Y) g o (B X) (B Y) :=
    T.stationarySectionChart_realized_of_residual J₀ ψ hball (Ref X Y) g o
      (B X) (B Y) (graphBranes_support G φ (V2.decoration X))
      (graphBranes_support G φ (V2.decoration Y)) hδ
      (fun _ hb ↦ roundGraphHeight_stationarySection_ae_residual G φ X Y ψ T hball hT hTF hb)
      (fun b hb s v ↦ (hSide b hb.1 s v).1)
      (fun b hb s v ↦ (hSide b hb.1 s v).2) hNorm
  let c := c₀.withRelativeSection input output U c₀.sectionMap
  have hReal : c.SectionRealized (pair X Y) input output (B X) (B Y) := by
    apply c₀.withRelativeSection_realized input output (B X) (B Y) hReal₀ U hU hUsub
      c₀.sectionMap ((T.stationarySection_smooth J₀ ψ hball).mono hUsub)
    intro b hb
    filter_upwards [roundGraphHeight_stationarySection_ae_residual G φ X Y ψ T hball hT hTF hb.1,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzStrip
    have hInside := hMaps b hb.2 z (Ioo_subset_Icc_self hzStrip)
    have hJz : (pair X Y).complexStructure.tangentEndomorphism (z.2, stripMap (T.map b) z) =
        (Ref X Y).complexStructure.tangentEndomorphism (z.2, stripMap (T.map b) z) :=
      (hJ _ hInside).trans (roundGraphHeightPairData_complexStructure G φ X Y z.2
        (stripMap (T.map b) z)).symm
    have hR : stripResidual (pair X Y) (T.map b) z = stripResidual (Ref X Y) (T.map b) z := by
      unfold stripResidual stripTimeDerivative
      rw [hH X Y, hJz]
    change (T.stationarySection J₀ ψ hball b : ℝ × ℝ → Fibre) z =
      Real.exp (δ * |z.1|) • T.frame b z (stripResidual (pair X Y) (T.map b) z)
    rw [hR]
    exact hz
  have hCoeff := roundGraphHeight_normalizedChart_structure_zero G φ X Y g ψ hx h0 hframe
  have hFD := T.stationarySection_hasFDerivAt_zero J₀ ψ hball
  have hInv : (fderiv ℝ c.sectionMap 0).IsInvertible := by
    change (fderiv ℝ (T.stationarySection J₀ ψ hball) 0).IsInvertible
    rw [hFD.fderiv, hCoeff]
    exact hInverses X Y g ψ hx hframe hL₀ hL₁ δ (by rwa [abs_of_pos hδ])
  obtain ⟨hFred, hBijective⟩ := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.1 hInv
  refine ⟨c, hReal, 0, ⟨T.zero_mem_core, h0U⟩, hMap, T.stationarySection_zero J₀ ψ hball,
    ?_, hFred, hBijective.surjective, ContinuousLinearMap.index_eq_zero_of_bijective _ hBijective⟩
  exact hFD.differentiableAt.hasFDerivAt

end JainFirst.Floer.V4
