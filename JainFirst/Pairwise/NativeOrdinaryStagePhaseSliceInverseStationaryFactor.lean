module

public import JainFirst.Pairwise.TrineHeightStationaryLocal
public import JainFirst.Pairwise.NativeBaseStageIsolatedFactors
import all JainFirst.Floer.V4.PairExistence.StationarySectionChart
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube
import all JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
import all TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset


/-! The genuine local stationary factor chart at the original positive
weight, retaining its constant trace planes and exact derivative symbol.
The same constant model is invertible on the unweighted completion; no
new small positive weight is assumed for the retained source. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 TrineAmbient
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem exists_locallyRound_normalized_stationaryChart
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hround : ∀ b : Bool × Bool,
      ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v : TangentSpace I₃ x,
          D.complexStructure.tangentEndomorphism (t, x) v = J₀ x v)
    (g : HamiltonianChord D globalTrine globalEquators) :
    ∃ (ψ : PartialDiffeomorph I₃ 𝓘(ℝ, TrineArcFibre) TrineProduct TrineArcFibre ∞)
      (hx : g.val chordStart ∈ ψ.source) (Q₀ Q₁ : Submodule ℝ TrineArcFibre),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel I₃ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage globalTrine Q₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) Q₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ψ.source, ∀ v : TangentSpace I₃ x,
        chordFlowPulledStructure D ambientForm_nondegenerate x t v = triangleProductStructure.toEndomorphism x v := by
  obtain ⟨b, rfl⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective g
  let g := prescribedHeightChord D ε hH b.1 b.2
  obtain ⟨U, hU, hpU, hJU⟩ := hround b
  let W : Set TrineProduct := {x | ∀ t ∈ Icc (0 : ℝ) 1, chordFlow D 0 t x ∈ U}
  have hW : IsOpen W := isOpen_trineChordFlow_neighbourhood D hU
  have hpW : g.val chordStart ∈ W := by
    intro t _
    change chordFlow D 0 t (globalArcEndPoint b.1 b.2) ∈ U
    rw [prescribedHeight_chordFlow D ε hH, trineInterpolatedFlow_endpoint]
    exact hpU
  obtain ⟨χ, hχ, Q₀, Q₁, h0, hframe, hL₀, hL₁⟩ :=
    exists_normalized_prescribedHeightChordChart D ε hH hε hπ g
  let ψ := χ.restrOpen W hW
  have hx : g.val chordStart ∈ ψ.source := ⟨hχ, hpW⟩
  have hF : partialChartFrame ψ (g.val chordStart) hx =
      tangentSpaceCastModel I₃ (g.val chordStart) := by
    refine Eq.trans ?_ hframe
    apply ContinuousLinearEquiv.ext
    funext v
    change (partialChartFrame ψ (g.val chordStart) hx).toContinuousLinearMap v =
      (partialChartFrame χ (g.val chordStart) hχ).toContinuousLinearMap v
    rw [partialChartFrame_toContinuousLinearMap, partialChartFrame_toContinuousLinearMap]
    rfl
  refine ⟨ψ, hx, Q₀, Q₁, h0, hF, (fun x hx ↦ hL₀ hx.1),
    (fun x hx ↦ hL₁ hx.1), ?_⟩
  intro t ht x hx v
  have hxU : chordFlow D 0 t x ∈ U := hx.2 t ht
  let e := chordFlowTangentTransport D ambientForm_nondegenerate x t
  change e.symm (D.complexStructure.tangentEndomorphism (t, chordFlow D 0 t x) (e v)) =
    triangleProductStructure.toEndomorphism x v
  rw [hJU t ht _ hxU]
  have hE (w : TangentSpace I₃ x) : e w = mfderiv I₃ I₃ (chordFlow D 0 t) x w :=
    chordFlowTangentTransport_apply D ambientForm_nondegenerate x t w
  have hcomm : triangleProductStructure (chordFlow D 0 t x) (e v) =
      e (triangleProductStructure x v) := by
    rw [hE, hE]
    exact prescribedHeight_chordFlow_roundStructure D ε hH 0 t x v
  rw [hcomm, e.symm_apply_apply]

/-- At the unchanged positive chart weight the derivative is the
constant principal, with real constant trace planes. We separately
prove invertibility of its operator at weight zero. This last result
will only rule out inactive factor components of a kernel direction;
it is not a renorming of the original exterior derivative. -/
theorem exists_stationary_factor_constant_model
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hround : ∀ b : Bool × Bool,
      ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint b.1 b.2 ∈ U ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, ∀ v : TangentSpace I₃ x,
          D.complexStructure.tangentEndomorphism (t, x) v = J₀ x v)
    {δ : ℝ} (hδ : 0 < δ)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : ¬ u.Nonstationary) :
    ∃ (c : StripSectionChart D input output 4 δ)
      (Q₀ Q₁ : Submodule ℝ TrineArcFibre)
      (_hP : c.planes = fun side _ ↦ if side then Q₁ else Q₀),
      c.SectionRealized D input output (B false) (B true) ∧
      0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
      HEq (fderiv ℝ c.sectionMap 0)
        (stripConstantPrincipal
          (prescribedHeight_stationaryStructure D input).toLinearMap.toContinuousLinearMap
          δ (fun side _ ↦ if side then Q₁ else Q₀) 4) ∧
      (stripConstantPrincipal
        (prescribedHeight_stationaryStructure D input).toLinearMap.toContinuousLinearMap
        0 (fun side _ ↦ if side then Q₁ else Q₀) 4).IsInvertible := by
  obtain ⟨ψ,hx,Q₀,Q₁,h0,hframe,hL₀,hL₁,hlocal⟩ :=
    exists_locallyRound_normalized_stationaryChart D ε hε hπ hH hround input
  obtain ⟨T,hball,hT,hTF,hSide,hStationary,hNorm⟩ :=
    exists_trineChordFlow_stationaryTube D input ψ hx h0 hL₀ hL₁ δ hδ.le
  let c := T.stationarySectionChart J₀ ψ hball D input output
  have hReal : c.SectionRealized D input output (B false) (B true) :=
    T.stationarySectionChart_realized_of_residual J₀ ψ hball D input output
      (B false) (B true) (trineArcBrane_support false) (trineArcBrane_support true) hδ
      (fun b hb ↦ trineChordFlow_stationarySection_ae_residual D ψ hlocal T hball hT hTF hb)
      (fun b hb s v ↦ (hSide b hb.1 s v).1)
      (fun b hb s v ↦ (hSide b hb.1 s v).2) hNorm
  have hCoeff := prescribedHeight_normalizedChart_structure_zero D input ψ hx h0 hframe
  have hD := T.stationarySection_hasFDerivAt_zero J₀ ψ hball
  obtain ⟨κ,hκ,hI⟩ := exists_trineHeight_uniform_smallWeight_principal_isInvertible ε hε hπ
  refine ⟨c,Q₀,Q₁,rfl,hReal,T.zero_mem_core,hStationary output u hu,
    T.stationarySection_zero J₀ ψ hball,?_,hI D hH input ψ hx hframe hL₀ hL₁ 0 (by simpa using hκ)⟩
  apply heq_of_eq
  change fderiv ℝ (T.stationarySection J₀ ψ hball) 0 = _
  rw [hD.fderiv,hCoeff]

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_stationary_factor_constant_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_stationary_factor_constant_model
