module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeUniversalAtCenter
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointCenter
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeFredholmOnChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialFeatureBackground
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
import all JainFirst.Native.SmoothAmbientHilbertParameters
import all JainFirst.Floer.Strip

/-! Construct actual Fredholm universal charts with common weights. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  (A : RoundGraphRelativeHilbertPair G φ X Y Collar) (a₀ : HilbertParameters)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Ref" => roundGraphHeightPairData G φ X Y
local notation "L" Z => V2.decoratedLabels G Z
local notation "B" Z => NativeInterface.V2.graphBranes G φ (V2.decoration Z)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Λ" => HilbertParameters
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


/-- The exact original-weight Fredholm interval works for all relative
Hilbert parameters and all nonstationary solutions. -/
theorem exists_roundGraphRelativeJointCenters :
    ∃ ε > (0 : ℝ), ∀
      (collars : Option V2.Label → Option V2.Label → Set Mₛ)
      (family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y))
      (a : Λ), let pair := fun X Y ↦ (family X Y).data a
      RoundGraphChordGraphNeighborhoods G pair →
      ∀ (X Y : Option V2.Label)
        (_ : ∀ c : HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y),
          c.val chordStart ∈ interior (collars X Y))
        (input output : HamiltonianChord (pair X Y) (L X) (L Y))
        (v : Strip (pair X Y) input output) (δ : ℝ), 0 < δ → δ < ε →
        ∀ (W : Set Point), IsOpen W → W.Nonempty →
        (∀ w ∈ W, w ∈ openStrip ∧
          (w.2, stripMap v.map w) ∈ chordFlowFreeTarget (roundGraphHeightPairData G φ X Y) (collars X Y) ∧
          stripTimeDerivative (pair X Y) v.map w ≠ 0 ∧
          (𝓝 (w.2, stripMap v.map w)).comap (fun z ↦ (z.2, stripMap v.map z)) ≤ 𝓝 w) →
        Nonempty (RoundGraphRelativeJointCenter G φ (family X Y) a v δ) := by
  obtain ⟨ε, hε, hFred⟩ := exists_roundGraphRelativePair_uniform_fredholm_on_spatialSectionChart G φ
  refine ⟨ε, hε, fun collars family a hRound X Y hCollar input output v δ hδ hδε W hW hWne hFree ↦ ?_⟩
  let pair (X Y : Option V2.Label) := (family X Y).data a
  let hH (X Y : Option V2.Label) := (family X Y).sameHamiltonian a
  let u := HeightGraphStripMap.ofStrip G X Y v
  obtain ⟨T, hT⟩ := exists_heightGraphStripProductTransport_certified G X Y φ u
  obtain ⟨γ, hγ, hBackground⟩ :=
    exists_roundGraphRelativePair_uniform_spatialJetBackground G φ pair hH hRound
  obtain ⟨bg, _, hCompact, hJet⟩ := hBackground X Y input output v T hT (γ / 2)
    (half_pos hγ) (half_lt_self hγ) univ (subset_univ _)
  obtain ⟨N, hN, hChords, hOff⟩ :=
    exists_roundGraphRelativeHilbertPair_frozenOpenChords G φ hCollar
  let A := family X Y
  let e := roundGraphRelativeHilbertPair_chordEquiv G φ A a
  have he (c : HamiltonianChord (pair X Y) (L X) (L Y)) : (e.symm c).val = c.val := by
    have hc := roundGraphRelativeHilbertPair_chordEquiv_val G φ A a (e.symm c)
    change (e (e.symm c)).val = (e.symm c).val at hc
    rw [e.apply_symm_apply] at hc
    exact hc.symm
  have hEnd (t : ChordInterval) : ((t : ℝ), v.map (chordStart, t)) ∈ N ∧
      ((t : ℝ), v.map (chordFinish, t)) ∈ N := by
    rw [v.atOutput, v.atInput]
    simpa only [he] using And.intro (hChords (e.symm output) t) (hChords (e.symm input) t)
  have hFreeze (b : Λ) (q : ℝ × Mₛ) (hq : q ∈ N) :
      (A.data b).complexStructure.tangentEndomorphism q =
        (A.data a).complexStructure.tangentEndomorphism q :=
    (A.frozen b q (hOff q hq)).trans (A.frozen a q (hOff q hq)).symm
  obtain ⟨S, U, hU, hg, hf, hBg, hTube, hMap, hDomain, hReal, region, C, hOpen, hZero, hSub,
      hC, hz, _, hA, hRes, dP, hP, hPAE⟩ :=
    exists_roundGraph_relativeJointSection_of_jetBackground G φ A.data a v T A.jointSmooth
      (roundGraphRelativeHilbertPair_vectorField G φ A) hN hEnd hFreeze δ hδ bg hJet hCompact
  have hF₀ := hFred pair hH hRound X Y input output v δ hδ hδε T hT bg hJet S U hU hg hf hBg hTube hMap
  have hBoth := surjective_roundGraphRelativeJoint_partials G φ A a v T S hTube hMap bg hJet
    U hU hg hf hBg hF₀ dP hPAE hCollar hW hWne hFree
  let Q := StripW1p δ (roundGraphSpatialPlanes G φ u T) 4
  have hAt : ContDiffAt ℝ ∞ C ((0 : Q), a) := hC.contDiffAt
    ((hOpen.prod isOpen_univ).mem_nhds (show ((0 : Q), a) ∈ region ×ˢ univ from ⟨hZero, mem_univ a⟩))
  have hDiff : DifferentiableAt ℝ C ((0 : Q), a) := hAt.differentiableAt (by simp)
  have hInl : HasFDerivAt (fun x : Q ↦ (x, a)) (ContinuousLinearMap.inl ℝ Q Λ) (0 : Q) :=
    hasFDerivAt_prodMk_left (0 : Q) a
  have hInr : HasFDerivAt (fun b : Λ ↦ ((0 : Q), b)) (ContinuousLinearMap.inr ℝ Q Λ) a :=
    hasFDerivAt_prodMk_right (0 : Q) a
  have ha : HasFDerivAt (fun x : Q ↦ C (x, a))
      ((fderiv ℝ C (0, a)).comp (ContinuousLinearMap.inl ℝ Q Λ)) 0 :=
    hDiff.hasFDerivAt.comp 0 hInl
  have hp : HasFDerivAt (fun b : Λ ↦ C (0, b))
      ((fderiv ℝ C (0, a)).comp (ContinuousLinearMap.inr ℝ Q Λ)) a :=
    hDiff.hasFDerivAt.comp a hInr
  have hleft := ha.unique hA
  have hright := hp.unique hP
  have hCo : ((fderiv ℝ C (0, a)).comp (ContinuousLinearMap.inl ℝ Q Λ)).coprod
      ((fderiv ℝ C (0, a)).comp (ContinuousLinearMap.inr ℝ Q Λ)) = fderiv ℝ C (0, a) :=
    ContinuousLinearMap.coprod_comp_inl_inr _
  rw [hleft, hright] at hCo
  let G' (b : Λ) := roundGraphSpatialPrincipal G φ u (A.data b).complexStructure
  let F' (b : Λ) := roundGraphSpatialZerothResidual G φ u (A.data b).complexStructure
  have hG' (b : Λ) : ContDiffOn ℝ ∞ (G' b) (U ×ˢ ball (0 : Fibre) S.radius) :=
    (contDiffOn_roundGraphSpatialPrincipal_family G φ u _ A.jointSmooth).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ ⟨mem_univ b, hDomain h⟩)
  have hF' (b : Λ) : ContDiffOn ℝ ∞ (F' b) (U ×ˢ ball (0 : Fibre) S.radius) :=
    (contDiffOn_roundGraphSpatialZerothResidual_family G φ u _ A.jointSmooth).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ ⟨mem_univ b, hDomain h⟩)
  exact ⟨⟨T, hT, bg, hJet, S, hTube, hMap, U, hU, hBg, hDomain, hG', hF', hReal, region,
    hOpen, hZero, hSub, C, hC, hRes, hz, hleft.symm ▸ hF₀, hCo ▸ hBoth⟩⟩

end JainFirst.Floer.V4
