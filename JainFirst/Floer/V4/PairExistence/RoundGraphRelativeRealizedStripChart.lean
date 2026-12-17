module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialOpenPhaseChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialOpenImage
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLocalCoverage
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationOrbit
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialShiftOrbit
public import JainFirst.Native.StripCenterRegularNeighborhood
public import JainFirst.Native.StripQuotientChartAssembly
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReverseTrace
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-! Realize the native quotient chart at a regular relative graph strip. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square, P)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "ι" => sphereProductInclusion D
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The genuine central Fredholm surjectivity of a realized spatial section
suffices to build the full native nonstationary quotient chart. The same
fixed recovery supplies the phases and the actual translation jets at
all nearby zeros. The admissible weight interval is chosen before the
relative pair family. -/
theorem exists_roundGraphRelativePair_uniform_realizedStripChart_of_centerRegular :
    ∃ γ > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (hu : u.Nonstationary),
      let v := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ v
      let A := pair X Y
      ∀ (T : StripProductTransport w)
        (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix)
        (δ : ℝ), 0 < δ → δ < γ →
        let planes := roundGraphSpatialPlanes G φ v T
        let g := roundGraphSpatialPrincipal G φ v A.complexStructure
        let f := roundGraphSpatialZerothResidual G φ v A.complexStructure
        ∀ (S : SpatialStripTube Iₛ (M := P) δ planes)
          (_ : S.compactTube = roundGraphSpatialCompactTube G φ v T)
          (_ : S.map 0 = u.map)
          (background : Point →ᵇ Jets)
          (_ : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ v T z)
          (U : Set Jets) (hU : IsOpen U)
          (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
          (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius))
          (_ : background ∈ boundedCompositionDomain U),
          let c := S.spatialSectionChart background U hU g f hG hF A input output
          let D₀ := S.spatialLinearization background U hU g f hG hF
          c.SectionRealized A input output (B X) (B Y) → D₀.IsFredholm → Surjective D₀ →
          ∃ N : Set (StripW1p δ planes 4), IsOpen N ∧ 0 ∈ N ∧ N ⊆ S.region ∧
            ∃ C : StripChart A input output 4 δ, C.toStripSectionChart = c.restrict N ∧
              C.Realized A input output (B X) (B Y) ∧
              NativeInterface.V2.stripPoint A input output ⟨u, hu⟩ ∈ C.quotientChart.target := by
  obtain ⟨γ, hγ, hEnd⟩ := exists_roundGraphReferencePair_uniform_ambientChordJets G φ
  refine ⟨γ, hγ, ?_⟩
  intro pair hH hRound X Y input output u hu
  dsimp only
  intro T hCert δ hδ hδγ S hTube hMap₀ background hJet U hU hG hF hBackground hChart hFred hSurj
  let v := HeightGraphStripMap.ofStrip G X Y u
  let A := pair X Y
  let g := roundGraphSpatialPrincipal G φ v A.complexStructure
  let f := roundGraphSpatialZerothResidual G φ v A.complexStructure
  let c := S.spatialSectionChart background U hU g f hG hF A input output
  let D₀ := S.spatialLinearization background U hU g f hG hF
  let W := StripW1p δ (roundGraphSpatialPlanes G φ v T) 4
  let sec := c.sectionMap
  let rate := (δ + γ) / 2
  have hδrate : δ < rate := by dsimp [rate]; linarith
  have hrateγ : rate < γ := by dsimp [rate]; linarith
  have hEnds := fun y : Strip A input output ↦
    hEnd pair hH hRound X Y input output y rate (hδ.trans hδrate) hrateγ
  have hFD₀ : HasFDerivAt c.sectionMap D₀ 0 :=
    S.spatialSection_hasFDerivAt_zero background U hU g f hG hF hBackground
  obtain ⟨Nreg, hNreg, hNreg₀, _, hReg⟩ := c.exists_open_regular_neighborhood_of_center
    hChart S.zero_mem_region (hFD₀.fderiv.symm ▸ hFred) (hFD₀.fderiv.symm ▸ hSurj)
  have hCoverage := exists_roundGraphSpatialTube_native_map_ball G φ A u T hδrate
    S hTube background hJet hEnds
  obtain ⟨N, hN, hN₀, hNSub, _, _, r, hr, _, hrMap, hr₀⟩ :=
    exists_roundGraphRelativeSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
      G φ pair hH hRound X Y input output u T hCert hu hδ S hTube hMap₀ background hJet
      U hU hG hF hBackground hFred Nreg hNreg hNreg₀ hCoverage
  obtain ⟨central, _, hCentralRaw, hCentral, _, _⟩ :=
    exists_roundGraphSpatialTranslationOrbit_of_ambientChordJets G φ A (hH X Y) u hu T
      hδrate (hEnds u) S hTube background U hU hBackground hJet hG hF hChart
  obtain ⟨ρ, UQ, Q, hρ, hUQ, hFeature, hQ, _, hRecover, slice, K, _, _, hPhaseRead,
      N', hN', hN'₀, hN'N, hRealized, r', hr', hr'Map, hr'₀, hLocal, hQuotient⟩ :=
    exists_roundGraphSpatial_openPhaseChart G φ A u T hu hδ.le S hTube background U hU hG hF
      hChart central hCentral hCentralRaw N hN hN₀ (fun _ hb ↦ (hNSub hb).2) r hr hrMap hr₀
  have hN'S : N' ⊆ S.region := fun _ hb ↦ (hNSub (hN'N hb)).2
  let Z : Set W := {x | x ∈ N' ∧ sec x = 0}
  let phase (a : ℝ) (m : Maps) := stripShiftIntegral K (1, 0) (ι ∘ stripMap m) a
  let feat := roundGraphSpatialFeatures G φ v T
  have hWide (q : Square) (y : P) (hy : ‖ι y - ι (u.map q)‖ < ρ) :
      Q (feat q, ι y - ι (u.map q)) ∈ ball (0 : Fibre) S.radius ∧
        roundGraphSpatialCompactTube G φ v T (q, Q (feat q, ι y - ι (u.map q))) = y :=
    ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecover q y hy).1, (hRecover q y hy).2⟩
  have hClose (b : Z) (z : Point) :
      ‖ι (stripMap (S.map b.val) z) - ι (stripMap u.map z)‖ < ρ / 2 := by
    let q : Square := (stripParameter z.1, chordParameter z.2)
    change ‖ι (S.map b.val q) - ι (u.map q)‖ < _
    rw [← dist_eq_norm, roundGraphInclusion_dist]
    exact ((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (S.map b.val) u.map)) q).trans_lt
      (hLocal b).1
  have hPhase (b : Z) : phase 0 (r' b).val.map = slice b.val := by
    rw [hr'Map]
    exact hPhaseRead b.val (hN'S b.property.1) (hClose b)
  let c' := c.restrict N'
  have hSmooth : ContDiffOn ℝ ∞ sec N' := by
    have h := hRealized
    unfold StripSectionChart.SectionRealized at h
    obtain ⟨_, _, _, _, _, _, _, hs, _⟩ := h
    exact hs
  have hOrbit (x : W) (hx : x ∈ N') (hz : sec x = 0) :
      ∃ o : W, (o.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ S.frame x z (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap (S.map x)) z (1, 0))) ∧
        slice o ≠ 0 ∧ (fderiv ℝ sec x) o = 0 := by
    let b : Z := ⟨x, hx, hz⟩
    let Dx := fderiv ℝ sec x
    have hDx : HasFDerivAt sec Dx x :=
      ((hSmooth x hx).contDiffAt (hN'.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt
    obtain ⟨o, hRaw, hKernel, hSlope⟩ :=
      exists_roundGraphSpatialShiftOrbit G φ A u T hδ.le hδrate hEnds
        S hTube background hJet hρ UQ hUQ hFeature Q hQ hWide N' hN'S sec
        r' hr' hr'Map (fun b z _ ↦ (hClose b z).le) slice K hPhase b Dx hDx
    have hSlope' : deriv (fun a ↦ phase a (S.map x)) 0 = slice o := by
      have h := hSlope.deriv
      rwa [hr'Map b] at h
    have hNonzero : slice o ≠ 0 := ne_of_gt (hSlope' ▸ (hLocal b).2)
    exact ⟨o, hRaw, hNonzero, hKernel⟩
  let repr (b : {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0}) := r' ⟨b.val.val, b.property⟩
  let native : {w : Strip A input output // w.Nonstationary} := ⟨u, hu⟩
  have hCenter : native ∈ range repr := by
    obtain ⟨b, hb, hbu⟩ := hr'₀
    have hz : sec 0 = 0 := hb ▸ b.property.2
    let b₀ : {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0} := ⟨0, hN'₀, hz⟩
    have he : (⟨b₀.val.val, b₀.property⟩ : Z) = b := Subtype.ext hb.symm
    exact ⟨b₀, Subtype.ext (show (r' ⟨b₀.val.val, b₀.property⟩).val = u by rw [he]; exact hbu)⟩
  obtain ⟨C, hC, hReal, hTarget⟩ :=
    c'.exists_realized_stripChart_of_open_embedding A input output slice hRealized native repr hCenter
      (fun b ↦ hr'Map ⟨b.val.val, b.property⟩) hQuotient hOrbit
      (fun x hx _ ↦ hReg x (hNSub (hN'N hx)).1)
  exact ⟨N', hN', hN'₀, hN'S, C, hC, hReal, hTarget⟩

end JainFirst.Floer.V4
