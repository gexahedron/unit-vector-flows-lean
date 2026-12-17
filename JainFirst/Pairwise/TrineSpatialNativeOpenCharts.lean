module

public import JainFirst.Pairwise.TrineSpatialNativeOpenImage
public import JainFirst.Pairwise.TrineSpatialNativeLocalCoverage
public import JainFirst.Pairwise.TrineSpatialHeightFamilyIndex
public import JainFirst.NativeInterface.V2.StripSectionChartRestriction
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.Strip

/-!
# Open native trine charts on a common family interval

The interval is fixed before the compatible datum. Each original
Fredholm section can be restricted inside an arbitrary state neighborhood
so that its zero set maps homeomorphically onto a literal open ball in
the native nonstationary strip space. The full-state realization and
the physical derivative refer to the same tube throughout.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "B" => trineArcBrane
local notation "J₀" => triangleProductStructure

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- One interval works for every locally round compatible datum with the
prescribed first-height Hamiltonian. No native coverage premise is used. -/
theorem exists_trineHeight_family_uniform_open_spatialSectionCharts
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace Iₛ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary → ∀ δ : ℝ, 0 < δ → δ < κ →
      ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
        ∃ background : Point →ᵇ Jets,
          (∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt u.map T z) ∧
          let planes := trineSpatialPlanes u.map T (trineSpatialStripEdges u)
          let g := trineSpatialResidualPrincipal u.map D
          let f := trineSpatialResidualZeroth u.map D
          ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
            (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
            (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
            background ∈ boundedCompositionDomain U ∧
            S.compactTube = trineSpatialCompactTube u.map T ∧ S.map 0 = u.map ∧
            (∀ (b : StripW1p δ planes 4) (t : ChordInterval),
              S.map b (chordStart, t) = u.map (chordStart, t) ∧
                S.map b (chordFinish, t) = u.map (chordFinish, t)) ∧
            let c := S.spatialSectionChart background U hU g f hG hF D input output
            c.SectionRealized D input output (B false) (B true) ∧
            HasFDerivAt c.sectionMap (S.spatialLinearization background U hU g f hG hF) 0 ∧
            (S.spatialLinearization background U hU g f hG hF).IsFredholm ∧
            ∀ N₀ : Set (StripW1p δ planes 4), IsOpen N₀ → 0 ∈ N₀ →
              ∃ N : Set (StripW1p δ planes 4), IsOpen N ∧ 0 ∈ N ∧ N ⊆ N₀ ∩ S.region ∧
                (c.restrict N).SectionRealized D input output (B false) (B true) ∧
                ∃ ρ > (0 : ℝ), ∃ r : {b : StripW1p δ planes 4 // b ∈ N ∧ c.sectionMap b = 0} →
                    {w : Strip D input output // w.Nonstationary},
                  IsOpenEmbedding r ∧ range r = {w | dist w.val.map u.map < ρ} ∧
                    (∀ b, (r b).val.map = S.map b.val) ∧
                    ∃ b, b.val = 0 ∧ (r b).val = u := by
  obtain ⟨κF, hκF, hIndex⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  obtain ⟨κC, hκC, hCovered⟩ :=
    exists_trineHeight_family_uniform_spatialLocalCoverage ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  refine ⟨min κF κC, lt_min hκF hκC,
    fun D hH hRound input output u hu δ hδ hδκ ↦ ?_⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨_, _, hSection, _, _, _⟩ := hIndex D hH hRound δ hδ
    (hδκ.trans_le (min_le_left _ _)) input output u u T T hCert hCert
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hEnds,
    hRealized, hFD, hFred, _⟩ := hSection
  refine ⟨T, hCert, background, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEnds,
    hRealized, hFD, hFred, ?_⟩
  intro N₀ hN₀ hN₀₀
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  have hγ₂ : 0 < γ / 2 := half_pos hγ
  have hDec := hDecay D hH hRound input output u (γ / 2) hγ₂ (half_lt_self hγ)
  have hCover := hCovered D hH hRound input output u T δ hδ
    (hδκ.trans_le (min_le_right _ _)) S hTube background hJet
  obtain ⟨N, hN, hN₀', hSub, ρ, hρ, r, hEmb, hRange, hMap', hCenter⟩ :=
    exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
      u T S hu hTube hMap hCert hγ₂ hDec a ha hδ background hJet U hU hG hF hBg
      hFred N₀ hN₀ hN₀₀ hCover
  exact ⟨N, hN, hN₀', hSub, hRealized.restrict hN (fun _ hx ↦ (hSub hx).2),
    ρ, hρ, r, hEmb, hRange, hMap', hCenter⟩

end JainFirst.Pairwise.TrineAmbient
