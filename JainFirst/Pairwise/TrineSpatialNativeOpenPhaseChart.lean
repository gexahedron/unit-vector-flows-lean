module

public import JainFirst.Native.StripPhaseChartAssembly
public import JainFirst.Pairwise.TrineSpatialNativePhaseSlice
public import JainFirst.Pairwise.TrineSpatialInverseCoordinates
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.TrineSpatialSection
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! The fixed physical phase on the same open trine-strip chart. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 140000

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map)) {δ : ℝ}

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square, P)
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "ι" => trineSpatialInclusion
local notation "ν" => (volume.restrict openStrip : Measure Point)

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "feat" => trineSpatialFeatures u.map T
local notation "g" => trineSpatialResidualPrincipal u.map D
local notation "f" => trineSpatialResidualZeroth u.map D
local notation "Native" => Subtype (fun v : Floer.Strip D input output ↦ Floer.Strip.Nonstationary v)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre
local notation "State" => StripW1p δ planes 4

/-- Choose one actual recovery and phase. Restrict the full-state chart
so nearby zeros stay in its recovery ball and have positive phase
slope, and the corresponding sliced zeros embed openly in the literal
native translation quotient. -/
theorem exists_trineSpatialNative_openPhaseChart
    (hu : u.Nonstationary)
    (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (background : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius))
    (hChart : (S.spatialSectionChart background U hU g f hG hF D input output).SectionRealized
      D input output (trineArcBrane false) (trineArcBrane true))
    (N : Set State) (hN : IsOpen N) (hN₀ : 0 ∈ N) (hSub : N ⊆ S.region)
    (r : {b : State // b ∈ N ∧ S.spatialSection background U hU g f hG hF b = 0} → Native)
    (hr : IsOpenEmbedding r) (hrMap : ∀ b, (r b).val.map = S.map b.val)
    (hr₀ : ∃ b, b.val = 0 ∧ (r b).val = u) :
    let c : StripSectionChart D input output 4 δ := S.spatialSectionChart background U hU g f hG hF D input output
    ∃ (ρ : ℝ) (UQ : Set Features) (Q : Features × Ambient → Fibre),
      0 < ρ ∧ IsOpen UQ ∧ range feat ⊆ UQ ∧ ContDiffOn ℝ ∞ Q (UQ ×ˢ ball (0 : Ambient) ρ) ∧
      (∀ q : Square, Q (feat q, 0) = 0) ∧
      (∀ (q : Square) (y : P), ‖ι y - ι (u.map q)‖ < ρ →
        let x := Q (feat q, ι y - ι (u.map q))
        x ∈ ball (0 : Fibre) (S.radius / 2) ∧
          trineSpatialCompactTube u.map T (q, x) = y) ∧
      ∃ (slice : State →L[ℝ] ℝ) (K : Point × Ambient → ℝ),
        ContDiff ℝ ∞ K ∧
        let F := fun (a : ℝ) (m : Maps) ↦ JainFirst.Analysis.stripShiftIntegral K (1, 0) (ι ∘ stripMap m) a
        (∀ b ∈ S.region, (∀ z : Point, ‖ι (stripMap (S.map b) z) - ι (stripMap u.map z)‖ < ρ / 2) →
          F 0 (S.map b) = slice b) ∧
        ∃ N' : Set State, IsOpen N' ∧ 0 ∈ N' ∧ N' ⊆ N ∧
          (c.restrict N').SectionRealized D input output (trineArcBrane false) (trineArcBrane true) ∧
          ∃ r' : {b : State // b ∈ N' ∧ c.sectionMap b = 0} → Native,
            IsOpenEmbedding r' ∧
            (∀ b : {b : State // b ∈ N' ∧ c.sectionMap b = 0}, (r' b).val.map = S.map b.val) ∧
            (∃ b : {b : State // b ∈ N' ∧ c.sectionMap b = 0}, b.val = 0 ∧ (r' b).val = u) ∧
            (∀ b : {b : State // b ∈ N' ∧ c.sectionMap b = 0},
              dist (S.map b.val) u.map < ρ / 2 ∧
                0 < deriv (fun a ↦ F a (S.map b.val)) 0) ∧
            IsOpenEmbedding (fun b : {b : slice.ker // b.val ∈ N' ∧ c.sectionMap b.val = 0} ↦
              NativeInterface.V2.stripPoint D input output (r' ⟨b.val.val, b.property⟩)) := by
  let c : StripSectionChart D input output 4 δ := S.spatialSectionChart background U hU g f hG hF D input output
  obtain ⟨ρ, UQ, Q, hρ, hUQ, hFeat, hQ, hQ₀, hRecover⟩ :=
    exists_trineSpatialInverseCoordinates u.map T (half_pos S.radius_pos)
  have hWide (q : Square) (y : P) (hy : ‖ι y - ι (u.map q)‖ < ρ) :
      Q (feat q, ι y - ι (u.map q)) ∈ ball (0 : Fibre) S.radius ∧
        trineSpatialCompactTube u.map T (q, Q (feat q, ι y - ι (u.map q))) = y :=
    ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecover q y hy).1, (hRecover q y hy).2⟩
  obtain ⟨slice, K, hK, _, hF₀, hFDeriv, hFC, hDC, _, hRead⟩ :=
    exists_trineSpatialAveragedPhase u T S hTube hu hρ UQ hUQ hFeat Q hQ hQ₀ hWide
  let F (a : ℝ) (m : Maps) := JainFirst.Analysis.stripShiftIntegral K (1, 0) (ι ∘ stripMap m) a
  have hFDeriv' : HasDerivAt (fun a ↦ F a u.map) 1 0 := hFDeriv
  have hD₀ : 0 < deriv (fun a ↦ F a u.map) 0 := by
    rw [hFDeriv'.deriv]
    exact zero_lt_one
  have hShift (a : ℝ) (m : Maps) : F a m = F 0 (compactStripShift a m) :=
    stripShiftIntegral_compactStripShift ι K m a
  let O : Set Maps := ball u.map (ρ / 2)
  have hClose (m : Maps) (hm : m ∈ O) (z : Point) :
      ‖ι (stripMap m z) - ι (stripMap u.map z)‖ < ρ / 2 := by
    let q : Square := (stripParameter z.1, chordParameter z.2)
    change ‖ι (m q) - ι (u.map q)‖ < _
    exact (trineSpatialInclusion_norm_sub_le _ _).trans_lt
      (((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist m u.map)) q).trans_lt
        (mem_ball.mp hm))
  have hReadO (b : State) (hb : b ∈ N) (hm : c.map b ∈ O) : F 0 (c.map b) = slice b :=
    hRead b (hSub hb) (hClose (S.map b) hm)
  obtain ⟨b₀, hb₀, hru⟩ := hr₀
  let native : Native := ⟨u, hu⟩
  have hCenter : ∃ b, b.val = 0 ∧ r b = native := ⟨b₀, hb₀, Subtype.ext hru⟩
  obtain ⟨N', hN', hN'₀, hN'N, hChart', r', hr', hMap', hr'₀, hLocal, hQuotient⟩ :=
    c.exists_restrict_openPhaseSlice D input output hChart native N hN hN₀ hSub
      (S.continuousOn_map.mono hSub) r hr hrMap hCenter slice F hFC hDC
      hF₀ hD₀ hShift O isOpen_ball (mem_ball_self (half_pos hρ)) hReadO
  refine ⟨ρ, UQ, Q, hρ, hUQ, hFeat, hQ, hQ₀, hRecover, slice, K, hK, hRead,
    N', hN', hN'₀, hN'N, hChart', r', hr', hMap', ?_, hLocal, hQuotient⟩
  obtain ⟨b, hb, hv⟩ := hr'₀
  exact ⟨b, hb, congrArg Subtype.val hv⟩

end JainFirst.Pairwise.TrineAmbient
