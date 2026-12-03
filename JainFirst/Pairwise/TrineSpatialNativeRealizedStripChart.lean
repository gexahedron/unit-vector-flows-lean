module

public import JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart
public import JainFirst.Pairwise.TrineSpatialNativeShiftOrbit
public import JainFirst.Native.StripCenterRegularNeighborhood
public import JainFirst.Native.StripQuotientChartAssembly
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-! Realize the native quotient chart at a regular native trine strip. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square, P)
local notation "Jets" => TrineSpatialJetFeatures
local notation "ι" => trineSpatialInclusion
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ rate : ℝ}

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "g" => trineSpatialResidualPrincipal u.map D
local notation "f" => trineSpatialResidualZeroth u.map D
local notation "W" => StripW1p δ planes 4
local notation "Native" => Subtype (fun v : Strip D input output ↦ Floer.Strip.Nonstationary v)

/-- The actual central Fredholm surjectivity and native full-state chart
coverage construct a realized chart for the original translation quotient.
The physical translation derivative is proved at every nearby zero in the
same weighted tube; no sliced quotient or orbit realization is assumed. -/
theorem exists_trineSpatialNative_realizedStripChart_of_centerRegular
    (hu : u.Nonstationary) (hδ : 0 ≤ δ) (hRate : δ < rate)
    (hEnds : ∀ (y : Strip D input output) (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ s t, t ∈ Icc (0 : ℝ) 1 → (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap y.map z) -
          ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|))
    (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius))
    (hBackground : background ∈ boundedCompositionDomain U)
    (hChart : (S.spatialSectionChart background U hU g f hG hF D input output).SectionRealized
      D input output (trineArcBrane false) (trineArcBrane true))
    (hFred : (S.spatialLinearization background U hU g f hG hF).IsFredholm)
    (hSurj : Surjective (S.spatialLinearization background U hU g f hG hF))
    (hOpen : ∀ N₀ : Set W, IsOpen N₀ → 0 ∈ N₀ →
      ∃ N : Set W, IsOpen N ∧ 0 ∈ N ∧ N ⊆ N₀ ∩ S.region ∧
        ∃ r : {b : W // b ∈ N ∧ S.spatialSection background U hU g f hG hF b = 0} → Native,
          IsOpenEmbedding r ∧ (∀ b, (r b).val.map = S.map b.val) ∧
            ∃ b, b.val = 0 ∧ (r b).val = u) :
    let c := S.spatialSectionChart background U hU g f hG hF D input output
    ∃ N : Set W, IsOpen N ∧ 0 ∈ N ∧ N ⊆ S.region ∧
      ∃ C : StripChart D input output 4 δ, C.toStripSectionChart = c.restrict N ∧
        C.Realized D input output (trineArcBrane false) (trineArcBrane true) ∧
        NativeInterface.V2.stripPoint D input output ⟨u, hu⟩ ∈ C.quotientChart.target := by
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  let D₀ := S.spatialLinearization background U hU g f hG hF
  let sec := c.sectionMap
  have hFD₀ : HasFDerivAt c.sectionMap D₀ 0 :=
    S.spatialSection_hasFDerivAt_zero background U hU g f hG hF hBackground
  obtain ⟨Nreg, hNreg, hNreg₀, _, hReg⟩ := c.exists_open_regular_neighborhood_of_center
    hChart S.zero_mem_region (hFD₀.fderiv.symm ▸ hFred) (hFD₀.fderiv.symm ▸ hSurj)
  obtain ⟨N, hN, hN₀, hNSub, r, hr, hrMap, hr₀⟩ := hOpen Nreg hNreg hNreg₀
  obtain ⟨ρ, UQ, Q, hρ, hUQ, hFeature, hQ, _, hRecover, slice, K, _, hPhaseRead,
      N', hN', hN'₀, hN'N, hRealized, r', hr', hr'Map, hr'₀, hLocal, hQuotient⟩ :=
    exists_trineSpatialNative_openPhaseChart u T hu S hTube background U hU hG hF
      hChart N hN hN₀ (fun _ hb ↦ (hNSub hb).2) r hr hrMap hr₀
  have hN'S : N' ⊆ S.region := fun _ hb ↦ (hNSub (hN'N hb)).2
  let Z : Set W := {x | x ∈ N' ∧ sec x = 0}
  let phase (a : ℝ) (m : Maps) := stripShiftIntegral K (1, 0) (ι ∘ stripMap m) a
  let feat := trineSpatialFeatures u.map T
  have hWide (q : Square) (y : P) (hy : ‖ι y - ι (u.map q)‖ < ρ) :
      Q (feat q, ι y - ι (u.map q)) ∈ ball (0 : Fibre) S.radius ∧
        trineSpatialCompactTube u.map T (q, Q (feat q, ι y - ι (u.map q))) = y :=
    ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecover q y hy).1, (hRecover q y hy).2⟩
  have hClose (b : Z) (z : Point) :
      ‖ι (stripMap (S.map b.val) z) - ι (stripMap u.map z)‖ < ρ / 2 := by
    let q : Square := (stripParameter z.1, chordParameter z.2)
    change ‖ι (S.map b.val q) - ι (u.map q)‖ < _
    exact (trineSpatialInclusion_norm_sub_le _ _).trans_lt
      (((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (S.map b.val) u.map)) q).trans_lt
        (hLocal b).1)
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
      exists_trineSpatialNativeShiftOrbit u T hδ hRate hEnds
        S hTube background hJet hρ UQ hUQ hFeature Q hQ hWide N' hN'S sec
        r' hr' hr'Map (fun b z _ ↦ (hClose b z).le) slice K hPhase b Dx hDx
    have hSlope' : deriv (fun a ↦ phase a (S.map x)) 0 = slice o := by
      have h := hSlope.deriv
      rwa [hr'Map b] at h
    have hNonzero : slice o ≠ 0 := ne_of_gt (hSlope' ▸ (hLocal b).2)
    exact ⟨o, hRaw, hNonzero, hKernel⟩
  let repr (b : {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0}) := r' ⟨b.val.val, b.property⟩
  let native : {w : Strip D input output // w.Nonstationary} := ⟨u, hu⟩
  have hCenter : native ∈ range repr := by
    obtain ⟨b, hb, hbu⟩ := hr'₀
    have hz : sec 0 = 0 := hb ▸ b.property.2
    let b₀ : {b : slice.ker // b.val ∈ N' ∧ sec b.val = 0} := ⟨0, hN'₀, hz⟩
    have he : (⟨b₀.val.val, b₀.property⟩ : Z) = b := Subtype.ext hb.symm
    exact ⟨b₀, Subtype.ext (show (r' ⟨b₀.val.val, b₀.property⟩).val = u by rw [he]; exact hbu)⟩
  obtain ⟨C, hC, hReal, hTarget⟩ :=
    c'.exists_realized_stripChart_of_open_embedding D input output slice hRealized native repr hCenter
      (fun b ↦ hr'Map ⟨b.val.val, b.property⟩) hQuotient hOrbit
      (fun x hx _ ↦ hReg x (hNSub (hN'N hx)).1)
  exact ⟨N', hN', hN'₀, hN'S, C, hC, hReal, hTarget⟩

end JainFirst.Pairwise.TrineAmbient
