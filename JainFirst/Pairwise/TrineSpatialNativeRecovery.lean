module

public import JainFirst.Pairwise.TrineSpatialWeightedCoverage
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Native.StripAnalysis.DifferenceDecay
import all JainFirst.Floer.Strip
import all JainFirst.Native.BlockF2TraceBound

/-! Native map neighborhoods in the original weighted trine tube. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "ι" => trineSpatialInclusion
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- The common chord cancels in the original ambient first jet. No norm
closeness or smallness assumption is needed for this decay statement. -/
theorem exists_trineSpatialAmbientDifference_firstJet_decay
    (u w : Strip D input output) (rate : ℝ)
    (huEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|))
    (hwEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap w.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|)) :
    let e := fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖ ≤ C * Real.exp (-rate * |z.1|) := by
  let f := ι ∘ stripMap w.map
  let g := ι ∘ stripMap u.map
  let ends (out : Bool) (z : Point) :=
    ι ((if out then output else input).val (chordParameter z.2))
  have hf : ContDiffOn ℝ ∞ f closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn w.smooth).contDiffOn
  have hg : ContDiffOn ℝ ∞ g closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn u.smooth).contDiffOn
  have hends : ∀ out, ContDiffOn ℝ ∞ (ends out) closedStrip := by
    intro out
    have hc : ContDiffOn ℝ ∞
        (fun t : ℝ ↦ ι ((if out then output else input).val (chordParameter t))) Width :=
      (contMDiff_trineSpatialInclusion.comp_contMDiffOn
        (if out then output else input).property.2.2.1).contDiffOn
    exact hc.comp contDiffOn_snd (fun _ hz ↦ hz)
  apply exists_strip_firstJet_decay_of_jets (f - g) rate
  apply exists_stripDifference_jet_decay f g ends hf hg hends rate
  · intro out k
    obtain ⟨C, R, hC, hR, h⟩ := hwEnd out k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ h z.1 z.2 hz hs⟩
  · intro out k
    obtain ⟨C, R, hC, hR, h⟩ := huEnd out k
    exact ⟨C, R, hC, hR, fun z hz hs ↦ h z.1 z.2 hz hs⟩

variable (u : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "a" => trineSpatialFeatures u.map T
local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)

/-- Smoothness holds on the original closed strip, through both brane edges. -/
theorem contDiffOn_trineSpatialNativeRecovery_comp
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hKU : range a ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e closedStrip)
    (hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2) :
    ContDiffOn ℝ ∞ (fun z ↦ Q (χ z, e z)) closedStrip := by
  exact hQ.comp ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).prodMk he)
    (fun z hz ↦ ⟨hKU (mem_range_self (stripParameter z.1, chordParameter z.2)),
      mem_ball_zero_iff.mpr ((hsmall z hz).trans_lt (by linarith))⟩)

/-- Actual inverse coordinates have the first-jet size of the ambient
displacement. The formula only needs to vanish at the actual centre features. -/
theorem exists_trineSpatialNativeRecovery_firstJet_bound
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U)
    (hKU : range a ⊆ U) (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e closedStrip)
    (hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2)
    (hzero : ∀ s : Square, Q (a s, 0) = 0)
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, b z = trineSpatialResidualJetAt u.map T z) :
    let ξ := fun z ↦ Q (χ z, e z)
    ∃ C > (0 : ℝ), ∀ z ∈ closedStrip,
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          C * (‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖) := by
  let ξ := fun z ↦ Q (χ z, e z)
  let K := range a
  have hK : IsCompact K := isCompact_range (trineSpatialFeatures u.map T).continuous
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_comp_firstJet_bound
    Q U hU hρ hQ K hK hKU (r := ρ / 2) (A := 2 * ‖b‖)
    (by positivity) (by linarith) (by positivity) closedStrip uniqueDiffOn_closedStrip χ e
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).of_le (by simp)) (he.of_le (by simp))
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2)) hsmall
    (fun _ hz ↦ norm_fderivWithin_trineSpatialResidualFeatureMap_le u.map T b hJet hz)
  have heq : EqOn (fun z ↦ Q (χ z, e z) - Q (χ z, 0)) ξ closedStrip := by
    intro z _
    have hz₀ : Q (χ z, 0) = 0 := hzero (stripParameter z.1, chordParameter z.2)
    simp only [hz₀, sub_zero, ξ]
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have h₀ := hbound z hz (1, 0) (by simp)
  have h₁ := hbound z hz (0, 1) (by simp)
  have hz₀ : Q (χ z, 0) = 0 := hzero (stripParameter z.1, chordParameter z.2)
  rw [hz₀, sub_zero, fderivWithin_congr' heq hz] at h₀ h₁
  change ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
    fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤ _
  change max ‖ξ z‖ (max ‖fderivWithin ℝ ξ closedStrip z (1, 0)‖
    ‖fderivWithin ℝ ξ closedStrip z (0, 1)‖) ≤ _
  exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h₀)
    (max_le ((le_add_of_nonneg_left (norm_nonneg _)).trans h₀)
      ((le_add_of_nonneg_left (norm_nonneg _)).trans h₁))

/-- The actual inverse tube coordinates give a regional weighted state
with precisely the original native map. The geometric boundary trace and
ambient decay are stated explicitly for composition with their separate proofs. -/
theorem exists_trineSpatialNativeRecovery_state (w : Strip D input output)
    {δ rate ρ : ℝ} (hrate : δ < rate) (hρ : 0 < ρ)
    (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (U : Set Features) (hU : IsOpen U) (hKU : range a ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hzero : ∀ s : Square, Q (a s, 0) = 0)
    (hRecovery : ∀ (s : Square) (y : P), ‖ι y - ι (u.map s)‖ < ρ →
      let x := Q (a s, ι y - ι (u.map s))
      x ∈ ball (0 : Fibre) (S.radius / 2) ∧
        trineSpatialCompactTube u.map T (s, x) = y)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z = trineSpatialResidualJetAt u.map T z)
    (hsmall : ∀ z ∈ closedStrip, ‖(fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)) z‖ ≤ ρ / 2)
    (hplanes : ∀ s, Q (χ (s, 0), (ι (stripMap w.map (s, 0)) - ι (stripMap u.map (s, 0)))) ∈ planes false s ∧
      Q (χ (s, 1), (ι (stripMap w.map (s, 1)) - ι (stripMap u.map (s, 1)))) ∈ planes true s)
    (hDecay : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ι (stripMap w.map z) - ι (stripMap u.map z))‖ + ‖fderivWithin ℝ (fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)) closedStrip z‖ ≤ C * Real.exp (-rate * |z.1|)) :
    ∃ b : StripW1p δ planes 4, b ∈ S.region ∧ S.map b = w.map ∧
      ∀ z ∈ closedStrip, S.fullBoundedValue b z = Q (χ z, ι (stripMap w.map z) - ι (stripMap u.map z)) := by
  let e := fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)
  let ξ := fun z : Point ↦ Q (χ z, e z)
  have he : ContDiffOn ℝ ∞ e closedStrip :=
    ((contMDiff_trineSpatialInclusion.comp_contMDiffOn w.smooth).contDiffOn).sub
      ((contMDiff_trineSpatialInclusion.comp_contMDiffOn u.smooth).contDiffOn)
  have hξ : ContDiffOn ℝ ∞ ξ closedStrip :=
    contDiffOn_trineSpatialNativeRecovery_comp u T hρ U hKU Q hQ e he hsmall
  obtain ⟨B, hB, hBound⟩ := exists_trineSpatialNativeRecovery_firstJet_bound
    u T hρ U hU hKU Q hQ e he hsmall hzero background hJet
  obtain ⟨C, R, _, _, hD⟩ := hDecay
  have hdec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          (B * C) * Real.exp (-(rate * |z.1|)) := by
    intro z hz hR
    calc
      _ ≤ B * (‖(ι (stripMap w.map z) - ι (stripMap u.map z))‖ + ‖fderivWithin ℝ (fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)) closedStrip z‖) := hBound z hz
      _ ≤ B * (C * Real.exp (-rate * |z.1|)) := mul_le_mul_of_nonneg_left (hD z hz hR) hB.le
      _ = _ := by rw [neg_mul, mul_assoc]
  have hRecovered (z : Point) (hz : z ∈ closedStrip) :
      ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧ S.tube (z, ξ z) = stripMap w.map z := by
    have h := hRecovery (stripParameter z.1, chordParameter z.2) (stripMap w.map z)
      ((hsmall z hz).trans_lt (by linarith))
    change ξ z ∈ ball (0 : Fibre) (S.radius / 2) ∧
      trineSpatialCompactTube u.map T
        ((stripParameter z.1, chordParameter z.2), ξ z) = stripMap w.map z at h
    rw [← hTube, S.compactTube_pullback] at h
    exact h
  obtain ⟨b, hb, hraw, hvalue⟩ := S.exists_regional_state_of_exp_decay hrate
    (r := S.radius / 2) (half_pos S.radius_pos).le (by linarith [S.radius_pos]) ξ hξ hplanes
    (fun z hz ↦ (mem_ball_zero_iff.mp (hRecovered z hz).1).le) hdec
  exact ⟨b, hb, S.map_eq_of_smooth_representative b hb ξ hξ hraw w.map
    (fun z hz ↦ (hRecovered z hz).2), hvalue⟩

/-- Every sufficiently close actual native strip is represented in the
same completed tube region. Closeness is only in the native map topology;
the weighted state and its genuine boundary traces are constructed. -/
theorem exists_trineSpatialTube_native_map_ball
    {δ rate : ℝ} (hrate : δ < rate)
    (S : SpatialStripTube Iₛ (M := P) δ
      (planes))
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (background : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, background z =
      trineSpatialResidualJetAt u.map T z)
    (hEnd : ∀ (w : Strip D input output) (out : Bool) (k : ℕ),
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
        (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap w.map z) -
          ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
            C * Real.exp (-rate * |s|)) :
    ∃ ε > (0 : ℝ), ∀ w : Strip D input output, dist w.map u.map < ε →
      ∃ b : StripW1p δ (planes) 4,
        b ∈ S.region ∧ S.map b = w.map := by
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hzero, hRecovery⟩ :=
    exists_trineSpatialInverseCoordinates u.map T (half_pos S.radius_pos)
  have hWide : ∀ (q : Square) (y : P), ‖ι y - ι (u.map q)‖ < ρ →
      Q (a q, ι y - ι (u.map q)) ∈ ball (0 : Fibre) S.radius ∧
      trineSpatialCompactTube u.map T (q, Q (a q, ι y - ι (u.map q))) = y := by
    intro q y hy
    exact ⟨ball_subset_ball (half_le_self S.radius_pos.le) (hRecovery q y hy).1,
      (hRecovery q y hy).2⟩
  obtain ⟨ε₀, hε₀, _, hTrace⟩ := exists_trineSpatialRecovery_boundary_radius
    u.map T (trineSpatialStripEdges u) S hTube hρ Q hKU hQ.continuousOn hzero hWide
  let ε := min (ρ / 2) ε₀
  have hε : 0 < ε := lt_min (half_pos hρ) hε₀
  refine ⟨ε, hε, fun w hw ↦ ?_⟩
  let e := fun z : Point ↦ ι (stripMap w.map z) - ι (stripMap u.map z)
  have hDist (x y : P) : ‖ι x - ι y‖ = dist x y := by
    rw [← dist_eq_norm, trineSpatialInclusion_dist]
  have hClose (q : Square) : ‖ι (w.map q) - ι (u.map q)‖ < ε := by
    rw [hDist]
    exact ((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist w.map u.map)) q).trans_lt hw
  have hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2 :=
    fun z _ ↦ (hClose (stripParameter z.1, chordParameter z.2)).le.trans (min_le_left _ _)
  have hSide (side : Bool) (s : ℝ) :
      let q : Square := (stripParameter s, if side then chordFinish else chordStart)
      Q (a q, ι (w.map q) - ι (u.map q)) ∈ planes side s := by
    let q : Square := (stripParameter s, if side then chordFinish else chordStart)
    have hSupport : w.map q ∈ (trineArcBrane side).support := by
      change w.map (trineSpatialEdge side s) ∈ (trineArcBrane side).support
      exact trineSpatialStripEdges w side s
    exact hTrace side s (w.map q) hSupport ((hClose q).trans_le (min_le_right _ _))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hplanes : ∀ s,
      Q (χ (s, 0), e (s, 0)) ∈ planes false s ∧
      Q (χ (s, 1), e (s, 1)) ∈ planes true s := by
    intro s
    constructor
    · change Q (a (stripParameter s, chordParameter 0),
        ι (w.map (stripParameter s, chordParameter 0)) -
        ι (u.map (stripParameter s, chordParameter 0))) ∈ _
      rw [hp₀]
      exact hSide false s
    · change Q (a (stripParameter s, chordParameter 1),
        ι (w.map (stripParameter s, chordParameter 1)) -
        ι (u.map (stripParameter s, chordParameter 1))) ∈ _
      rw [hp₁]
      exact hSide true s
  have hDecay := exists_trineSpatialAmbientDifference_firstJet_decay u w rate (hEnd u) (hEnd w)
  obtain ⟨b, hb, hmap, _⟩ := exists_trineSpatialNativeRecovery_state
    u T w hrate hρ S hTube U hU hKU Q hQ hzero hRecovery background hJet hsmall hplanes hDecay
  exact ⟨b, hb, hmap⟩

end JainFirst.Pairwise.TrineAmbient
