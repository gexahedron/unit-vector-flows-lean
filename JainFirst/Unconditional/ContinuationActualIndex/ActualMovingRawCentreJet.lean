module
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingTailClockGerm
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactFirstJetComposition
import all JainFirst.Floer.StripDomain

/-! Original inverse-gauged raw centre jets tend to the genuine, generally
nonconstant full-width face profile. The longitudinal gauge plateaus only
where the original taper actually says it does. -/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

/-- From the original physical stationary end and its first-jet rate derive
the rate for its exact inverse-sheared raw centre, including its nonzero
transverse derivative. No replacement frame, face, or decay rate is used. -/
theorem retainedMovingRawCentre_tailFirstJet
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (c : C(ChordInterval,ℝ))
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength R₀ s)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    (hu : ContDiffOn ℝ ∞ (i ∘ stripMap u) closedStrip)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail d) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖i (stripMap u (s,t)) - i x‖ +
      ‖fderivWithin ℝ (i ∘ stripMap u) closedStrip (s,t)‖ ≤ B*ρ s) :
    let raw := planarGaugePullbackCenter W forward u
    let frozen (z : Point) := i (raw (face d,chordParameter z.2))
    ContDiffOn ℝ ∞ (i ∘ stripMap raw) closedStrip ∧ ContDiffOn ℝ ∞ frozen closedStrip ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖i (stripMap raw (s,t)) - frozen (s,t)‖ +
      ‖fderivWithin ℝ (i ∘ stripMap raw) closedStrip (s,t) -
        fderivWithin ℝ frozen closedStrip (s,t)‖ ≤ C*ρ s := by
  let raw := planarGaugePullbackCenter W forward u
  let frozen (z : Point) := i (raw (face d,chordParameter z.2))
  let κ := movingBoundaryClock forward (face d)
  let k : Point → ℝ := fun z ↦ -taperedGaugeClock forward (stripParameter z.1,chordParameter z.2)
  let k₀ : Point → ℝ := fun z ↦ κ*z.2-κ
  let v : Point → A := i ∘ stripMap u
  let U : Point → ℝ × A := fun z ↦ (k z,v z)
  let a : ℝ → ℝ × A := fun t ↦ (κ*t-κ,i x)
  let g : ℝ × A → A := fun p ↦ planarGaugeAmbientMotion W p.1 p.2
  let L : Point →L[ℝ] ℝ := κ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have hS : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [hS]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  have hk₀ (z : Point) : HasFDerivAt k₀ L z :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul κ).sub_const κ
  have haF (z : Point) : HasFDerivAt (a ∘ Prod.snd) (L.prod 0) z :=
    (hk₀ z).prodMk (hasFDerivAt_const (i x) z)
  have hkS : ContDiffOn ℝ ∞ k closedStrip := (contDiffOn_taperedGaugeClock forward).neg
  have hk : DifferentiableOn ℝ k closedStrip := hkS.differentiableOn (by simp)
  have hv : DifferentiableOn ℝ v closedStrip := hu.differentiableOn (by simp)
  have hUS : ContDiffOn ℝ ∞ U closedStrip := hkS.prodMk hu
  have hU : DifferentiableOn ℝ U closedStrip := hUS.differentiableOn (by simp)
  have haS : ContDiff ℝ ∞ a :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).prodMk contDiff_const :
      ContDiff ℝ ∞ fun t : ℝ ↦ (κ*t-κ,i x))
  let K : Set (ℝ × A) := a '' Width
  have hK : IsCompact K := isCompact_Icc.image haS.continuous
  have haK : MapsTo a Width K := fun t ht ↦ ⟨t,ht,rfl⟩
  have hKClock : ∀ᶠ s in tail d, ∀ t ∈ Width, k =ᶠ[𝓝[closedStrip] (s,t)] k₀ :=
    (actualMovingTail_clocks_eventuallyEq_frozenGerm forward d hR₀ c hc).mono
      (fun _ hs t ht ↦ (hs t ht).2.mono fun z h ↦ calc
        k z = -((1-z.2)*κ) := congrArg (fun p : Point × ℝ ↦ -p.2) h
        _ = k₀ z := by dsimp only [k₀]; ring)
  have hUrate : ∀ᶠ s in tail d, ∀ t ∈ Width, ‖U (s,t) - a t‖ +
      ‖fderivWithin ℝ U closedStrip (s,t) -
        fderivWithin ℝ (a ∘ Prod.snd) closedStrip (s,t)‖ ≤ B*ρ s := by
    filter_upwards [hKClock,hRate] with s hs hRateS t ht
    let z : Point := (s,t)
    have hz : z ∈ closedStrip := ht
    have hvF := (hv z hz).hasFDerivWithinAt
    let V := fderivWithin ℝ v closedStrip z
    have hkF : fderivWithin ℝ k closedStrip z = L :=
      ((hs t ht).fderivWithin_eq_of_mem hz).trans
        ((hk₀ z).hasFDerivWithinAt.fderivWithin (hUnique z hz))
    have hUF : fderivWithin ℝ U closedStrip z = L.prod V := by
      simpa only [hkF] using (((hk z hz).hasFDerivWithinAt.prodMk hvF).fderivWithin (hUnique z hz))
    have hSub : L.prod V - L.prod (0 : Point →L[ℝ] A) = (0 : Point →L[ℝ] ℝ).prod V := by
      apply ContinuousLinearMap.ext
      intro w
      simp
    have hBound : ‖(0 : Point →L[ℝ] ℝ).prod V‖ ≤ ‖V‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg V)
      intro w
      change max ‖(0 : ℝ)‖ ‖V w‖ ≤ ‖V‖ * ‖w‖
      simpa only [norm_zero,max_eq_right (norm_nonneg _)] using V.le_opNorm w
    have hVal : ‖U z-a t‖ = ‖v z-i x‖ := by
      have he : k z = κ*t-κ := (hs t ht).self_of_nhdsWithin hz
      change max ‖k z-(κ*t-κ)‖ ‖v z-i x‖ = _
      rw [he,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    rw [hVal,hUF,(haF z).hasFDerivWithinAt.fderivWithin (hUnique z hz),hSub]
    exact (add_le_add le_rfl hBound).trans (hRateS t ht)
  obtain ⟨C,hC,hRateG⟩ :=
    map_closedStrip_tail_relativeFirstJet_of_actualCompactEnd g (contDiff_planarGaugeAmbientMotion W)
      hK U a hU (fun z _ ↦ (haF z).differentiableAt.differentiableWithinAt) haK
      (norm_nonneg (L.prod (0 : Point →L[ℝ] A)))
      (fun z hz ↦ by rw [(haF z).hasFDerivWithinAt.fderivWithin (hUnique z hz)])
      hρ hB hUrate
  have hRaw : g ∘ U = i ∘ stripMap raw := by
    funext z
    exact planarGaugeAmbientMotion_inclusion W (k z) (stripMap u z)
  have hFrozen : EqOn (g ∘ a ∘ Prod.snd) frozen closedStrip := by
    intro z hz
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    change planarGaugeAmbientMotion W (κ*z.2-κ) (i x) =
      i (planarGaugeMotion W (-taperedGaugeClock forward (face d,chordParameter z.2))
        (u (face d,chordParameter z.2)))
    have hTime : κ*z.2-κ = -taperedGaugeClock forward (face d,chordParameter z.2) := by
      change κ*z.2-κ = -((1-(chordParameter z.2 : ℝ))*κ)
      rw [ht]
      ring
    rw [planarGaugeAmbientMotion_inclusion,hFace,hTime]
  have hgS : ContDiff ℝ ∞ g := contDiff_planarGaugeAmbientMotion W
  have hRawS : ContDiffOn ℝ ∞ (i ∘ stripMap raw) closedStrip :=
    hRaw ▸ hgS.comp_contDiffOn hUS
  have hFrozenS : ContDiffOn ℝ ∞ frozen closedStrip :=
    (hgS.comp (haS.comp contDiff_snd)).contDiffOn.congr (fun z hz ↦ (hFrozen hz).symm)
  refine ⟨hRawS,hFrozenS,C,hC,hRateG.mono ?_⟩
  intro s hs t ht
  have hz : (s,t) ∈ closedStrip := ht
  have hgerm : g ∘ a ∘ Prod.snd =ᶠ[𝓝[closedStrip] (s,t)] frozen := by
    filter_upwards [self_mem_nhdsWithin] with z hz'
    exact hFrozen hz'
  have h := hs t ht
  change ‖(g ∘ U) (s,t) - (g ∘ a ∘ Prod.snd) (s,t)‖ +
    ‖fderivWithin ℝ (g ∘ U) closedStrip (s,t) -
      fderivWithin ℝ (g ∘ a ∘ Prod.snd) closedStrip (s,t)‖ ≤ _ at h
  rwa [hRaw,hFrozen hz,hgerm.fderivWithin_eq_of_mem hz] at h

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingRawCentre_tailFirstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingRawCentre_tailFirstJet

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
