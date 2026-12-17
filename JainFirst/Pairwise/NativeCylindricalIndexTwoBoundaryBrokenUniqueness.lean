module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePrescribedCentres
public import JainFirst.Floer.CompactStripShift

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Uniqueness of the same selected two-component geometric boundary.
The original finite-index exhaustive profile controls both prescribed
length pairs. Bounded relative centres give equality only up to the two
true translations, and equality of the complete intermediate chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness JainFirst.Unconditional.Gluing
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false
set_option Elab.async false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryBrokenUniquenessFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


local notation "Point" => (ℝ × ℝ)

/-- Two local limits at bounded relative longitudinal shifts are
translations of the same physical strip, even if they are initially
declared with different complete chords. -/
private theorem cylindrical_map_eq_shift_of_bounded_centres
    {i₀ o₀ i₁ o₁ input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (u : Strip A i₀ o₀) (v : Strip A i₁ o₁)
    (a b : ℕ → ℝ) (M : ℝ)
    (hBound : ∀ᶠ n in atTop, |b n-a n| ≤ M)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap u.map) atTop K)
    (hB : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(b n,0))) (stripMap v.map) atTop K) :
    ∃ d : ℝ, v.map = (u.longitudinalShift d).map := by
  let β (n : ℕ) := b n-a n
  have hh : ∃ᶠ n in atTop, β n ∈ Icc (-M) M :=
    (hBound.mono (fun _ h ↦ abs_le.mp h)).frequently
  obtain ⟨d,_,σ,hσ,hLim⟩ := isCompact_Icc.tendsto_subseq' hh
  refine ⟨d,compactStripMap_ext (fun s t ↦ ?_)⟩
  let Iₛ : Set Point := Icc (s-M) (s+M) ×ˢ Icc (0:ℝ) 1
  let t₀ : ℝ := t
  let G (n : ℕ) := (s+β (σ n),t₀)
  let wB (n : ℕ) := stripMap (w (σ n)).map ((s,t₀)+(b (σ n),0))
  let uA (n : ℕ) := stripMap u.map (G n)
  have hK : IsCompact Iₛ := isCompact_Icc.prod isCompact_Icc
  have hKs : Iₛ ⊆ closedStrip := fun _ h ↦ h.2
  have hPt : ∀ᶠ n in atTop, G n ∈ Iₛ := by
    filter_upwards [hσ.tendsto_atTop.eventually hBound] with n hn
    obtain ⟨hl,hr⟩ := abs_le.mp hn
    exact ⟨⟨by dsimp [G,β]; linarith,by dsimp [G,β]; linarith⟩,t.property⟩
  have hCalc (n : ℕ) : G n+(a (σ n),0) = (s,t₀)+(b (σ n),0) := by
    apply Prod.ext
    · dsimp [G,β]; ring
    · rfl
  have hRead : chordParameter t₀ = t := projIcc_of_mem zero_le_one t.property
  have hV : Tendsto wB atTop (𝓝 (v.map (stripParameter s,t))) := by
    have hWin := hB {(s,t₀)} isCompact_singleton (singleton_subset_iff.mpr t.property)
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    filter_upwards [hσ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 hWin ε hε)]
      with n h
    have hh := h (s,t₀) (mem_singleton _)
    rw [dist_comm] at hh
    simpa only [wB,stripMap,hRead] using hh
  have hU : Tendsto uA atTop (𝓝 (u.map (stripParameter (s+d),t))) := by
    have hu : Continuous (fun x : ℝ ↦ u.map (stripParameter (s+x),t)) :=
      u.map.continuous.comp ((continuous_stripParameter.comp (continuous_const.add continuous_id)).prodMk
        continuous_const)
    simpa only [uA,G,stripMap,hRead,Function.comp_def] using hu.continuousAt.tendsto.comp hLim
  have hErr : Tendsto (fun n ↦ dist (wB n) (uA n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
    filter_upwards [hσ.tendsto_atTop.eventually
      (Metric.tendstoUniformlyOn_iff.1 (hA Iₛ hK hKs) ε hε),hPt] with n h hn
    have hh := h (G n) hn
    rw [hCalc,dist_comm] at hh
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,wB,uA] using hh
  have hEq : dist (v.map (stripParameter s,t)) (u.map (stripParameter (s+d),t)) = 0 :=
    tendsto_nhds_unique (hV.dist hU) hErr
  rw [Strip.longitudinalShift_map,compactStripShift_finite]
  exact dist_eq_zero.mp hEq

private theorem cylindrical_add_bounds {x y z A B : ℝ}
    (hx : |x-z| ≤ A) (hy : |y-z| ≤ B) :
    |y-x| ≤ A+B := by
  calc
    |y-x| = |(y-z)+(z-x)| := congrArg abs (by ring)
    _ ≤ |y-z|+|z-x| := abs_add_le _ _
    _ ≤ A+B := by rw [abs_sub_comm z x]; linarith

include hRange₀ hRange₁ in
/-- Two candidate broken limits of the same actual selected
index-two sequence give the same ordered pair in the translation
quotient: the full common middle chord agrees and each physical map
is an actual translate. Both centre pairs are compared to the SAME
exhaustive extraction; no subsequence or regularity witness is
selected independently for the second candidate. -/
theorem cylindrical_same_exhaustive_brokenPair_unique
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input output mid mid' : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (hwK : ∀ n, range (w n).map ⊆ K) {Menergy : ℝ}
    (hEnergy : ∀ n, (w n).energy ≤ Menergy)
    (C : ExhaustiveProfiles D w) (hTwo : C.length ≤ 1)
    (u : Strip A mid output) (v : Strip A input mid) (hu : u.Nonstationary) (hv : v.Nonstationary)
    (u' : Strip A mid' output) (v' : Strip A input mid') (hu' : u'.Nonstationary) (hv' : v'.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) (hBroken' : StripBrokenConverges A w u' v') :
    mid' = mid ∧ ∃ cL cR : ℝ,
      u'.map = (u.longitudinalShift cL).map ∧ v'.map = (v.longitudinalShift cR).map := by
  have he := cobordismFixedBoundary_fullAmbientInclusion_isometry D
  have he' := (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
  obtain ⟨_,a,b,A₀,A₁,_,_,_,hBound,hWin,_⟩ :=
    prescribed_broken_centres_captured_by_exhaustiveProfiles D j₀ j₁ hRange₀ hRange₁
      he he' hL₀ hL₁ hC₀ hC₁ hZero hDisc hK w hwK hEnergy C hTwo u v hu hv hBroken
  obtain ⟨_,a',b',B₀,B₁,_,_,_,hBound',hWin',_⟩ :=
    prescribed_broken_centres_captured_by_exhaustiveProfiles D j₀ j₁ hRange₀ hRange₁
      he he' hL₀ hL₁ hC₀ hC₁ hZero hDisc hK w hwK hEnergy C hTwo u' v' hu' hv' hBroken'
  have hAB : ∀ᶠ n in atTop, |a' n-a n| ≤ A₀+B₀ ∧ |b' n-b n| ≤ A₁+B₁ := by
    filter_upwards [hBound,hBound'] with n hn hn'
    exact ⟨cylindrical_add_bounds hn.1 hn'.1,cylindrical_add_bounds hn.2 hn'.2⟩
  obtain ⟨cL,hL⟩ := cylindrical_map_eq_shift_of_bounded_centres D (w ∘ C.subsequence) u u'
    a a' (A₀+B₀) (hAB.mono (fun _ h ↦ h.1))
    (fun K hK hKs ↦ (hWin K hK hKs).1) (fun K hK hKs ↦ (hWin' K hK hKs).1)
  obtain ⟨cR,hR⟩ := cylindrical_map_eq_shift_of_bounded_centres D (w ∘ C.subsequence) v v'
    b b' (A₁+B₁) (hAB.mono (fun _ h ↦ h.2))
    (fun K hK hKs ↦ (hWin K hK hKs).2) (fun K hK hKs ↦ (hWin' K hK hKs).2)
  have hm : mid'.val = mid.val := ContinuousMap.ext fun t ↦
    (u'.atInput t).symm.trans ((congrArg (fun f : C(ChordInterval × ChordInterval,Xₘ D) ↦
      f (chordFinish,t)) hL).trans ((u.longitudinalShift cL).atInput t))
  have hm' : mid' = mid := by
    cases mid'
    cases mid
    cases hm
    rfl
  exact ⟨hm',cL,cR,hL,hR⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_same_exhaustive_brokenPair_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_same_exhaustive_brokenPair_unique
