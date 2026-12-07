module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePrescribedCentres
public import JainFirst.Pairwise.NativeCylindricalBrokenNecks
import all JainFirst.Pairwise.NativeCylindricalRigidNecks
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhysicalSup
public import JainFirst.Unconditional.CrossBlock.TotalIndex

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! From the exact prescribed two-level geometry, provide Step 1 of
the original reverse phase/readback in the same full-chord pair.
Use moving physical cuts about the prescribed shifts, the same
compact confinement, and the same original longitudinal energy mass.
No profile or chord is substituted. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness JainFirst.Unconditional.Gluing
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Pairwise.NativeCylindricalBroken

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance reversePrescribedSupExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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


local notation "Point" => ℝ × ℝ


local notation "Width" => Icc (0 : ℝ) 1

include hRange₀ hRange₁ in
/-- Feed the actual two chosen profiles into the reverse reader on a
strictly cofinal subsequence of the original sequence. All estimates
are on its prescribed physical strip rather than at an unrelated
compactification center. -/
theorem exists_prescribed_brokenPhysicalSup_of_exhaustiveProfiles
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : Xₘ D → W} (he : Isometry e) (he' : IsImmersion (Iₘ D) 𝓘(ℝ,W) ∞ e)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input middle output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (hwK : ∀ n, range (w n).map ⊆ K) {Menergy : ℝ}
    (hEnergy : ∀ n, (w n).energy ≤ Menergy)
    (C : ExhaustiveProfiles D w) (hTwo : C.length ≤ 1)
    (u : Strip A middle output) (v : Strip A input middle) (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) :
    ∃ (τ : ℕ → ℕ) (a b : ℕ → ℝ), StrictMono τ ∧
      reverseTwoProfilePhysicalSupClose (w ∘ τ) u v a b := by
  obtain ⟨_,a,b,_,_,_,_,hGap,_,hWin,hMass⟩ :=
    prescribed_broken_centres_captured_by_exhaustiveProfiles D j₀ j₁ hRange₀ hRange₁
      he he' hL₀ hL₁ hC₀ hC₁ hZero hDisc hK w hwK hEnergy C hTwo u v hu hv hBroken
  let w' := w ∘ C.subsequence
  have sliceConv (Kmax : ℝ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-Kmax) Kmax, ∀ t : ChordInterval,
        dist ((w' n).slice (s+a n) t) (u.slice s t) < ε ∧
        dist ((w' n).slice (s+b n) t) (v.slice s t) < ε := by
    let B : Set Point := Icc (-Kmax) Kmax ×ˢ Width
    obtain ⟨h₀,h₁⟩ := hWin B (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hz.2)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₀ ε hε,
      Metric.tendstoUniformlyOn_iff.mp h₁ ε hε] with n hl hr s hs t
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have hL := hl (s,(t : ℝ)) ⟨hs,t.property⟩
    have hR := hr (s,(t : ℝ)) ⟨hs,t.property⟩
    rw [dist_comm] at hL hR
    change dist ((w' n).map (stripParameter (s+a n),t)) (u.map (stripParameter s,t)) < ε ∧
      dist ((w' n).map (stripParameter (s+b n),t)) (v.map (stripParameter s,t)) < ε
    simpa only [stripMap,Prod.mk_add_mk,add_zero,ht,w',Function.comp_apply] using And.intro hL hR
  let ε (k : ℕ) : ℝ := 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have radius (k : ℕ) : ∃ R ≥ (k : ℝ)+2,
      (∀ s ≤ -R, dist (u.slice s) output.val < ε k) ∧
      (∀ s ≥ R, dist (u.slice s) middle.val < ε k) ∧
      (∀ s ≤ -R, dist (v.slice s) middle.val < ε k) ∧
      (∀ s ≥ R, dist (v.slice s) input.val < ε k) ∧
      ∀ᶠ n in atTop, ∀ s, R ≤ |s-a n| → R ≤ |s-b n| → (w' n).longitudinalWindowMass s 2 < ε k := by
    obtain ⟨M,hM,hm⟩ := hMass (ε k) (hε k)
    obtain ⟨A0,hA0⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atOutput (ε k) (hε k))
    obtain ⟨A1,hA1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput (ε k) (hε k))
    obtain ⟨B0,hB0⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput (ε k) (hε k))
    obtain ⟨B1,hB1⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atInput (ε k) (hε k))
    let R := max ((k : ℝ)+2) (max M (max (-A0) (max A1 (max (-B0) B1))))
    have hRM : M ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hR0 : -A0 ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hR1 : A1 ≤ R := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hRS : -B0 ≤ R := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hRF : B1 ≤ R := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    exact ⟨R,le_max_left _ _,fun s hs ↦ hA0 s (by linarith),fun s hs ↦ hA1 s (hR1.trans hs),
      fun s hs ↦ hB0 s (by linarith),fun s hs ↦ hB1 s (hRF.trans hs),
      hm.mono fun n hn s hs ht ↦ hn s (hRM.trans hs) (hRM.trans ht)⟩
  choose R hR hUL hUR hVL hVR hLoc using radius
  have hAt (k : ℕ) : ∀ᶠ n in atTop,
      2*R k+4 < b n-a n ∧
      (∀ s ∈ Icc (-R k) (R k), ∀ t : ChordInterval,
        dist ((w' n).slice (s+a n) t) (u.slice s t) < ε k ∧
        dist ((w' n).slice (s+b n) t) (v.slice s t) < ε k) ∧
      ∀ s, R k ≤ |s-a n| → R k ≤ |s-b n| → (w' n).longitudinalWindowMass s 2 < ε k :=
    (hGap.eventually_gt_atTop (2*R k+4)).and ((sliceConv (R k) (ε k) (hε k)).and (hLoc k))
  choose Tk hT using fun k ↦ eventually_atTop.1 (hAt k)
  let σ : ℕ → ℕ := Nat.rec (Tk 0) (fun k n ↦ max (Tk (k+1)) (n+1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_right _ _)
  have hσT (n : ℕ) : Tk n ≤ σ n := by cases n with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  let τ := C.subsequence ∘ σ
  let α (n : ℕ) := a (σ n)
  let β (n : ℕ) := b (σ n)
  let w'' := w ∘ τ
  have data (n : ℕ) := hT n (σ n) (hσT n)
  have hGap' (n : ℕ) : 2*R n+4 < β n-α n := (data n).1
  have hRpos (n : ℕ) : 0 < R n := by linarith [hR n,show 0 ≤ (n : ℝ) by positivity]
  let aCut (i : Fin 2) (n : ℕ) := (if i=0 then α n else β n)-R n
  let bCut (i : Fin 2) (n : ℕ) := (if i=0 then α n else β n)+R n
  let chord (i : Fin 2) : HamiltonianChord A L₀ L₁ := if i=0 then middle else input
  have hCut (i : Fin 1) (n : ℕ) : bCut i.castSucc n ≤ aCut i.succ n := by
    have hi : i = 0 := Fin.eq_zero i
    subst i
    change α n + R n ≤ β n - R n
    linarith only [hGap' n]
  let mass (n : ℕ) (s : ℝ) := (w'' n).longitudinalWindowMass s 2
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ aCut 0 n, mass n s < η := by
    intro η hη
    filter_upwards [hεlim.eventually_lt_const hη] with n hn s hs
    have hs' : s ≤ α n-R n := hs
    exact ((data n).2.2 s ((by linarith : R n ≤ -(s-α n)).trans (neg_le_abs _))
      ((by linarith only [hGap' n,hRpos n,hs'] : R n ≤ -(s-β n)).trans (neg_le_abs _))).trans hn
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ bCut (Fin.last 1) n, mass n s < η := by
    intro η hη
    filter_upwards [hεlim.eventually_lt_const hη] with n hn s hs
    have hs' : β n+R n ≤ s := hs
    exact ((data n).2.2 s ((by linarith only [hGap' n,hRpos n,hs'] : R n ≤ s-α n).trans (le_abs_self _))
      ((by linarith : R n ≤ s-β n).trans (le_abs_self _))).trans hn
  have hMassM (i : Fin 1) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (bCut i.castSucc n) (aCut i.succ n), mass n s < η := by
    have hi : i = 0 := Fin.eq_zero i
    subst i
    filter_upwards [hεlim.eventually_lt_const hη] with n hn s hs
    have hL : α n+R n ≤ s := hs.1
    have hR' : s ≤ β n-R n := hs.2
    exact ((data n).2.2 s ((by linarith : R n ≤ s-α n).trans (le_abs_self _))
      ((by linarith : R n ≤ -(s-β n)).trans (neg_le_abs _))).trans hn
  have hCutRead (i : Fin 2) : Tendsto (fun n ↦ (w'' n).slice (bCut i n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval ((chord i).val chordStart))) := by
    have hi : i = 0 ∨ i = 1 := by
      by_cases h : i.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by change i.val = 1; have hi := i.isLt; omega))
    rcases hi with h | h <;> subst i
    · have hChord : middle.val = ContinuousMap.const ChordInterval (middle.val chordStart) :=
        ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t
      simp only [chord,ite_eq_left rfl,← hChord]
      refine Metric.tendsto_nhds.2 (fun η hη ↦ ?_)
      filter_upwards [hεlim.eventually_lt_const (half_pos hη)] with n hn
      have hA : dist ((w'' n).slice (bCut 0 n)) (u.slice (R n)) ≤ ε n :=
        (ContinuousMap.dist_le (hε n).le).2 (fun t ↦ by
          have h := ((data n).2.1 (R n) ⟨by linarith [hRpos n],le_rfl⟩ t).1
          simpa only [bCut,ite_eq_left rfl,ite_true,add_comm (R n) (α n),α,w'',w',τ,Function.comp_apply] using h.le)
      exact (dist_triangle _ _ _).trans_lt (by linarith [hUR n (R n) le_rfl,hn])
    · have hChord : input.val = ContinuousMap.const ChordInterval (input.val chordStart) :=
        ContinuousMap.ext fun t ↦ Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input t
      simp only [chord,one_ne_zero,ite_false,← hChord]
      refine Metric.tendsto_nhds.2 (fun η hη ↦ ?_)
      filter_upwards [hεlim.eventually_lt_const (half_pos hη)] with n hn
      have hA : dist ((w'' n).slice (bCut 1 n)) (v.slice (R n)) ≤ ε n :=
        (ContinuousMap.dist_le (hε n).le).2 (fun t ↦ by
          have h := ((data n).2.1 (R n) ⟨by linarith [hRpos n],le_rfl⟩ t).2
          simpa only [bCut,one_ne_zero,ite_false,add_comm (R n) (β n),β,w'',w',τ,Function.comp_apply] using h.le)
      exact (dist_triangle _ _ _).trans_lt (by linarith [hVR n (R n) le_rfl,hn])
  obtain ⟨hOut,hIn,hMid⟩ := selected_finite_neck_close he he' (hω D) (j₀ := j₀) (j₁ := j₁)
    hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc hK w''
    (fun n ↦ hEnergy (τ n)) (fun n ↦ hwK (τ n)) aCut bCut hCut hMassL hMassR hMassM chord hCutRead
  let c (n : ℕ) := (α n+β n)/2
  let ℓ (n : ℕ) := (β n-α n)/2
  have hℓ : Tendsto ℓ atTop atTop := by
    change Tendsto (fun n ↦ (b (σ n)-a (σ n))/2) atTop atTop
    simpa only [div_eq_mul_inv,mul_comm,Function.comp_apply] using ((hGap.comp hσ.tendsto_atTop).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2⁻¹))
  refine ⟨τ,α,β,C.strictMono.comp hσ,hℓ,?_⟩
  intro η hη
  filter_upwards [hεlim.eventually_lt_const (half_pos hη),hOut (η/2) (half_pos hη),
    hIn (η/2) (half_pos hη),hMid 0 (η/2) (half_pos hη)] with n hηn hO hI hM
  have hcL (s : ℝ) : c n+s = α n+(s+ℓ n) := by dsimp [c,ℓ]; ring
  have hcR (s : ℝ) : c n+s = β n+(s-ℓ n) := by dsimp [c,ℓ]; ring
  have hML (s : ℝ) (hs : α n+R n ≤ s) (ht : s ≤ β n-R n) (t : ChordInterval) :
      dist ((w'' n).slice s t) (middle.val t) < η/2 := by
    exact hM (stripParameter s) ⟨NativeCylindricalRigid.stripParameter_strictMono.monotone hs,NativeCylindricalRigid.stripParameter_strictMono.monotone ht⟩ t
  refine ⟨?_,?_,?_⟩
  · intro s hs t
    let z := s+ℓ n
    by_cases hmin : z ≤ -R n
    · have hS : c n+s ≤ aCut 0 n := by rw [hcL]; change α n+z ≤ α n-R n; linarith
      have h := hO (stripParameter (c n+s)) (NativeCylindricalRigid.stripParameter_strictMono.monotone hS) t
      have ht := (ContinuousMap.dist_apply_le_dist (f := u.slice z) (g := output.val) t).trans_lt (hUL n z hmin)
      change dist ((w'' n).slice (c n+s) t) (output.val t) < η/2 at h
      change dist ((w'' n).slice (c n+s) t) (u.slice z t) < η
      exact (dist_triangle_right _ _ (output.val t)).trans_lt
        ((add_lt_add h (ht.trans hηn)).trans_eq (by ring))
    · by_cases hmax : z ≤ R n
      · rw [hcL]
        have h := ((data n).2.1 z ⟨le_of_not_ge hmin,hmax⟩ t).1
        exact (by simpa only [add_comm z (α n),α,ℓ,z,w'',w',τ,Function.comp_apply] using h.trans (hηn.trans (half_lt_self hη)))
      · have h₀ : α n+R n ≤ c n+s := by rw [hcL]; dsimp [z] at hmax; linarith
        have h₁ : c n+s ≤ β n-R n := by dsimp [c]; linarith [hGap' n]
        have h := hML _ h₀ h₁ t
        have ht := (ContinuousMap.dist_apply_le_dist (f := u.slice z) (g := middle.val) t).trans_lt
          (hUR n z (le_of_not_ge hmax))
        exact (dist_triangle_right _ _ (middle.val t)).trans_lt (by linarith only [h,ht,hηn])
  · intro s hs t
    let z := s-ℓ n
    by_cases hmax : R n ≤ z
    · have hS : bCut (Fin.last 1) n ≤ c n+s := by rw [hcR]; change β n+R n ≤ β n+z; linarith
      have h := hI (stripParameter (c n+s)) (NativeCylindricalRigid.stripParameter_strictMono.monotone hS) t
      have ht := (ContinuousMap.dist_apply_le_dist (f := v.slice z) (g := input.val) t).trans_lt (hVR n z hmax)
      change dist ((w'' n).slice (c n+s) t) (input.val t) < η/2 at h
      change dist ((w'' n).slice (c n+s) t) (v.slice z t) < η
      exact (dist_triangle_right _ _ (input.val t)).trans_lt
        ((add_lt_add h (ht.trans hηn)).trans_eq (by ring))
    · by_cases hmin : -R n ≤ z
      · rw [hcR]
        have h := ((data n).2.1 z ⟨hmin,le_of_not_ge hmax⟩ t).2
        exact (by simpa only [add_comm z (β n),β,ℓ,z,w'',w',τ,Function.comp_apply] using h.trans (hηn.trans (half_lt_self hη)))
      · have h₀ : α n+R n ≤ c n+s := by dsimp [c]; linarith [hGap' n]
        have h₁ : c n+s ≤ β n-R n := by rw [hcR]; dsimp [z] at hmin; linarith
        have h := hML _ h₀ h₁ t
        have ht := (ContinuousMap.dist_apply_le_dist (f := v.slice z) (g := middle.val) t).trans_lt
          (hVL n z (le_of_not_ge hmin))
        exact (dist_triangle_right _ _ (middle.val t)).trans_lt (by linarith only [h,ht,hηn])

  · intro s hs t
    have hL : α n+R n ≤ c n+s := by dsimp [c]; linarith only [hGap' n,hs.1]
    have hR : c n+s ≤ β n-R n := by dsimp [c]; linarith only [hGap' n,hs.2]
    exact (hML _ hL hR t).trans (half_lt_self hη)

/-- The geometric broken limit of a sequence of actual native strips
already forces eventual full index two. Their common full exterior
chords put the energy differences from the verified glued anchor in
the discrete group πℤ. This permits applying the existing selected
index-two extraction to the exact given sequence after a cofinal cut. -/
theorem eventually_indexTwo_of_prescribed_cylindricalBrokenLimit
    {input middle output : HamiltonianChord A L₀ L₁}
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (w : ℕ → Strip A input output) (u : Strip A middle output) (v : Strip A input middle)
    (g : Strip A input output) (hg : g.energy = u.energy+v.energy)
    (hTwo : levelIndex D j₀ j₁ hRange₀ hRange₁ selection g = 2)
    (hB : StripBrokenConverges A w u v) :
    ∀ᶠ n in atTop, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2 := by
  obtain ⟨_,_,_,_,hEnergy⟩ := hB
  have hLim : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 g.energy) := by
    rwa [hg]
  filter_upwards [Metric.tendsto_nhds.1 hLim Real.pi Real.pi_pos] with n hn
  let k : ℤ := levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) -
    levelIndex D j₀ j₁ hRange₀ hRange₁ selection g
  have hEq := hEI (w n) (MatchedChain.single g)
  rw [MatchedChain.single_energy,chainIndex_single] at hEq
  change (w n).energy-g.energy = Real.pi*(k : ℝ) at hEq
  rw [Real.dist_eq,hEq,abs_mul,abs_of_pos Real.pi_pos] at hn
  have hk : |(k : ℝ)| < 1 := (mul_lt_mul_iff_right₀ Real.pi_pos).mp
    (by simpa only [mul_one] using hn)
  have hkZ : |k| < 1 := by exact_mod_cast hk
  have h0 : k = 0 := by
    obtain ⟨hl,hu⟩ := abs_lt.mp hkZ
    omega
  exact (sub_eq_zero.mp h0).trans hTwo

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_prescribed_brokenPhysicalSup_of_exhaustiveProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_prescribed_brokenPhysicalSup_of_exhaustiveProfiles

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_indexTwo_of_prescribed_cylindricalBrokenLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_indexTwo_of_prescribed_cylindricalBrokenLimit
