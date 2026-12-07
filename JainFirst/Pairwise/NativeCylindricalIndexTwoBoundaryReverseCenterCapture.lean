module

public import JainFirst.Unconditional.CrossBlock.Compactness.Necks
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import JainFirst.NativeStripSeparatedWindows
public import Mathlib.Topology.DiscreteSubset

/-! A genuinely nonstationary prescribed shifted limit cannot be
missed by the exhaustively selected physical centers of the SAME
sequence. Otherwise the retained small-neck estimate would make one
of its strictly positive-width slices have zero width. This keeps the
centers of the given full-chord broken pair, not just their number. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.StripCompactness

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

private theorem complexWidthRead (u : Strip A input output) (s t : ℝ) :
    u.complexMap ((s : ℂ) + t • Complex.I) =
      u.map (stripParameter s,chordParameter t) := by
  simp [Strip.complexMap,stripMap,Complex.real_smul]

private theorem complexWidthRead_zero (u : Strip A input output) (s : ℝ) :
    u.complexMap (s : ℂ) = u.map (stripParameter s,chordStart) := by
  simpa only [zero_smul,add_zero,show chordParameter (0 : ℝ) = chordStart from
    projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩] using complexWidthRead u s 0

/-- A nonstationary strip with discrete lower/upper intersection has a
slice genuinely wider than zero: otherwise its entire longitudinal
trace would be a continuous curve in that discrete intersection. -/
theorem exists_cylindrical_positive_slice_width
    (u : Strip A input output) (hn : u.Nonstationary)
    (hDisc : IsDiscrete (L₀ ∩ L₁)) :
    ∃ s t : ℝ, t ∈ Width ∧ 0 < dist (u.complexMap ((s : ℂ)+t • Complex.I)) (u.complexMap (s : ℂ)) := by
  classical
  by_contra! h
  have he (s : ℝ) (t : ChordInterval) :
      u.map (stripParameter s,t) = u.map (stripParameter s,chordStart) := by
    have hz := le_antisymm (h s t.val t.property) dist_nonneg
    have hEq := dist_eq_zero.mp hz
    rw [complexWidthRead,complexWidthRead_zero,
      show chordParameter t.val = t from projIcc_of_mem zero_le_one t.property] at hEq
    exact hEq
  let T := L₀ ∩ L₁
  let : DiscreteTopology T := isDiscrete_iff_discreteTopology.mp hDisc
  let g (s : ℝ) : T := ⟨u.map (stripParameter s,chordStart),u.atLower _,he s chordFinish ▸ u.atUpper _⟩
  have hg : Continuous g := (u.map.continuous.comp (continuous_stripParameter.prodMk continuous_const)).subtype_mk _
  have hgconst := hg.isConst_of_preconnectedSpace
  obtain ⟨s,s',t,ht⟩ := hn
  exact ht ((he s t).trans ((congrArg Subtype.val (hgconst s s')).trans (he s' t).symm))

section Confined

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Every persistent positive-width slice of the same original confined
sequence stays a bounded distance from at least one of its exact
exhaustive selected centers. The bound is uniform eventually, and the
argument needs neither convergence of derivatives nor topology on a
proposed compactification. -/
theorem eventually_cylindrical_width_near_exhaustiveCentre
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (w : ℕ → Strip A input output) (hwK : ∀ n, range (w n).map ⊆ K) {Menergy : ℝ}
    (hEnergy : ∀ n, (w n).energy ≤ Menergy)
    {N : ℕ} (C : Fin N → ℕ → ℝ)
    (hResidual : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ j, R ≤ |s-C j n|) → (w n).longitudinalWindowMass s 2 < ε)
    (c : ℕ → ℝ) {t ε : ℝ} (ht : t ∈ Width) (hε : 0 < ε)
    (hWide : ∀ᶠ n in atTop, ε ≤ dist ((w n).complexMap ((c n : ℂ)+t • Complex.I))
      ((w n).complexMap (c n : ℂ))) :
    ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∃ i : Fin N, |c n-C i n| ≤ R := by
  by_contra! hNo
  have hFail (k : ℕ) : ∃ n ≥ k, ∀ i : Fin N, (k : ℝ) < |c n-C i n| := by
    have hk : ∃ᶠ n in atTop, ∀ i : Fin N, (k+1 : ℝ) < |c n-C i n| :=
      (not_eventually.1 (hNo (k+1) (by positivity))).mono fun _ hn ↦ not_not.mp hn
    obtain ⟨n,hn,hN⟩ := frequently_atTop.1 hk k
    exact ⟨n,hn,fun i ↦ (by simp : (k : ℝ) ≤ k+1).trans_lt (hN i)⟩
  choose σ hσ hSep using hFail
  have hσTop : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  let core (n : ℕ) : Set ℝ := {c (σ n)}
  have hm : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ core n,
      (w (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R,_,hR⟩ := hResidual η hη
    filter_upwards [hσTop.eventually hR,tendsto_natCast_atTop_atTop.eventually_ge_atTop R]
      with n h hn s hs
    have hs' : s = c (σ n) := mem_singleton_iff.mp hs
    subst s
    exact h _ (fun j ↦ hn.trans (hSep n j).le)
  have hThin := (nativeStrip_locallySmallNeck_controls_confined he he' hω hj₀ hj₁ hL₀ hL₁
    hC₀ hC₁ hK (w ∘ σ) hZero (fun n ↦ hwK (σ n)) (fun n ↦ hEnergy (σ n))
    (core := core) hm).1 ε hε
  obtain ⟨n,hT,hW⟩ := (hThin.and (hσTop.eventually hWide)).exists
  exact (not_lt_of_ge hW) (hT (c (σ n)) (mem_singleton _) t ht)

/-- A positive-width slice of an actual prescribed compact-open limit
retains a fixed strictly positive width on the shifted sequence. -/
theorem eventually_cylindrical_width_of_shiftedCompactLimit
    {i o : HamiltonianChord A L₀ L₁} (v : Strip A i o) (hv : v.Nonstationary)
    (hDisc : IsDiscrete (L₀ ∩ L₁)) (w : ℕ → Strip A input output) (a : ℕ → ℝ)
    (hConv : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap v.map) atTop K) :
    ∃ s t ε : ℝ, t ∈ Width ∧ 0 < ε ∧ ∀ᶠ n in atTop,
      ε ≤ dist ((w n).complexMap (((a n+s : ℝ) : ℂ) + t • Complex.I))
        ((w n).complexMap (a n+s : ℝ)) := by
  obtain ⟨s,t,ht,hpos⟩ := exists_cylindrical_positive_slice_width v hv hDisc
  let d := dist (v.complexMap ((s : ℂ)+t • Complex.I)) (v.complexMap (s : ℂ))
  have hd : 0 < d := hpos
  have hTop := Metric.tendstoUniformlyOn_iff.mp
    (hConv {(s,t)} isCompact_singleton (singleton_subset_iff.mpr ht)) (d/4) (by positivity)
  have hBot := Metric.tendstoUniformlyOn_iff.mp
    (hConv {(s,0)} isCompact_singleton
      (singleton_subset_iff.mpr (show (s,(0 : ℝ)) ∈ closedStrip from ⟨by norm_num,by norm_num⟩)))
    (d/4) (by positivity)
  refine ⟨s,t,d/2,ht,half_pos hd,?_⟩
  filter_upwards [hTop,hBot] with n hT hB
  have hT' := hT (s,t) (mem_singleton _)
  have hB' := hB (s,0) (mem_singleton _)
  change dist (v.map (stripParameter s,chordParameter t)) _ < d/4 at hT'
  rw [← complexWidthRead v s t] at hT' 
  change dist (v.map (stripParameter s,chordParameter 0)) _ < d/4 at hB'
  rw [show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one
    ⟨le_rfl,zero_le_one⟩,← complexWidthRead_zero] at hB'
  let a₀ := v.complexMap ((s : ℂ)+t • Complex.I)
  let a₁ := v.complexMap (s : ℂ)
  let b₀ := (w n).complexMap (((a n+s : ℝ) : ℂ)+t • Complex.I)
  let b₁ := (w n).complexMap (a n+s : ℝ)
  have hT'' : dist a₀ b₀ < d/4 := by
    simpa only [b₀,a₀,complexWidthRead,stripMap,Prod.mk_add_mk,add_zero,add_comm (a n) s] using hT'
  have hB'' : dist a₁ b₁ < d/4 := by
    simpa only [b₁,a₁,complexWidthRead_zero,stripMap,Prod.mk_add_mk,add_zero,add_comm (a n) s,
      show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩] using hB'
  have hmid : dist b₀ a₁ ≤ dist b₀ b₁ + dist a₁ b₁ := by
    simpa only [dist_comm b₁ a₁] using dist_triangle b₀ b₁ a₁
  have hh : d ≤ dist a₀ b₀ + (dist b₀ b₁ + dist a₁ b₁) := by
    change dist a₀ a₁ ≤ _
    exact (dist_triangle a₀ b₀ a₁).trans (add_le_add le_rfl hmid)
  change d/2 ≤ dist b₀ b₁
  linarith

end Confined

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_positive_slice_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_positive_slice_width

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindrical_width_near_exhaustiveCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindrical_width_near_exhaustiveCentre

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindrical_width_of_shiftedCompactLimit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindrical_width_of_shiftedCompactLimit
