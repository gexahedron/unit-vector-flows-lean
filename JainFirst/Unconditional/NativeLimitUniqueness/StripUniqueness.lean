module

public import JainFirst.Unconditional.NativeLimitUniqueness.Accounting
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Physical uniqueness at bounded relative centres

For the designated-native-limit uniqueness action. The compact-window argument is the generic
version of the published cylindrical bounded-centres argument. It retains the original physical
strip and both full chord paths, and permits arbitrary Hamiltonian data.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

local notation "Point" => (ℝ × ℝ)

/-- Two local limits at bounded relative longitudinal shifts are translates of the same actual
compactified map. The complete endpoint chords may initially be different. -/
theorem map_eq_shift_of_bounded_centres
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


/-- Literal translated-map equality identifies both complete chord paths, not just endpoint
values. -/
theorem full_chords_eq_of_map_eq_shift
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁}
    (u : Strip A i₀ o₀) (v : Strip A i₁ o₁) {d : ℝ}
    (h : v.map = (u.longitudinalShift d).map) : i₁ = i₀ ∧ o₁ = o₀ := by
  have hi : i₁.val = i₀.val := ContinuousMap.ext fun t ↦
    (v.atInput t).symm.trans ((congrArg
      (fun f : C(ChordInterval × ChordInterval, M) ↦ f (chordFinish, t)) h).trans
      ((u.longitudinalShift d).atInput t))
  have ho : o₁.val = o₀.val := ContinuousMap.ext fun t ↦
    (v.atOutput t).symm.trans ((congrArg
      (fun f : C(ChordInterval × ChordInterval, M) ↦ f (chordStart, t)) h).trans
      ((u.longitudinalShift d).atOutput t))
  constructor
  · cases i₁
    cases i₀
    cases hi
    rfl
  · cases o₁
    cases o₀
    cases ho
    rfl

/-- For the same full chord fibre the bounded-centre comparison is equality in the original
native translation quotient. -/
theorem stripPoint_eq_of_bounded_centres
    {input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output)
    (u v : {s : Strip A input output // s.Nonstationary})
    (a b : ℕ → ℝ) (M : ℝ)
    (hBound : ∀ᶠ n in atTop, |b n-a n| ≤ M)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0)))
        (stripMap u.val.map) atTop K)
    (hB : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(b n,0)))
        (stripMap v.val.map) atTop K) :
    stripPoint A input output v = stripPoint A input output u := by
  obtain ⟨d,hd⟩ := map_eq_shift_of_bounded_centres w u.val v.val a b M hBound hA hB
  apply Quotient.sound
  refine ⟨d,fun s t ↦ ?_⟩
  rw [hd, Strip.longitudinalShift_map, compactStripShift_finite]

/-- A relative-centre bound on infinitely many original indices suffices for
the physical comparison. Both compact readings restrict to the same extracted
indices, and the resulting equality is about the original limit maps. -/
theorem map_eq_shift_of_frequently_bounded_centres
    {i₀ o₀ i₁ o₁ input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (u : Strip A i₀ o₀) (v : Strip A i₁ o₁)
    (a b : ℕ → ℝ) (R : ℝ)
    (hBound : ∃ᶠ n in atTop, |b n-a n| ≤ R)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap u.map) atTop K)
    (hB : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(b n,0))) (stripMap v.map) atTop K) :
    ∃ d : ℝ, v.map = (u.longitudinalShift d).map := by
  obtain ⟨σ,hσ,hall⟩ := extraction_of_frequently_atTop hBound
  exact map_eq_shift_of_bounded_centres (fun n ↦ w (σ n)) u v
    (fun n ↦ a (σ n)) (fun n ↦ b (σ n)) R (Eventually.of_forall hall)
    (fun K hK hKS U hU ↦ hσ.tendsto_atTop.eventually (hA K hK hKS U hU))
    (fun K hK hKS U hU ↦ hσ.tendsto_atTop.eventually (hB K hK hKS U hU))

/-- Actual translated-map equality also identifies the original geometric energy. -/
theorem energy_eq_of_map_eq_shift
    {i₀ o₀ i₁ o₁ : HamiltonianChord A L₀ L₁}
    (u : Strip A i₀ o₀) (v : Strip A i₁ o₁) {d : ℝ}
    (h : v.map = (u.longitudinalShift d).map) : v.energy = u.energy := by
  calc
    v.energy = (u.longitudinalShift d).energy := by
      change (∫ z in openStrip, stripDensity A v.map z) =
        ∫ z in openStrip, stripDensity A (u.longitudinalShift d).map z
      rw [h]
    _ = u.energy := u.longitudinalShift_energy d

/-- **U1, physical form.** A complete one-level native reading has only one
nonstationary strip limit, up to its original real translation. This uses the
geometric energy of that level and no topological Hausdorffness premise. -/
theorem single_reading_map_unique
    (hMass : CompactMassReadback A L₀ L₁)
    {i₀ o₀ i₁ o₁ input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (u : Strip A i₀ o₀) (v : Strip A i₁ o₁)
    (a b : ℕ → ℝ) (hv : v.Nonstationary)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap u.map) atTop K)
    (hB : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(b n,0))) (stripMap v.map) atTop K)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 u.energy)) :
    ∃ d : ℝ, v.map = (u.longitudinalShift d).map := by
  obtain ⟨i,R,hR⟩ := exists_frequently_bounded_centre hMass w
    (fun _ : Unit ↦ i₀) (fun _ : Unit ↦ o₀) (fun _ : Unit ↦ u) (fun _ : Unit ↦ a)
    (fun i j hne ↦ (hne (Subsingleton.elim i j)).elim) (fun _ ↦ hA)
    (by simpa only [Fintype.sum_unique] using hEnergy) v b hv hB
  exact map_eq_shift_of_frequently_bounded_centres w u v a b R hR hA hB

/-- **U1 in the native quotient.** Both one-level points lie in the same full
chord fibre, so their physical translation equality is the designated equality. -/
theorem single_reading_unique
    (hMass : CompactMassReadback A L₀ L₁)
    {input output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output)
    (u v : {s : Strip A input output // s.Nonstationary}) (a b : ℕ → ℝ)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap u.val.map) atTop K)
    (hB : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(b n,0))) (stripMap v.val.map) atTop K)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 u.val.energy)) :
    stripPoint A input output v = stripPoint A input output u := by
  obtain ⟨d,hd⟩ := single_reading_map_unique hMass w u.val v.val a b v.property hA hB hEnergy
  apply Quotient.sound
  refine ⟨d,fun s t ↦ ?_⟩
  rw [hd,Strip.longitudinalShift_map,compactStripShift_finite]

/-- **U2.** A complete one-level reading and a two-level reading with both
levels nonstationary cannot be limits of the same original strip sequence. -/
theorem not_single_and_broken_readings
    (hMass : CompactMassReadback A L₀ L₁)
    {input middle output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output) (u : Strip A input output)
    (v₀ : Strip A middle output) (v₁ : Strip A input middle) (a : ℕ → ℝ)
    (hv₀ : v₀.Nonstationary) (hv₁ : v₁.Nonstationary)
    (hA : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z+(a n,0))) (stripMap u.map) atTop K)
    (hEnergy : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 u.energy))
    (hBroken : StripBrokenConverges A w v₀ v₁) : False := by
  obtain ⟨c,σ,_,hB,hE⟩ := hBroken
  obtain ⟨d₀,hd₀⟩ := single_reading_map_unique hMass w u v₀ a (fun n ↦ c n - σ n)
    hv₀ hA (fun K hK hKS ↦ (hB K hK hKS).1) hEnergy
  obtain ⟨d₁,hd₁⟩ := single_reading_map_unique hMass w u v₁ a (fun n ↦ c n + σ n)
    hv₁ hA (fun K hK hKS ↦ (hB K hK hKS).2) hEnergy
  have he₀ := energy_eq_of_map_eq_shift u v₀ hd₀
  have he₁ := energy_eq_of_map_eq_shift u v₁ hd₁
  have hsum := tendsto_nhds_unique hEnergy hE
  have hpos := v₀.energy_pos_of_nonstationary_hamiltonian hv₀
  linarith


/-- **U3, physical form.** Two ordered broken readings of the same original
sequence have the same complete intermediate chord and the same two maps up
to the original longitudinal translation. If the earlier competitor matched
the later base component, its later companion would escape the entire exact
energy budget; the other forbidden ordering is excluded in the same way. -/
theorem broken_reading_unique
    (hMass : CompactMassReadback A L₀ L₁)
    {input middleU middleV output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output)
    (u₀ : Strip A middleU output) (u₁ : Strip A input middleU)
    (v₀ : Strip A middleV output) (v₁ : Strip A input middleV)
    (hv₀ : v₀.Nonstationary) (hv₁ : v₁.Nonstationary)
    (hBrokenU : StripBrokenConverges A w u₀ u₁)
    (hBrokenV : StripBrokenConverges A w v₀ v₁) :
    middleV = middleU ∧ ∃ α β : ℝ,
      v₀.map = (u₀.longitudinalShift α).map ∧
      v₁.map = (u₁.longitudinalShift β).map := by
  obtain ⟨c,σ,hσ,hU,hEU⟩ := hBrokenU
  obtain ⟨d,τ,hτ,hV,_⟩ := hBrokenV
  let a₀ (n : ℕ) := c n - σ n
  let a₁ (n : ℕ) := c n + σ n
  let b₀ (n : ℕ) := d n - τ n
  let b₁ (n : ℕ) := d n + τ n
  have hGapA : Tendsto (fun n ↦ a₁ n - a₀ n) atTop atTop := by
    convert hσ.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) using 1
    funext n
    dsimp [a₀,a₁]
    ring
  have hGapB : Tendsto (fun n ↦ b₁ n - b₀ n) atTop atTop := by
    convert hτ.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) using 1
    funext n
    dsimp [b₀,b₁]
    ring
  have hA₀ : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (a₀ n,0)))
        (stripMap u₀.map) atTop K := fun K hK hKS ↦ (hU K hK hKS).1
  have hA₁ : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (a₁ n,0)))
        (stripMap u₁.map) atTop K := fun K hK hKS ↦ (hU K hK hKS).2
  have hB₀ : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (b₀ n,0)))
        (stripMap v₀.map) atTop K := fun K hK hKS ↦ (hV K hK hKS).1
  have hB₁ : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (b₁ n,0)))
        (stripMap v₁.map) atTop K := fun K hK hKS ↦ (hV K hK hKS).2
  let p : Bool → HamiltonianChord A L₀ L₁ := fun j ↦ if j then input else middleU
  let q : Bool → HamiltonianChord A L₀ L₁ := fun j ↦ if j then middleU else output
  let uAll : (j : Bool) → Strip A (p j) (q j) := fun j ↦
    match j with | false => u₀ | true => u₁
  let a : Bool → ℕ → ℝ := fun j ↦ if j then a₁ else a₀
  have hSep (i j : Bool) (hij : i ≠ j) :
      Tendsto (fun n ↦ |a i n - a j n|) atTop atTop := by
    have habs : Tendsto (fun n ↦ |a₁ n - a₀ n|) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ le_abs_self _) hGapA
    cases i <;> cases j
    · exact (hij rfl).elim
    · simpa only [a,Bool.false_eq_true,ite_false,ite_true,abs_sub_comm] using habs
    · exact habs
    · exact (hij rfl).elim
  have hC (j : Bool) : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (a j n,0)))
        (stripMap (uAll j).map) atTop K := by
    cases j
    · exact hA₀
    · exact hA₁
  have hE : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (∑ j, (uAll j).energy)) := by
    have hsum : (∑ j, (uAll j).energy) = u₀.energy + u₁.energy := by
      rw [Fintype.sum_bool]
      exact add_comm _ _
    rw [hsum]
    exact hEU
  have hMatch {ii oo : HamiltonianChord A L₀ L₁} (v : Strip A ii oo)
      (b : ℕ → ℝ) (hv : v.Nonstationary)
      (hB : ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
        TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (b n,0)))
          (stripMap v.map) atTop K)
      (ρ : ℕ → ℕ) (hρ : StrictMono ρ) :
      ∃ (j : Bool) (R : ℝ), ∃ᶠ n in atTop, |b (ρ n) - a j (ρ n)| ≤ R := by
    exact exists_frequently_bounded_centre hMass (fun n ↦ w (ρ n)) p q uAll
      (fun j n ↦ a j (ρ n))
      (fun i j hij ↦ (hSep i j hij).comp hρ.tendsto_atTop)
      (fun j K hK hKS U hU ↦ hρ.tendsto_atTop.eventually (hC j K hK hKS U hU))
      (hE.comp hρ.tendsto_atTop) v (fun n ↦ b (ρ n)) hv
      (fun K hK hKS U hU ↦ hρ.tendsto_atTop.eventually (hB K hK hKS U hU))
  have hleft : ∃ α : ℝ, v₀.map = (u₀.longitudinalShift α).map := by
    obtain ⟨j,R,hR⟩ := hMatch v₀ b₀ hv₀ hB₀ id strictMono_id
    cases j with
    | false =>
      exact map_eq_shift_of_frequently_bounded_centres w u₀ v₀ a₀ b₀ R hR hA₀ hB₀
    | true =>
      obtain ⟨ρ,hρ,hρR⟩ := extraction_of_frequently_atTop hR
      obtain ⟨j,Q,hQ⟩ := hMatch v₁ b₁ hv₁ hB₁ ρ hρ
      have hfar : ∀ᶠ n in atTop, Q < |b₁ (ρ n) - a j (ρ n)| := by
        filter_upwards [(hGapB.comp hρ.tendsto_atTop).eventually
          (eventually_gt_atTop (Q + R)),
          (hGapA.comp hρ.tendsto_atTop).eventually (eventually_ge_atTop (0 : ℝ))]
          with n hn horder
        change Q + R < b₁ (ρ n) - b₀ (ρ n) at hn
        change 0 ≤ a₁ (ρ n) - a₀ (ρ n) at horder
        have hl : -R ≤ b₀ (ρ n) - a₁ (ρ n) := (abs_le.1 (hρR n)).1
        cases j
        · change Q < |b₁ (ρ n) - a₀ (ρ n)|
          linarith [le_abs_self (b₁ (ρ n) - a₀ (ρ n))]
        · change Q < |b₁ (ρ n) - a₁ (ρ n)|
          linarith [le_abs_self (b₁ (ρ n) - a₁ (ρ n))]
      obtain ⟨n,hn,hlt⟩ := (hQ.and_eventually hfar).exists
      exact (hlt.not_ge hn).elim
  have hright : ∃ β : ℝ, v₁.map = (u₁.longitudinalShift β).map := by
    obtain ⟨j,R,hR⟩ := hMatch v₁ b₁ hv₁ hB₁ id strictMono_id
    cases j with
    | true =>
      exact map_eq_shift_of_frequently_bounded_centres w u₁ v₁ a₁ b₁ R hR hA₁ hB₁
    | false =>
      obtain ⟨ρ,hρ,hρR⟩ := extraction_of_frequently_atTop hR
      obtain ⟨j,Q,hQ⟩ := hMatch v₀ b₀ hv₀ hB₀ ρ hρ
      have hfar : ∀ᶠ n in atTop, Q < |b₀ (ρ n) - a j (ρ n)| := by
        filter_upwards [(hGapB.comp hρ.tendsto_atTop).eventually
          (eventually_gt_atTop (Q + R)),
          (hGapA.comp hρ.tendsto_atTop).eventually (eventually_ge_atTop (0 : ℝ))]
          with n hn horder
        change Q + R < b₁ (ρ n) - b₀ (ρ n) at hn
        change 0 ≤ a₁ (ρ n) - a₀ (ρ n) at horder
        have hr : b₁ (ρ n) - a₀ (ρ n) ≤ R := (abs_le.1 (hρR n)).2
        cases j
        · change Q < |b₀ (ρ n) - a₀ (ρ n)|
          linarith [neg_le_abs (b₀ (ρ n) - a₀ (ρ n))]
        · change Q < |b₀ (ρ n) - a₁ (ρ n)|
          linarith [neg_le_abs (b₀ (ρ n) - a₁ (ρ n))]
      obtain ⟨n,hn,hlt⟩ := (hQ.and_eventually hfar).exists
      exact (hlt.not_ge hn).elim
  obtain ⟨α,hα⟩ := hleft
  obtain ⟨β,hβ⟩ := hright
  exact ⟨(full_chords_eq_of_map_eq_shift u₀ v₀ hα).1,α,β,hα,hβ⟩

/-- **U3 in the original native quotients.** The complete intermediate chord
agrees, and both component quotient points agree after that exact equality
of fibres. Heterogeneous equality records only this unavoidable type transport. -/
theorem broken_reading_quotient_unique
    (hMass : CompactMassReadback A L₀ L₁)
    {input middleU middleV output : HamiltonianChord A L₀ L₁}
    (w : ℕ → Strip A input output)
    (u₀ : {s : Strip A middleU output // s.Nonstationary})
    (u₁ : {s : Strip A input middleU // s.Nonstationary})
    (v₀ : {s : Strip A middleV output // s.Nonstationary})
    (v₁ : {s : Strip A input middleV // s.Nonstationary})
    (hU : StripBrokenConverges A w u₀.val u₁.val)
    (hV : StripBrokenConverges A w v₀.val v₁.val) :
    middleV = middleU ∧
      HEq (stripPoint A middleV output v₀) (stripPoint A middleU output u₀) ∧
      HEq (stripPoint A input middleV v₁) (stripPoint A input middleU u₁) := by
  obtain ⟨hmid,α,β,hα,hβ⟩ := broken_reading_unique hMass w u₀.val u₁.val v₀.val v₁.val
    v₀.property v₁.property hU hV
  subst middleV
  refine ⟨rfl,?_,?_⟩
  · apply heq_of_eq
    apply Quotient.sound
    refine ⟨α,fun s t ↦ ?_⟩
    rw [hα,Strip.longitudinalShift_map,compactStripShift_finite]
  · apply heq_of_eq
    apply Quotient.sound
    refine ⟨β,fun s t ↦ ?_⟩
    rw [hβ,Strip.longitudinalShift_map,compactStripShift_finite]

end JainFirst.Unconditional.NativeLimitUniqueness
