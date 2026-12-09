module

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

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

end JainFirst.Unconditional.NativeLimitUniqueness
