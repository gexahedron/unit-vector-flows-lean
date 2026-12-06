module

public import JainFirst.Pairwise.NativeCylindricalRigidNecks
public import JainFirst.Unconditional.CrossBlock.Compactness.SelectedCuts
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Pairwise.NativeCylindricalRigidNecks
import all JainFirst.Floer.StripTopologyCore

/-!
# Full native convergence of one confined cylindrical profile

The original moving body cuts and the actual exterior-neck estimates prove
uniform convergence on the whole compactified strip, including its labelled
boundary sides and complete chord ends. The same source sequence and centres
are retained. The original induced strip topology then gives convergence in
the unchanged translation quotient.

This is the topology attachment for a supplied exhaustive single profile;
the index-one extraction is constructed separately. Neither target compactness
nor neck convergence is an extra hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalRigid

open Floer Floer.V4 NativeInterface.V2 Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SecondCountableTopology M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

private theorem eventually_compact_left_tail
    {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≤ stripParameter (-R n), ∀ t : ChordInterval,
      dist (u.map (s, t)) (output.val t) < ε := by
  have hQ : u.map.curry chordStart = output.val := ContinuousMap.ext u.atOutput
  have hT : Tendsto (fun s : ℝ ↦ u.map.curry (stripParameter s)) atBot (𝓝 output.val) := by
    rw [← hQ]
    exact u.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atBot
  obtain ⟨b, hb⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hT ε hε)
  filter_upwards [hR.eventually (eventually_ge_atTop (-b))] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · change dist (u.map (chordStart, t)) (output.val t) < ε
    rwa [u.atOutput, dist_self]
  · exact ((V4.stripParameter_val_mem_Ioo (-R n)).2.not_ge hs).elim
  have hx := stripParameter_strictMono.le_iff_le.mp hs
  have hxb : x ≤ b := hx.trans (by linarith only [hn])
  exact (ContinuousMap.dist_apply_le_dist
    (f := u.map.curry (stripParameter x)) (g := output.val) t).trans_lt (hb x hxb)

private theorem eventually_compact_right_tail
    {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≥ stripParameter (R n), ∀ t : ChordInterval,
      dist (u.map (s, t)) (input.val t) < ε := by
  have hQ : u.map.curry chordFinish = input.val := ContinuousMap.ext u.atInput
  have hT : Tendsto (fun s : ℝ ↦ u.map.curry (stripParameter s)) atTop (𝓝 input.val) := by
    rw [← hQ]
    exact u.map.curry.continuous.continuousAt.tendsto.comp stripParameter_tendsto_atTop
  obtain ⟨b, hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hT ε hε)
  filter_upwards [hR.eventually (eventually_ge_atTop b)] with n hn s hs t
  rcases param_cases s with rfl | rfl | ⟨x, rfl⟩
  · exact ((V4.stripParameter_val_mem_Ioo (R n)).1.not_ge hs).elim
  · change dist (u.map (chordFinish, t)) (input.val t) < ε
    rwa [u.atInput, dist_self]
  have hx := stripParameter_strictMono.le_iff_le.mp hs
  exact (ContinuousMap.dist_apply_le_dist
    (f := u.map.curry (stripParameter x)) (g := input.val) t).trans_lt (hb x (hn.trans hx))

private theorem exists_singleProfile_map_convergence
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile e u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (huK : ∀ n, range (u n).map ⊆ K)
    (hZ : p.concentration = ∅) (hOut : output = p.output) (hIn : p.input = input)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ ((u (σ n)).longitudinalShift (c (σ n))).map) atTop
        (𝓝 p.strip.map) := by
  let centers : Fin 1 → ℕ → ℝ := fun _ ↦ c
  let profiles : ∀ i, ConfinedSelectedStripProfile e u (centers i) χ := fun _ ↦ p
  have hOrder : ∀ i j : Fin 1, i < j →
      Tendsto (fun n ↦ centers j n - centers i n) atTop atTop := by
    intro i j hij
    have he : i = j := Subsingleton.elim _ _
    exact (hij.ne he).elim
  have hResidual : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - centers i n|) → (u n).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    exact ⟨R, hR, hTail.mono (fun n hn s hs ↦ hn s (hs 0))⟩
  obtain ⟨σ, R, hσ, _, hRtop, _, _, _, hBody, _, hNeck⟩ :=
    exists_nativeStrip_selected_movingCuts_confined hH profiles hOrder hResidual
  let a : Fin 1 → ℕ → ℝ := fun _ n ↦ c (σ n) - R n
  let b : Fin 1 → ℕ → ℝ := fun _ n ↦ c (σ n) + R n
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n,
      (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hNeck η hη] with n hn s hs
    apply hn s
    intro i
    change R n ≤ |s - c (σ n)|
    change s ≤ c (σ n) - R n at hs
    exact (by linarith only [hs] : R n ≤ -(s - c (σ n))).trans (neg_le_abs _)
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last 0) n,
      (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hNeck η hη] with n hn s hs
    apply hn s
    intro i
    change R n ≤ |s - c (σ n)|
    change c (σ n) + R n ≤ s at hs
    exact (by linarith only [hs] : R n ≤ s - c (σ n)).trans (le_abs_self _)
  obtain ⟨hLeft, hRight⟩ := confined_exterior_neck_close
    he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK
    (u ∘ σ) (fun n ↦ hA (σ n)) (fun n ↦ huK (σ n)) (a 0) (b (Fin.last 0))
    hMassL hMassR
  refine ⟨σ, hσ, Metric.tendsto_nhds.2 fun η hη ↦ ?_⟩
  have hη₂ : 0 < η / 2 := half_pos hη
  filter_upwards [hBody 0 hZ η hη, hLeft (η / 2) hη₂, hRight (η / 2) hη₂,
    eventually_compact_left_tail p.strip hRtop hη₂,
    eventually_compact_right_tail p.strip hRtop hη₂]
    with n hnBody hnLeft hnRight hnProfileL hnProfileR
  apply (ContinuousMap.dist_lt_iff hη).2
  rintro ⟨x, t⟩
  rcases param_cases x with rfl | rfl | ⟨s, rfl⟩
  · change dist (((u (σ n)).longitudinalShift (c (σ n))).map (chordStart, t))
      (p.strip.map (chordStart, t)) < η
    rw [((u (σ n)).longitudinalShift (c (σ n))).atOutput, p.strip.atOutput,
      congrArg (fun q : HamiltonianChord P L₀ L₁ ↦ q.val t) hOut,
      dist_self]
    exact hη
  · change dist (((u (σ n)).longitudinalShift (c (σ n))).map (chordFinish, t))
      (p.strip.map (chordFinish, t)) < η
    rw [((u (σ n)).longitudinalShift (c (σ n))).atInput, p.strip.atInput, hIn,
      dist_self]
    exact hη
  rw [Strip.longitudinalShift_map, compactStripShift_finite]
  by_cases hsL : s ≤ -R n
  · have hs : stripParameter (s + c (σ n)) ≤ stripParameter (a 0 n) :=
      stripParameter_strictMono.monotone (by dsimp [a]; linarith only [hsL])
    have h₁ := hnLeft _ hs t
    have h₂ := hnProfileL _ (stripParameter_strictMono.monotone hsL) t
    rw [congrArg (fun q : HamiltonianChord P L₀ L₁ ↦ q.val t)
      hOut.symm] at h₂
    exact (dist_triangle _ (output.val t) _).trans_lt (by
      rw [dist_comm (output.val t)]
      exact (add_lt_add h₁ h₂).trans_eq (add_halves η))
  by_cases hsR : R n ≤ s
  · have hs : stripParameter (b (Fin.last 0) n) ≤ stripParameter (s + c (σ n)) :=
      stripParameter_strictMono.monotone (by dsimp [b]; linarith only [hsR])
    have h₁ := hnRight _ hs t
    have h₂ := hnProfileR _ (stripParameter_strictMono.monotone hsR) t
    rw [congrArg (fun q : HamiltonianChord P L₀ L₁ ↦ q.val t)
      hIn] at h₂
    exact (dist_triangle _ (input.val t) _).trans_lt (by
      rw [dist_comm (input.val t)]
      exact (add_lt_add h₁ h₂).trans_eq (add_halves η))
  exact hnBody s ⟨(lt_of_not_ge hsL).le, (lt_of_not_ge hsR).le⟩ t

/-- An exhaustive single confined profile receives the entire original
compactified-map limit, at the same centres and without another selection. -/
theorem singleProfile_tendsto_map
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile e u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (huK : ∀ n, range (u n).map ⊆ K)
    (hZ : p.concentration = ∅) (hOut : output = p.output) (hIn : p.input = input)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η) :
    Tendsto (fun n ↦ ((u n).longitudinalShift (c n)).map) atTop (𝓝 p.strip.map) := by
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  by_contra hb
  obtain ⟨σ, hσ, hBad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  let p' := p.subsequence hσ.tendsto_atTop
  have hSmall' : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - (c ∘ σ) n| → ((u ∘ σ) n).longitudinalWindowMass r 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    exact ⟨R, hR, hσ.tendsto_atTop.eventually hTail⟩
  obtain ⟨τ, _, hMap⟩ := exists_singleProfile_map_convergence
    he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK p' (fun n ↦ hA (σ n)) (fun n ↦ huK (σ n)) hZ hOut hIn hSmall'
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hMap η hη).exists
  exact (hBad (τ n)) hn

/-- The same filled profile is a genuine strip with the original full
ends, and its actual shifted representatives and unshifted quotient points
converge in the original native topologies. -/
theorem singleProfile_tendsto_quotient
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁}
    {u : ℕ → Strip P input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : ConfinedSelectedStripProfile e u c χ)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (huK : ∀ n, range (u n).map ⊆ K)
    (hZ : p.concentration = ∅) (hOut : output = p.output) (hIn : p.input = input)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      R ≤ |r - c n| → (u n).longitudinalWindowMass r 2 < η)
    (hu : ∀ n, (u n).Nonstationary) :
    ∃ (v : Strip P input output) (hv : v.Nonstationary),
      v.map = p.strip.map ∧
        Tendsto (fun n ↦ (u n).longitudinalShift (c n)) atTop (𝓝 v) ∧
        Tendsto (fun n ↦ stripPoint P input output ⟨u n, hu n⟩)
          atTop (𝓝 (stripPoint P input output ⟨v, hv⟩)) := by
  have hMap := singleProfile_tendsto_map he he' hω hj₀ hj₁ hL₀ hL₁ hC₀ hC₁ hH hDisc hK p hA huK hZ hOut hIn hSmall
  let v : Strip P input output := {
    p.strip with
    atOutput := fun t ↦ by rw [p.strip.atOutput, ← hOut]
    atInput := fun t ↦ by rw [p.strip.atInput, hIn] }
  have hv : v.Nonstationary := by
    rcases p.essential with h | h
    · simp [hZ] at h
    · exact h
  have hStrip : Tendsto (fun n ↦ (u n).longitudinalShift (c n)) atTop (𝓝 v) := by
    rw [(IsInducing.induced (fun w : Strip P input output ↦ w.map)).tendsto_nhds_iff]
    exact hMap
  refine ⟨v, hv, rfl, hStrip, ?_⟩
  let w (n : ℕ) : {w : Strip P input output // w.Nonstationary} :=
    shiftNativeStrip P input output (c n) ⟨u n, hu n⟩
  have hw : Tendsto w atTop (𝓝 ⟨v, hv⟩) := by
    rw [tendsto_subtype_rng]
    rw [(IsInducing.induced (fun q : Strip P input output ↦ q.map)).tendsto_nhds_iff]
    simpa only [Function.comp_def, w, shiftNativeStrip_map,
      Strip.longitudinalShift_map] using hMap
  have hq := ((isQuotientMap_stripPoint P input output).continuous.tendsto ⟨v, hv⟩).comp hw
  simpa only [Function.comp_def, w, stripPoint_shiftNativeStrip] using hq

end JainFirst.Pairwise.NativeCylindricalRigid
