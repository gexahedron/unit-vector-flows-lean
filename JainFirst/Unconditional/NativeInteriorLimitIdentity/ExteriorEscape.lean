module

public import JainFirst.Floer.StripTopologyCore
public import JainFirst.Floer.NativeStripSelectedCuts
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripDomain

/-! Any failure of convergence in the actual closed-square strip
topology, despite uniform convergence on compact strip bodies, must
occur at real points escaping into the original physical ends. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

private theorem source_parameter_cases (x : ChordInterval) :
    x = 0 ∨ x = 1 ∨ ∃ s : ℝ, x = stripParameter s := by
  by_cases h₀ : x = 0
  · exact Or.inl h₀
  by_cases h₁ : x = 1
  · exact Or.inr (Or.inl h₁)
  have hx : (x : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne x.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne x.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  exact Or.inr (Or.inr ⟨_,(Floer.V4.stripParameter_finiteStripParameter x hx).symm⟩)

/-- A genuine obstruction to compactified-map convergence has a
positive separation at finite source points whose real coordinates
escape, on a strict subsequence of the given strips. -/
theorem exists_real_escape_of_not_compactified_tendsto
    (u : ℕ → Strip A input output) (v : Strip A input output)
    (hBody : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ closedStrip →
      TendstoUniformlyOn (fun n ↦ stripMap (u n).map) (stripMap v.map) atTop K)
    (hBad : ¬ Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    ∃ (η : ℝ) (σ : ℕ → ℕ) (s : ℕ → ℝ) (t : ℕ → ChordInterval), 0 < η ∧ StrictMono σ ∧
      Tendsto (fun n ↦ |s n|) atTop atTop ∧
      ∀ n, η ≤ dist ((u (σ n)).map (stripParameter (s n), t n))
        (v.map (stripParameter (s n), t n)) := by
  have hb : ∃ η > (0 : ℝ), ¬ ∀ᶠ n in atTop, dist (u n).map v.map < η := by
    by_contra h
    apply hBad
    refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
    by_contra hn
    exact h ⟨η,hη,hn⟩
  obtain ⟨η,hη,hFreq⟩ := hb
  have hFrequently : ∃ᶠ n in atTop, η ≤ dist (u n).map v.map :=
    (not_eventually.1 hFreq).mono fun _ h ↦ le_of_not_gt h
  obtain ⟨σ,hσ,hσBad⟩ := extraction_of_frequently_atTop hFrequently
  have hReal (n : ℕ) : ∃ (s : ℝ) (t : ChordInterval),
      η ≤ dist ((u (σ n)).map (stripParameter s, t)) (v.map (stripParameter s, t)) := by
    have hPoint : ∃ z : ChordInterval × ChordInterval,
        η ≤ dist ((u (σ n)).map z) (v.map z) := by
      by_contra hNo
      apply not_lt_of_ge (hσBad n)
      refine (ContinuousMap.dist_lt_iff hη).2 fun z ↦ lt_of_not_ge ?_
      exact fun hz ↦ hNo ⟨z,hz⟩
    obtain ⟨⟨x,t⟩,hx⟩ := hPoint
    rcases source_parameter_cases x with rfl | rfl | ⟨s,rfl⟩
    · change η ≤ dist ((u (σ n)).map (chordStart,t)) (v.map (chordStart,t)) at hx
      rw [(u (σ n)).atOutput, v.atOutput, dist_self] at hx
      exact (not_le_of_gt hη hx).elim
    · change η ≤ dist ((u (σ n)).map (chordFinish,t)) (v.map (chordFinish,t)) at hx
      rw [(u (σ n)).atInput, v.atInput, dist_self] at hx
      exact (not_le_of_gt hη hx).elim
    · exact ⟨s,t,hx⟩
  choose s t hSep using hReal
  refine ⟨η,σ,s,t,hη,hσ,tendsto_atTop.2 ?_,hSep⟩
  intro R
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKS : K ⊆ closedStrip := fun _ hz ↦ hz.2
  have hLocal := Metric.tendstoUniformlyOn_iff.1 (hBody K hK hKS) η hη
  filter_upwards [hσ.tendsto_atTop.eventually hLocal] with n hn
  by_contra hnR
  have hs : s n ∈ Icc (-R) R := (abs_le.1 (le_of_lt (lt_of_not_ge hnR)))
  have hq : (s n,(t n).val) ∈ K := ⟨hs,(t n).property⟩
  have hclose := hn (s n,(t n).val) hq
  have ht : chordParameter ((t n) : ℝ) = t n := projIcc_of_mem zero_le_one (t n).property
  exact (not_lt_of_ge (hSep n)) (by simpa only [dist_comm,stripMap,ht] using hclose)

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.exists_real_escape_of_not_compactified_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.exists_real_escape_of_not_compactified_tendsto
