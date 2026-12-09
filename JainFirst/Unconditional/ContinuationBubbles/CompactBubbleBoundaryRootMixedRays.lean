module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedPivot
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOriginalRootRayCompletion

/-! The two literal positive rays of the compact mixed intermediate.
The inner ray starts at the old sphere's normalized point I. The
outer ray is the original signed boundary ray; no value at a paid
finite site is used for either mark. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {E : Type} [Fintype E]
local notation "X" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {input output : C(ChordInterval,Dart E → UnitSphere)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output}

private theorem finite_clean_clearance_normalized_plane_ray (top : Bool) (F : Finset ℂ) :
    ∃ B > 0, ∀ t ∈ Ioo (0:ℝ) B,
      Complex.I + ((if top then -(t/4) else t/4 : ℝ):ℂ) ∈ HP \ (F : Set ℂ) := by
  let f (t : ℝ) : ℂ := Complex.I + ((if top then -(t/4) else t/4 : ℝ):ℂ)
  have hc : Continuous f := by
    unfold f
    cases top <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have he : f 0 = Complex.I := by cases top <;> simp [f]
  have hC : IsClosed ((F.erase Complex.I : Finset ℂ) : Set ℂ) := (F.erase Complex.I).finite_toSet.isClosed
  have hp : f 0 ∈ (((F.erase Complex.I : Finset ℂ) : Set ℂ))ᶜ := by
    simp [he]
  have H := (hc.tendsto 0).eventually (hC.isOpen_compl.mem_nhds hp)
  obtain ⟨B,hB,hT⟩ := Metric.mem_nhds_iff.1 H
  refine ⟨B,hB,fun t ht ↦ ⟨?_,?_⟩⟩
  · change 0 ≤ (f t).im
    simp [f]
  · have hBall : t ∈ ball (0:ℝ) B := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2
    have hn : f t ∉ F.erase Complex.I := hT hBall
    have hne : f t ≠ Complex.I := by
      intro h
      have hh := congrArg Complex.re h
      cases top <;> simp [f] at hh <;> linarith [ht.1]
    exact fun h ↦ hn (Finset.mem_erase.2 ⟨hne,h⟩)

/-- The clearance-lens value gives the positive physical sphere ray
of width d/4 and the positive signed edge ray of width d. Finite
missing boundary samples can be completed in the compact carrier on
one further strict selection; the actual small sphere ray never
samples the finite exceptional set. -/
theorem compact_boundary_root_mixed_intermediary_rays
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (top : Bool) {p : R2} (hp : p.2 = if top then 1 else 0)
    (c : ℕ → ℂ) {d : ℕ → ℝ}
    (hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c n))
    (F : Finset ℂ) {m : X}
    (hVal : ∀ z ∈ HP \ (F : Set ℂ),
        Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
          (boundarySourceAffine top p (planeRescale (compactSignedNeckCenter top p (c n)) (d n) z)))
          atTop (𝓝 m)) :
    ∃ (ρ : ℕ → ℕ) (r₀ : ℝ) (child : ℝ → X), StrictMono ρ ∧ 0 < r₀ ∧
      Tendsto child atTop (𝓝 m) ∧
      (∀ t ∈ Ioo (0:ℝ) r₀, Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ ρ) (s ∘ ρ) n
        (L (c (ρ n)+((d (ρ n)/4*t:ℝ):ℂ)))) atTop (𝓝 m)) ∧
      ∀ t > 0, Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ ρ) (s ∘ ρ) n
        (boundarySourceAffine top p
          (compactSignedNeckCenter top p (c (ρ n))+((d (ρ n)*t:ℝ):ℂ))))
        atTop (𝓝 (child t)) := by
  obtain ⟨r₀,hr₀,hSmall⟩ := finite_clean_clearance_normalized_plane_ray top F
  let w (n : ℕ) (t : ℝ) := selectedBubbleWindowMap u σ s n
      (boundarySourceAffine top p (compactSignedNeckCenter top p (c n)+((d n*t:ℝ):ℂ)))
  have hW (t : ℝ) (_ht : 0 < t) (hF : (t:ℂ) ∉ F) :
      Tendsto (fun n ↦ w n t) atTop (𝓝 m) := by
    have hh := hVal (t:ℂ) ⟨by change 0 ≤ (t:ℂ).im; simp,hF⟩
    simpa only [w,planeRescale,Complex.real_smul,Complex.ofReal_mul] using hh
  obtain ⟨ρ,child,hρ,hR,hM⟩ := exists_complete_compact_chart_real_ray isCompact_univ F w
    (fun _ ↦ m) (fun _ _ ↦ mem_univ _) hW
  refine ⟨ρ,r₀,child,hρ,hr₀,tendsto_const_nhds.congr' hM.symm,?_,hR⟩
  intro t ht
  let z : ℂ := Complex.I + ((if top then -(t/4) else t/4 : ℝ):ℂ)
  refine ((hVal z (hSmall t ht)).comp hρ.tendsto_atTop).congr' ?_
  filter_upwards [hρ.tendsto_atTop.eventually hD] with n hn
  change selectedBubbleWindowMap u σ s (ρ n)
      (boundarySourceAffine top p (planeRescale (compactSignedNeckCenter top p (c (ρ n))) (d (ρ n)) z)) =
    selectedBubbleWindowMap u σ s (ρ n) (L (c (ρ n)+((d (ρ n)/4*t:ℝ):ℂ)))
  change selectedBubbleWindowMap u σ s (ρ n)
      (boundarySourceAffine top p (planeRescale (compactSignedNeckCenter top p (c (ρ n))) (d (ρ n))
        (Complex.I + ((if top then -(t/4) else t/4 : ℝ):ℂ)))) =
    selectedBubbleWindowMap u σ s (ρ n) (L (c (ρ n)+((d (ρ n)/4*t:ℝ):ℂ)))
  rw [compactSignedNeck_boundaryAffine top hp,
    cylindrical_mixed_sphere_ray top (c (ρ n)) (d (ρ n)) (t/4) hn]
  rw [show d (ρ n) * (t / 4) = d (ρ n) / 4 * t by ring]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_intermediary_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_boundary_root_mixed_intermediary_rays
