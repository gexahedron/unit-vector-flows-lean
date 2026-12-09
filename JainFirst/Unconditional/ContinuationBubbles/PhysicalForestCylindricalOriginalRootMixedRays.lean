module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedEndpoints
import all JainFirst.Unconditional.ContinuationBubbles.CompactBubbleBoundaryRootMixedRays

/-! Convert a genuine constant signed clearance lens into the
original moving interior parent and signed outer child rays. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- The clearance-lens value gives the positive physical sphere ray
of width d/4 and the positive signed edge ray of width d. Finite
missing boundary samples can be completed in the compact carrier on
one further strict selection; the actual small sphere ray never
samples the finite exceptional set. -/
theorem native_cylindrical_mixed_intermediary_rays
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (top : Bool) {p : R2} (hp : p.2 = if top then 1 else 0)
    (c : ℕ → ℂ) {d : ℕ → ℝ}
    (hD : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (c n))
    (F : Finset ℂ) {K : Set M} (hK : IsCompact K) {m : M} (hm : m ∈ K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) Floer.closedStrip K)
    (hVal : ∀ z ∈ HP \ (F : Set ℂ),
        Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
          (boundarySourceAffine top p (planeRescale (compactSignedNeckCenter top p (c n)) (d n) z)))
          atTop (𝓝 m)) :
    ∃ (ρ : ℕ → ℕ) (r₀ : ℝ) (child : ℝ → M), StrictMono ρ ∧ 0 < r₀ ∧
      MapsTo child univ K ∧ Tendsto child atTop (𝓝 m) ∧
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
  have hK' (n : ℕ) (t : ℝ) : w n t ∈ K := by
    apply hConf n
    change (boundarySourceAffine top p
      (compactSignedNeckCenter top p (c n)+((d n*t:ℝ):ℂ))).2 ∈ Icc (0:ℝ) 1
    cases top <;> simp [boundarySourceAffine,boundarySourceLinear,hp,compactSignedNeckCenter_real]
  obtain ⟨ρ,v',hρ,hR,hM⟩ := exists_complete_compact_chart_real_ray hK F w (fun _ ↦ m) hK' hW
  let child (t : ℝ) := if 0 < t then v' t else m
  have hInK : MapsTo child univ K := by
    intro t _
    by_cases ht : 0 < t
    · have hLim := hR t ht
      have hV : v' t ∈ K := hK.isClosed.mem_of_tendsto hLim
        (Eventually.of_forall fun n ↦ hK' (ρ n) t)
      simpa only [child,ite_eq_left ht] using hV
    · simpa only [child,ite_eq_right ht] using hm
  have hLim : Tendsto child atTop (𝓝 m) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hM,eventually_gt_atTop (0:ℝ)] with t ht ht'
    simpa only [child,ite_eq_left ht'] using ht.symm
  refine ⟨ρ,r₀,child,hρ,hr₀,hInK,hLim,?_,fun t ht ↦ by
    simpa only [child,ite_eq_left ht,w,selectedBubbleWindowMap_eq,Function.comp_apply] using hR t ht⟩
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

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_mixed_intermediary_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_cylindrical_mixed_intermediary_rays
