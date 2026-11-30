module

public import JainFirst.NativeInterface.V2.HarmonicBlockSeedRetraction
public import JainFirst.Floer.ConsecutiveBlockSeedOperatorSmooth
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures

/-! Smoothness of the actual physical seed covector pulled back by a smooth target retraction. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 2500000

variable {P E H Raw Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {Iₛ : ModelWithCorners ℝ E H} [MetricSpace P] [ChartedSpace H P]
  [NormedAddCommGroup Raw] [NormedSpace ℝ Raw] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (κ : ℕ → ℂ → P → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

local notation "G" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n - 2) → ℝ)
theorem contDiffOn_harmonicBlockSeedPhysicalSlot_retract
    (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × P ↦ κ r q.1 q.2))
    (retract : Raw → P) {O₀ : Set Raw} (hRetract : ContMDiffOn 𝓘(ℝ,Raw) Iₛ ∞ retract O₀)
    {U : Set B} (hU : U ⊆ (G).transportParameters) (partner : Bool) :
    ContDiffOn ℝ ∞ (fun q : (B × ℂ) × Raw ↦ harmonicBlockSeedPhysicalSlot hn d₀ δ κ partner q.1 (retract q.2))
      ((U ×ˢ openDisc) ×ˢ O₀) := by
  let v := harmonicPhysicalDirection hn d₀ δ partner
  have hv : ContDiffOn ℝ ∞ v ((G).transportParameters ×ˢ d₀.val.surface) := by
    intro q hq
    exact (harmonicPhysicalDirection_contDiffAt hn d₀ δ partner
      (harmonicBlockCoefficientGuard_of_surface hn d₀ δ hq.1 hq.2).1.1).contDiffWithinAt
  have hD := harmonicBlockSeedFamilyParameterCLM_reference_smooth (I := Iₛ) hn d₀ κ hκ v hv
  let O : Set ((B × ℂ) × Raw) := (U ×ˢ openDisc) ×ˢ O₀
  let I₀ := 𝓘(ℝ,(B × ℂ) × Raw)
  let f (q : (B × ℂ) × Raw) : B × ℂ × P := (q.1.1,q.1.2,retract q.2)
  have hFirst : ContMDiff I₀ 𝓘(ℝ,B) ∞ (fun q : (B × ℂ) × Raw ↦ q.1.1) :=
    (contDiff_fst.comp contDiff_fst).contMDiff
  have hSecond : ContMDiff I₀ 𝓘(ℝ,ℂ) ∞ (fun q : (B × ℂ) × Raw ↦ q.1.2) :=
    (contDiff_snd.comp contDiff_fst).contMDiff
  have hThird : ContMDiffOn I₀ Iₛ ∞ (retract ∘ Prod.snd) O :=
    hRetract.comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : (B × ℂ) × Raw → Raw)).contMDiff.contMDiffOn
      (fun _ hq ↦ hq.2)
  have hf : ContMDiffOn I₀ (𝓘(ℝ,B).prod (𝓘(ℝ,ℂ).prod Iₛ)) ∞ f O :=
    hFirst.contMDiffOn.prodMk (hSecond.contMDiffOn.prodMk hThird)
  have hm : MapsTo f O ((G).transportParameters ×ˢ d₀.val.surface ×ˢ (univ : Set P)) :=
    fun _ hq ↦ ⟨hU hq.1.1,DiscBoundaryExpansion.openDisc_subset_surface d₀.val hq.1.2,mem_univ _⟩
  exact (hD.comp hf hm).contDiffOn

end JainFirst.NativeInterface.V2
