module

public import JainFirst.NativeInterface.V2.HarmonicBlockSeedRetraction
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedCoreSmooth
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedOperatorDomain

/-! Open finite-dimensional coefficient domains for the actual affine
Hamiltonian perturbation with its original Banach parameter norm. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2500000

variable {P E H Raw Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {Iₛ : ModelWithCorners ℝ E H} [MetricSpace P] [ChartedSpace H P]
  [NormedAddCommGroup Raw] [NormedSpace ℝ Raw] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  (κ : ℕ → ℂ → P → Y →L[ℝ] (ℂ →L[ℝ] ℝ))

local notation "G" => harmonicNormalizedSource hn d₀
local notation "B" => (Fin (n - 2) → ℝ)
theorem contDiffOn_harmonicBlockSeedRetractionSlot
    (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod Iₛ) 𝓘(ℝ,Y →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × P ↦ κ r q.1 q.2))
    (retract : Raw → P) {O₀ : Set Raw} (hO₀ : IsOpen O₀)
    (hRetract : ContMDiffOn 𝓘(ℝ,Raw) Iₛ ∞ retract O₀)
    {U : Set B} (hU : IsOpen U) (hUA : U ⊆ (G).transportParameters)
    {K : Set ℂ} (hK : IsClosed K) (hKD : K ⊆ openDisc)
    (hOff : ∀ p ∈ U, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ x : P, ∀ v : ℂ,
      blockSeedFamilyParameterCLM κ ((G).domain p) ((G).discTransport p z) x v = 0)
    (partner : Bool) :
    ContDiffOn ℝ ∞ (harmonicBlockSeedRetractionSlot hn d₀ δ κ retract partner)
      ((U ×ˢ (univ : Set ℂ)) ×ˢ O₀) := by
  let O : Set ((B × ℂ) × Raw) := (U ×ˢ openDisc) ×ˢ O₀
  let V := (U ×ˢ (Kᶜ : Set ℂ)) ×ˢ O₀
  let f₀ := harmonicBlockSeedRetractionSlot hn d₀ δ κ retract partner
  have hO : IsOpen O := (hU.prod isOpen_ball).prod hO₀
  have hV : IsOpen V := (hU.prod hK.isOpen_compl).prod hO₀
  have hInside : ContDiffOn ℝ ∞ f₀ O := by
    apply (contDiffOn_harmonicBlockSeedPhysicalSlot_retract (Iₛ := Iₛ)
      hn d₀ δ κ hκ retract hRetract hUA partner).congr
    intro q hq
    simp only [f₀,harmonicBlockSeedRetractionSlot,hq.1.2,ite_true]
  have hOutside : EqOn f₀ 0 V := by
    intro q hq
    by_cases hd : q.1.2 ∈ openDisc
    · have h := hOff q.1.1 hq.1.1 q.1.2 (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hd)
        hq.1.2 (retract q.2) (harmonicPhysicalDirection hn d₀ δ partner q.1)
      simpa only [f₀,harmonicBlockSeedRetractionSlot,hd,ite_true,harmonicBlockSeedPhysicalSlot,Pi.zero_apply] using h
    · simp only [f₀,harmonicBlockSeedRetractionSlot,hd,ite_false,Pi.zero_apply]
  have hZ : ContDiffOn ℝ ∞ f₀ V := contDiffOn_const.congr hOutside
  intro q hq
  by_cases hd : q.1.2 ∈ openDisc
  · have ho : q ∈ O := ⟨⟨hq.1.1,hd⟩,hq.2⟩
    exact ((hInside q ho).contDiffAt (hO.mem_nhds ho)).contDiffWithinAt
  · have hqV : q ∈ V := ⟨⟨hq.1.1, fun he ↦ hd (hKD he)⟩,hq.2⟩
    exact ((hZ q hqV).contDiffAt (hV.mem_nhds hqV)).contDiffWithinAt


end JainFirst.NativeInterface.V2
