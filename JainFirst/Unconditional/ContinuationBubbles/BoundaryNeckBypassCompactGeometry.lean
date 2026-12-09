module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassCompact
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassOldCases
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassFences

/-! For the actual fixed compact pair, the old signed trim centres and
scales give the precise finite-hole fences consumed by paid no-neck
attachment. No independently asserted clean-band or lens test remains. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 ContinuationRemovable ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option Elab.async false

variable {E : Type} [Fintype E]

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "Ω" => sphereProductForm (Dart E)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod IR IX
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {D : ContinuationData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)} {input output : C(ChordInterval,Dart E → UnitSphere)}

theorem compact_selected_boundary_bypass_of_original_old_charts
    (u : ℕ → ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    {δ : ℝ} {N : ℕ} (P : PhysicalAffinePacking u δ N)
    {τ m : ℕ → ℕ} (hτ : StrictMono τ) (hm : Tendsto m atTop atTop)
    (hPaidClosed : ∀ᶠ n in atTop, P.covered (m n) (τ n) ⊆ closedStrip)
    (hPaid : Tendsto (fun n ↦ P.coveredMass (m n) (τ n)) atTop (𝓝 P.physicalArea))
    {Region : ℕ → Set R2} (hRegion : ∀ n, Region n ⊆ closedStrip)
    (hResidual : Tendsto (fun n ↦ ∫ z in Region n \ P.covered (m n) (τ n),
      continuationDensity D (u (P.subsequence (τ n))).map z) atTop (𝓝 0))
    (shift : ℕ → ℝ) (D' : ContinuationData Ω) (upper : Bool)
    (hBrane : CompactRemovalBraneAt (if upper then L₁ else L₀)) {p : R2}
    (hp : p.2 = if upper then 1 else 0)
    (hData : CompactBubbleLocalDatum u (P.subsequence ∘ τ) shift D' p)
    {x y : X} (hx : x ∈ (if upper then L₁ else L₀))
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {ε d ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hI : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    (hO : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    (F₀ : Finset ℂ) (hF0 : 0 ∉ F₀)
    {μ : ℝ} (hμ : 0 < μ) :
    let B := boundarySourceAffine upper p
    let w := selectedBubbleWindowMap u (P.subsequence ∘ τ) shift
    let Bc := LInv ∘ B
    let allowed (n : ℕ) := Bc ⁻¹' ((fun z : ℂ ↦ z + (shift n : ℂ)) ⁻¹' (L ⁻¹' Region n))
    let oldCentre (i : Fin N) (n : ℕ) :=
      boundarySourceAffineInv upper p (L (P.center i (τ n)-(shift n : ℂ)))
    let oldScale (i : Fin N) (n : ℕ) := if upper then -P.scale i (τ n) else P.scale i (τ n)
    (∀ᶠ n in atTop, HP ∩ ball (c n) (μ*ρ n) ⊆ allowed n) →
    (∀ i,
      (∃ A R : ℝ, (∀ᶠ n in atTop, ‖oldCentre i n-c n‖ ≤ A*ε n) ∧
        (∀ᶠ n in atTop, |oldScale i n| ≤ R*ε n)) ∨
      (∃ q ∈ F₀, Tendsto (fun n ↦ (oldCentre i n-c n)/(d n : ℂ)) atTop (𝓝 q) ∧
        Tendsto (fun n ↦ oldScale i n/d n) atTop (𝓝 0)) ∨
      (∃ q ∈ P.attachment i, ∃ γ > 0,
        Tendsto (fun n ↦ (c n-oldCentre i n)/(oldScale i n : ℂ)) atTop (𝓝 q) ∧
        (∀ᶠ n in atTop, γ*ρ n ≤ |oldScale i n|)) ∨
      (∃ γ > 0, (∀ᶠ n in atTop, 0 < ‖oldCentre i n-c n‖) ∧
        (∀ᶠ n in atTop, γ*ρ n ≤ ‖oldCentre i n-c n‖) ∧
        Tendsto (fun n ↦ |oldScale i n|/‖oldCentre i n-c n‖) atTop (𝓝 0))) →
    ∀ {parent child : ℝ → X},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦ w n (B (c n + ((ρ n*t : ℝ) : ℂ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild, Tendsto (fun n ↦ w n (B (c n + ((ε n*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) →
      x = y := by
  classical
  dsimp only
  intro hAllowed hClass parent child hParent hChild rParent rChild hrParent hOut hIn
  have hConstants : ∃ l u₀ : ℝ, 0 < l ∧ (∀ q ∈ F₀, l ≤ ‖q‖/2) ∧ (∀ q ∈ F₀, 2*‖q‖ ≤ u₀) := by
    by_cases hNE : (↑F₀ : Set ℂ).Nonempty
    · obtain ⟨x,hx₀,hxMin⟩ := F₀.finite_toSet.isCompact.exists_isMinOn hNE continuous_norm.continuousOn
      obtain ⟨y,hy₀,hyMax⟩ := F₀.finite_toSet.isCompact.exists_isMaxOn hNE continuous_norm.continuousOn
      have hxN : x ≠ 0 := fun h ↦ hF0 (h ▸ hx₀)
      refine ⟨‖x‖/2,2*‖y‖,half_pos (norm_pos_iff.mpr hxN),?_,?_⟩
      · intro q hq
        exact div_le_div_of_nonneg_right (show ‖x‖ ≤ ‖q‖ from hxMin hq) (by norm_num)
      · intro q hq
        exact mul_le_mul_of_nonneg_left (show ‖q‖ ≤ ‖y‖ from hyMax hq) (by norm_num)
    · exact ⟨1,1,one_pos,fun x hx ↦ (hNE ⟨x,hx⟩).elim,fun x hx ↦ (hNE ⟨x,hx⟩).elim⟩
  obtain ⟨l,u₀,hl,hlF,huF⟩ := hConstants
  obtain ⟨α,γ,hγ,hCases⟩ := P.signedBoundary_old_trim_cases upper p shift hτ
    (c := c) (ε := ε) (d := d) (ρ := ρ) (fun n ↦ (hε n).le) (fun n ↦ (hρ n).le) F₀ hClass
  have hOld := P.signedBoundary_fixed_core_old_envelopes upper p shift τ
    (c := c) (ε := ε) (d := d) (ρ := ρ) hd F₀ hF0 hlF huF α γ hCases
  obtain ⟨hLens,hInner,hOuter⟩ :=
    native_boundary_neck_fixed_core_fences_of_actual_old_envelopes hcR hε hd hρ hI hO hμ hAllowed F₀
      (fun k ↦ ⟨α k,l,u₀,γ k,hl,hγ k,hOld k⟩)
  exact compact_selected_boundary_bypass_of_original_paid_cores u P hτ hm hPaidClosed hPaid hRegion hResidual
    shift D' upper hBrane hp hData hx hc hcR hε hd hρ hε₀ hd₀ hρ₀ hI hO (insert 0 F₀)
    hLens hInner hOuter hParent hChild hrParent hOut hIn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_bypass_of_original_old_charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.compact_selected_boundary_bypass_of_original_old_charts
