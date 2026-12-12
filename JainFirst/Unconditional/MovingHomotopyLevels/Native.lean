module

public import JainFirst.Unconditional.MovingHomotopyLevels.Levels
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! Assemble the exact moving profiles without a second choice of subsequence or profiles. -/

@[expose] public noncomputable section

open MeasureTheory Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open _root_.JainFirst.Pairwise hiding closedStrip
open ContinuationHomotopySmallEnergy Floer Floer.V4 Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds ContinuationCentralEquationPassage
  CompactHomotopyEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ, R2) IG)
local notation "X" => (R2 × (R2 × M))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "ιg" => Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιp" => Prod.map (id : R2 → R2) ιg
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

open Extraction.SmallEnergy ContinuationEndWindowPassage

set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

variable {D : ℕ → ContinuationData (nativeLiftedCollarForm.prod (sphereProductForm F))}
  {low : ℕ → ChordInterval → Set (CobordismFixedBoundaryAmbient (F → UnitSphere))}
  {x y : ℕ → C(ChordInterval,CobordismFixedBoundaryAmbient (F → UnitSphere))}

/-- A constant end label still has a smooth boundary clock, vanishing on
the upper edge. -/
theorem AutonomousAt.reading {s : ℕ → ℝ} {P : StripData form} {left L₀ : Set M}
    (h : AutonomousAt D low s P left) (hl : ∃ t, left = planarGaugeMotion W t '' L₀) :
    Reading W L₀ D low s (ContinuationData.ofStripData P) (fun _ ↦ left) := by
  obtain ⟨t,ht⟩ := hl
  let D' := ContinuationData.ofStripData P
  let κ' (p : ℝ × R2) := (1-p.2.2)*t
  have hc : ContDiff ℝ ∞ κ' :=
    (contDiff_const.sub contDiff_snd.snd).mul contDiff_const
  have he : D' = (SmoothFamily.constant D').data 0 :=
    data_eq_of_agreesAt fun z ↦ (SmoothFamily.constant_agrees D' 0 z).symm
  refine ⟨SmoothFamily.constant D',κ',fun _ ↦ 0,0,hc,?_,tendsto_const_nhds,?_,he,?_⟩
  · intro b z hz
    simp [κ',hz]
  · intro A hA
    filter_upwards [h A hA] with n hn z hz
    refine ⟨(hn z hz).1.trans (SmoothFamily.constant_agrees D' 0 z).symm,fun h0 ↦ ?_⟩
    rw [(hn z hz).2,ht,show κ' (0,z) = t by simp [κ',h0]]
  · intro z hz
    rw [ht,show κ' (0,z) = t by simp [κ',hz]]

variable {E₁ H₁ N₁ E₀ H₀ N₀ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

theorem native_levels {J : Type} [Fintype J]
    (hf : (form).IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ range j₁) (x n) (y n))
    {K : Set M} (hK : IsCompact K) (hwK : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    {δ C χ B : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hB : ∀ n, (u n).energy ≤ B)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in relativeBall z r, continuationDensity (D n) (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in relativeBall z r, continuationDensity (D n) (u n).map q))
    {P : Bool → StripData form} {left : Bool → Set M}
    (hχ : 0 < χ) (hχδ : χ ≤ δ/2) (hgap : ∀ b, LimitGap (P b) (left b) (range j₁) K χ)
    (hl : ∀ b, ∃ t, left b = planarGaugeMotion W t '' range j₀)
    {a : J → ℕ → ℝ} {H : J → ContinuationData form} {boundary : J → ℝ → Set M}
    (ha : ∀ i j, i ≠ j → Tendsto (fun n ↦ |a i n - a j n|) atTop atTop)
    (hRdg : ∀ i, Reading W (range j₀) D low (a i) (H i) (boundary i))
    (hEscape : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s, Far a σ s →
      ∃ (τ : ℕ → ℕ) (b : Bool), StrictMono τ ∧
        AutonomousAt (D ∘ σ ∘ τ) (low ∘ σ ∘ τ) (s ∘ τ) (P b) (left b)) :
    Levels u K (δ/2) B χ P left a H boundary := by
  have hp (σ : ℕ → ℕ) {s : ℕ → ℝ} {D' : ContinuationData form} {L' : ℝ → Set M}
      (hr : Reading W (range j₀) (D ∘ σ) (low ∘ σ) s D' L') :
      ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : R2 → M), StrictMono τ ∧
        Profile u K (δ/2) B (σ ∘ τ) (s ∘ τ) D' L' Z v :=
    passage W (x := x ∘ σ) (y := y ∘ σ) hf hj₀ hj₁ hc₀ hc₁ (fun n ↦ u (σ n))
      hK (fun n ↦ hwK (σ n)) hr hδ hC (fun n ↦ hB (σ n)) (fun n ↦ hEstimate (σ n))
  refine assemble u hχ hB ha ?_ ?_
  · intro i σ hσ
    obtain ⟨τ,Z,v,hτ,hv⟩ := hp σ ((hRdg i).keep W hσ)
    exact ⟨τ,hτ,Z,v,hv⟩
  intro σ hσ s hs d hd hmass
  obtain ⟨τ,b,hτ,he⟩ := hEscape σ hσ s hs
  obtain ⟨ρ,Z,v,hρ,hv⟩ := hp (σ ∘ τ) (he.reading W (hl b))
  let μ := σ ∘ τ ∘ ρ
  let t := s ∘ τ ∘ ρ
  have hex : AutonomousAt (D ∘ μ) (low ∘ μ) t (P b) (left b) := he.keep hρ
  refine ⟨τ ∘ ρ,hτ.comp hρ,?_,b,Z,v,hex,hv⟩
  exact autonomous_pay hf (D := D ∘ μ) (low := low ∘ μ) (x := x ∘ μ) (y := y ∘ μ)
    (U := range j₁) (P := P b) (v := v) (Z := Z)
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry F)
    ((ι).contMDiff.of_le (by simp)) (fun n ↦ u (μ n)) t
    (fun A hA ↦ (hex A hA).mono fun _ hn z hz ↦ (hn z hz).1)
    hδ hC (fun n ↦ hB (μ n)) (fun n ↦ hEstimate (μ n)) hv hχδ (hgap b) hd
    ((hτ.comp hρ).tendsto_atTop.eventually hmass)

end JainFirst.Unconditional.MovingHomotopyLevels
