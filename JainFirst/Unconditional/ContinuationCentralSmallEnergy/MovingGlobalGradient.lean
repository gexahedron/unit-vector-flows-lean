module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingCentralGradient
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedBoundary

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open ContinuationEndWindowPassage Extraction.SmallEnergy StripCompactness Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιg" => (Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F))
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))


/-- The central moving estimate and two exact endpoint estimates give a
single bound on every original window of the closed strip. -/
theorem exists_original_moving_global_gradient
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile P)
    {K : Set M} (hK : IsCompact K)
    {Pneg Ppos : StripData form} (hneg : D.ExactOnStripData Pneg (Iic 0))
    (hpos : D.ExactOnStripData Ppos (Ici 1))
    {Lneg Lpos : Set M}
    {δneg δpos Cneg Cpos : ℝ}
    (hδneg : 0 < δneg) (hδpos : 0 < δpos) (hCneg : 0 ≤ Cneg) (hCpos : 0 ≤ Cpos)
    (hGneg : LocalGradientEstimate Pneg ι Lneg (range j₁) K δneg Cneg)
    (hGpos : LocalGradientEstimate Ppos ι Lpos (range j₁) K δpos Cpos)
    (hLneg : ∀ s ∈ Iic (0 : ℝ),
      cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) P = Lneg)
    (hLpos : ∀ s ∈ Ici (1 : ℝ),
      cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s)) P = Lpos) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) P)
        (fun _ ↦ range j₁) input output), MapsTo (stripMap u.map) closedStrip K →
      ∀ ⦃z : R2⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p) := by
  obtain ⟨δg,hδg,Cg,hCg,hG⟩ :=
    exists_original_moving_central_gradient W forward hf D hj₀ hj₁ hclosed₀ hclosed₁ hLower hK
  let δ := min δg (min δneg δpos)
  let C := Cg + Cneg + Cpos
  refine ⟨δ,lt_min hδg (lt_min hδneg hδpos),C,by positivity,?_⟩
  intro input output u hconf z r hz hr hr4 hE
  have hm : 0 ≤ r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p :=
    add_nonneg (sq_nonneg _) (continuation_ball_mass_nonneg u z r)
  have hmono (c : ℝ) (hc : c ≤ C) :
      c * (r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p) ≤
        C * (r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity D u.map p) :=
    mul_le_mul_of_nonneg_right hc hm
  have hd (p : R2) (hp : p ∈ ball z r) : |p.1 - z.1| < r := by
    have h := mem_ball.1 hp
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at h
    exact h.1
  by_cases hp : z.1 ≤ -(1/4)
  · exact (actual_collar_gradient hGneg u hneg hLneg (fun _ _ ↦ rfl) hz hr hr4
      (fun p h ↦ (show p.1 ≤ 0 by linarith [(abs_lt.1 (hd p h.1)).2]))
      (fun p h ↦ hconf h.2) (hE.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).trans
      (hmono Cneg (by dsimp [C]; linarith))
  by_cases hn : 1 + 1/4 ≤ z.1
  · exact (actual_collar_gradient hGpos u hpos hLpos (fun _ _ ↦ rfl) hz hr hr4
      (fun p h ↦ (show 1 ≤ p.1 by linarith [(abs_lt.1 (hd p h.1)).1]))
      (fun p h ↦ hconf h.2) (hE.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).trans
      (hmono Cpos (by dsimp [C]; linarith))
  have hsz : |z.1| ≤ 5/4 := abs_le.2 ⟨by linarith [lt_of_not_ge hp],by linarith [lt_of_not_ge hn]⟩
  exact (hG u hconf hz hsz hr hr4 (hE.trans_le (min_le_left _ _))).trans
    (hmono Cg (by dsimp [C]; linarith))

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_original_moving_global_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.exists_original_moving_global_gradient
