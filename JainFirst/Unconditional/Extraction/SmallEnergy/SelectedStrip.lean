module

public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedInterior
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedLabels
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-! Uniform small-energy bounds on the actual selected strips. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "ω" => sphereProductForm Dt
local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "B" X:max => graphBranes G φ (V2.decoration X)

private abbrev StripBound (D : Floer.StripData (ω)) (L₀ L₁ : Set Mₛ) (δ C : ℝ) : Prop :=
  ∀ (x y : Floer.HamiltonianChord D L₀ L₁) (u : Floer.Strip D x y)
    ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
    let m := r ^ 2 + ∫ w in ball z r ∩ Floer.closedStrip, Floer.stripDensity D u.map w
    m < δ → r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion Dt ∘ Floer.stripMap u.map)
        Floer.closedStrip z‖ ^ 2 ≤ C * m ∧
      r ^ 2 * floerEnergyDensityWithin (ω) (fun _ _ ↦ 0) (fun w p ↦ D.hamiltonian (w.2, p))
        (Floer.stripMap u.map) Floer.closedStrip z ≤ C * m

private theorem exists_smallEnergy_selectedPair (X Y : Label) :
    ∃ δ > 0, ∃ C ≥ 0, StripBound (Polygon.selectedPair G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y) δ C := by
  let B₀ := B X
  let B₁ := B Y
  let : CompactSpace B₀.carrier := selectedBrane_compactSpace G φ X
  let : CompactSpace B₁.carrier := selectedBrane_compactSpace G φ Y
  let : B₀.model.Boundaryless := selectedBrane_boundaryless G φ X
  let : B₁.model.Boundaryless := selectedBrane_boundaryless G φ Y
  let : IsManifold B₀.model ∞ B₀.carrier := selectedBrane_isManifold G φ X
  let : IsManifold B₁.model ∞ B₁.carrier := selectedBrane_isManifold G φ Y
  let D := Polygon.selectedPair G φ X Y
  obtain ⟨δ, hδ, C, hC, hbound⟩ := exists_smallEnergy_strip
    (I₀ := B₀.model) (I₁ := B₁.model) (sphereProductForm_isSymplectic Dt).isNondegenerate
    ((sphereProductInclusion_contMDiff Dt).of_le (by simp))
    (sphereProductInclusion_isEmbedding Dt)
    (Native.Slice.Block.productStructure_compatible Dt).tames
    (selectedBrane_isLagrangianEmbedding G φ X) (selectedBrane_isLagrangianEmbedding G φ Y)
    D (Polygon.selectedPair_ends G φ X Y)
  refine ⟨δ, hδ, C, hC, ?_⟩
  rw [← selectedBrane_range G φ X, ← selectedBrane_range G φ Y]
  exact hbound

/-- Uniform small-energy control of the ambient derivative and the intrinsic perturbed density
on the entire closed strip. The constants work for all seeds and all ordered decorated labels. -/
theorem selected_smallEnergy_strip :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (a : Λ) (X Y : Label)
      (x y : (Polygon.selectedGeometry G φ a).Generators X Y)
      (u : Floer.Strip ((Polygon.selectedGeometry G φ a).pairData X Y) x y)
      ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      let D := (Polygon.selectedGeometry G φ a).pairData X Y
      let m := r ^ 2 + ∫ w in ball z r ∩ Floer.closedStrip, Floer.stripDensity D u.map w
      m < δ → r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion Dt ∘ Floer.stripMap u.map)
          Floer.closedStrip z‖ ^ 2 ≤ C * m ∧
        r ^ 2 * floerEnergyDensityWithin (ω) (fun _ _ ↦ 0) (fun w p ↦ D.hamiltonian (w.2, p))
          (Floer.stripMap u.map) Floer.closedStrip z ≤ C * m := by
  classical
  let Pairs := Label × Label
  choose δ₀ hδ₀ C₀ _hC₀ hpair using fun p : Pairs ↦ exists_smallEnergy_selectedPair G φ p.1 p.2
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finset (Finset.univ : Finset Pairs) δ₀
    (fun p _ ↦ hδ₀ p)
  obtain ⟨C, hC, hCle⟩ := exists_nonneg_ge_of_finset (Finset.univ : Finset Pairs) C₀
  refine ⟨δ, hδ, C, hC, fun a X Y ↦ ?_⟩
  change StripBound ((Polygon.selectedGeometry G φ a).pairData X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y) δ C
  rw [Polygon.selectedGeometry_pairData]
  intro x y u z r hz hr hr4
  dsimp only
  intro hsmall
  let D := Polygon.selectedPair G φ X Y
  have hmass : 0 ≤ r ^ 2 + ∫ w in ball z r ∩ Floer.closedStrip, Floer.stripDensity D u.map w := by
    apply add_nonneg (sq_nonneg r)
    have hS : MeasurableSet (ball z r ∩ Floer.closedStrip) :=
      measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
    refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hS).2 ?_)
    filter_upwards [closedStrip_ae_le_openStrip (S := ball z r ∩ Floer.closedStrip)
      inter_subset_right] with w hw hwS
    exact u.density_nonneg (hw hwS)
  obtain ⟨hDeriv, hDensity⟩ := hpair (X, Y) x y u hz hr hr4
    (hsmall.trans_le (hδle (X, Y) (Finset.mem_univ _)))
  have hMul := mul_le_mul_of_nonneg_right (hCle (X, Y) (Finset.mem_univ _)) hmass
  exact ⟨hDeriv.trans hMul, hDensity.trans hMul⟩

end JainFirst.Unconditional.Extraction.SmallEnergy
