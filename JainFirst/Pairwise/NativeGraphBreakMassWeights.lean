module

public import JainFirst.Floer.HamiltonianBreakNeckCloseness
public import JainFirst.Floer.StripBreakMassBudget
public import JainFirst.Pairwise.NativeGraphBreakRetracts
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart

/-!
# Actual graph-stage weights from the original neck masses

The literal vertex and intermediate edge stage provide all smooth compact
Lagrangian embeddings and the Euclidean inclusion themselves. Uniformly
vanishing local mass on the three necks now gives the exact product of
unit monomials, without assuming any class or weight conservation.
-/

@[expose] public noncomputable section

open Classical Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- At the actual graph stage, two converging translated bodies and vanishing
original local neck masses force the unit monomial weight to multiply. All
ambient inclusions, compact Lagrangian embeddings and neighbourhood retracts
are the actual constructed graph ones. -/
theorem eventually_actualStageStripUnitMonomial_eq_two_level_of_local_mass
    {K : Type} [CommMonoid K] {s : Finset E}
    {D : StripData (sphereProductForm (Dart E))}
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage s)}
    (hDisc : IsDiscrete (G.vertexConstraint ∩ chordFlow D 0 1 ⁻¹' edgeStage s))
    (f : E → Kˣ) (w : ℕ → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (a b R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (horder : ∀ᶠ n in atTop, a n + R n ≤ b n - R n)
    (hBodyL : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
      dist ((w n).map (stripParameter (r + a n), t)) (u.map (stripParameter r, t)) < ε)
    (hBodyR : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
      dist ((w n).map (stripParameter (r + b n), t)) (v.map (stripParameter r, t)) < ε)
    (hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ∈ twoLevelRealNeckSet (a n) (b n) (R n),
        (∫ z in StripCompactness.affineFootprint (r : ℂ) 1
          (StripCompactness.complexStrip ∩ closedBall 0 2), (w n).complexDensity z) < ε) :
    ∀ᶠ n in atTop, (∏ e, f e ^ stageStripExponent G φ (w n) e) =
      (∏ e, f e ^ stageStripExponent G φ u e) * (∏ e, f e ^ stageStripExponent G φ v e) := by
  classical
  have hω := sphereProductForm_isSymplectic (Dart E)
  let B := NativeInterface.V2.graphBranes G φ V2.Label.vertex
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ V2.Label.vertex
  let : CompactSpace B.carrier := compact_graphBrane_carrier G φ V2.Label.vertex
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ V2.Label.vertex).1
  have hjV := graphLagrangianObligation G φ .vertex
  have hctrl := Strip.eventually_twoLevelCutControl_of_local_mass
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    hω hjV (nativeStageParam_isLagrangianEmbedding s)
    (range_vertexBraneParam G φ).symm (range_nativeStageParam s).symm hDisc
    w u v hA a b R hR horder hBodyL hBodyR hMass
  exact eventually_actualStageStripUnitMonomial_eq_two_level_of_cut_controls G φ f w u v hctrl

/-- Exact recovery of the two level energies in the original buffered bodies,
together with the native total energy, suffices for the actual graph weight
identity. Both the no-neck and class-conservation conclusions are derived. -/
theorem eventually_actualStageStripUnitMonomial_eq_two_level_of_energy_budget
    {K : Type} [CommMonoid K] {s : Finset E}
    {D : StripData (sphereProductForm (Dart E))}
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage s)}
    (hDisc : IsDiscrete (G.vertexConstraint ∩ chordFlow D 0 1 ⁻¹' edgeStage s))
    (f : E → Kˣ) (w : ℕ → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (a b R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (horder : ∀ᶠ n in atTop, a n + R n ≤ b n - R n)
    (hBodyL : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
      dist ((w n).map (stripParameter (r + a n), t)) (u.map (stripParameter r, t)) < ε)
    (hBodyR : ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R n) (R n), ∀ t : ChordInterval,
      dist ((w n).map (stripParameter (r + b n), t)) (v.map (stripParameter r, t)) < ε)
    (hE : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (u.energy + v.energy)))
    (h₁ : Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody (a n) (R n),
      (w n).complexDensity z) atTop (𝓝 u.energy))
    (h₂ : Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody (b n) (R n),
      (w n).complexDensity z) atTop (𝓝 v.energy)) :
    ∀ᶠ n in atTop, (∏ e, f e ^ stageStripExponent G φ (w n) e) =
      (∏ e, f e ^ stageStripExponent G φ u e) * (∏ e, f e ^ stageStripExponent G φ v e) := by
  exact eventually_actualStageStripUnitMonomial_eq_two_level_of_local_mass G φ hDisc f w u v
    hA a b R hR horder hBodyL hBodyR
    (Strip.local_neck_mass_small_of_two_level_energy w u v a b R hR horder hE h₁ h₂)

/-- Ordinary convergence of the two translated bodies on every fixed window,
their original compact-body masses, and the total two-level energy suffice
for the eventual literal graph coefficient product on the full sequence.
Growing windows are selected, local mass and physical neck control are
derived, and the contradiction argument removes the selected subsequence. -/
theorem eventually_actualStageStripUnitMonomial_eq_two_level_of_compact_body_convergence
    {K : Type} [CommMonoid K] {s : Finset E}
    {D : StripData (sphereProductForm (Dart E))}
    {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage s)}
    (hDisc : IsDiscrete (G.vertexConstraint ∩ chordFlow D 0 1 ⁻¹' edgeStage s))
    (f : E → Kˣ) (w : ℕ → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    {A : ℝ} (hA : ∀ n, (w n).energy ≤ A)
    (a b : ℕ → ℝ) (hsep : Tendsto (fun n ↦ b n - a n) atTop atTop)
    (hBodyL : ∀ C ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ r ∈ Icc (-C) C, ∀ t : ChordInterval,
        dist ((w n).map (stripParameter (r + a n), t)) (u.map (stripParameter r, t)) < ε)
    (hBodyR : ∀ C ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ r ∈ Icc (-C) C, ∀ t : ChordInterval,
        dist ((w n).map (stripParameter (r + b n), t)) (v.map (stripParameter r, t)) < ε)
    (hE : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (u.energy + v.energy)))
    (h₁ : ∀ C : ℝ, Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody (a n) C,
      (w n).complexDensity z) atTop (𝓝 (∫ z in twoLevelAccountingBody 0 C, u.complexDensity z)))
    (h₂ : ∀ C : ℝ, Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody (b n) C,
      (w n).complexDensity z) atTop (𝓝 (∫ z in twoLevelAccountingBody 0 C, v.complexDensity z))) :
    ∀ᶠ n in atTop, (∏ e, f e ^ stageStripExponent G φ (w n) e) =
      (∏ e, f e ^ stageStripExponent G φ u e) * (∏ e, f e ^ stageStripExponent G φ v e) := by
  classical
  by_contra hbad
  have hfreq : ∃ᶠ n in atTop, ¬ ((∏ e, f e ^ stageStripExponent G φ (w n) e) =
      (∏ e, f e ^ stageStripExponent G φ u e) * (∏ e, f e ^ stageStripExponent G φ v e)) :=
    not_eventually.1 hbad
  obtain ⟨ν, hν, hfail⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨σ, R, hσ, hR, horder, hbl, hbr, hm₁, hm₂⟩ :=
    exists_growing_two_level_body_windows
      (fun n r t ↦ (w (ν n)).map (stripParameter r, t))
      (fun r t ↦ u.map (stripParameter r, t)) (fun r t ↦ v.map (stripParameter r, t))
      (fun n ↦ a (ν n)) (fun n ↦ b (ν n))
      (fun C n ↦ ∫ z in twoLevelAccountingBody (a (ν n)) C, (w (ν n)).complexDensity z)
      (fun C n ↦ ∫ z in twoLevelAccountingBody (b (ν n)) C, (w (ν n)).complexDensity z)
      (fun C ↦ ∫ z in twoLevelAccountingBody 0 C, u.complexDensity z)
      (fun C ↦ ∫ z in twoLevelAccountingBody 0 C, v.complexDensity z)
      u.energy v.energy (hsep.comp hν.tendsto_atTop)
      (fun C ε hε ↦ hν.tendsto_atTop.eventually (hBodyL C ε hε))
      (fun C ε hε ↦ hν.tendsto_atTop.eventually (hBodyR C ε hε))
      (fun C ↦ (h₁ C).comp hν.tendsto_atTop) (fun C ↦ (h₂ C).comp hν.tendsto_atTop)
      (Strip.tendsto_accountingBody_energy u tendsto_id)
      (Strip.tendsto_accountingBody_energy v tendsto_id)
  have heq := eventually_actualStageStripUnitMonomial_eq_two_level_of_energy_budget G φ hDisc f
    (fun n ↦ w (ν (σ n))) u v (fun n ↦ hA (ν (σ n)))
    (fun n ↦ a (ν (σ n))) (fun n ↦ b (ν (σ n))) R hR
    (Eventually.of_forall horder) hbl hbr
    ((hE.comp hν.tendsto_atTop).comp hσ.tendsto_atTop) hm₁ hm₂
  obtain ⟨n, hn⟩ := heq.exists
  exact hfail (σ n) hn

end JainFirst.Pairwise.GraphCoefficients
