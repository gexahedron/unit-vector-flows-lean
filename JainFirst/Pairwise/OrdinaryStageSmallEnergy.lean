module

public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedStrip
public import JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Uniform small-energy estimates for the same ordinary-stage family

For every member of the ordinary-stage class, the actual vertex and stage
branes supply the compact Lagrangian embeddings, the round product structure
is tame, and both original time-boundary structures are round. The existing
closed-strip estimate therefore applies to the actual datum of each stage.
A finite minimum of the thresholds and a finite upper bound of the constants
give one pair of constants for every stage of this same member, including its
protected base stage. The estimates hold on the entire closed strip, hence on
all required principal windows, and use the original strip density.

No regularity, compactification, convergence of maps, or selection of another
ordinary-stage member is assumed or concluded.
-/

@[expose] public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Mₛ" => Dt → UnitSphere
local notation "σ" => sphereProductForm Dt

private abbrev ordinaryStageStripSmallEnergyBound
    (A : StripData σ) (s : Finset E) (δ C : ℝ) : Prop :=
  ∀ (x y : HamiltonianChord A G.vertexConstraint (edgeStage s)) (u : Strip A x y)
    ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
    let m := r ^ 2 + ∫ w in ball z r ∩ Floer.closedStrip, stripDensity A u.map w
    m < δ →
      r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion Dt ∘ stripMap u.map)
          Floer.closedStrip z‖ ^ 2 ≤ C * m ∧
      r ^ 2 * floerEnergyDensityWithin σ (fun _ _ ↦ 0)
          (fun w p ↦ A.hamiltonian (w.2, p)) (stripMap u.map) Floer.closedStrip z ≤ C * m

private theorem ordinaryStage_exists_smallEnergy_strip_at_stage
    {a : Dt → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) :
    ∃ δ > 0, ∃ C ≥ 0, ordinaryStageStripSmallEnergyBound G (P.data s) s δ C := by
  let B₀ := graphBranes G φ Floer.V2.Label.vertex
  let : B₀.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace B₀.carrier := by
    dsimp [B₀, graphBranes]
    infer_instance
  let : IsManifold B₀.model ∞ B₀.carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (nativeStageModel s).Boundaryless := inferInstance
  let : CompactSpace (NativeStageCarrier s) := inferInstance
  let : IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s) :=
    (nativeStageBrane_valid s).1
  obtain ⟨δ, hδ, C, hC, hbound⟩ := exists_smallEnergy_strip
    (I₀ := B₀.model) (I₁ := nativeStageModel s)
    (sphereProductForm_isSymplectic Dt).isNondegenerate
    ((sphereProductInclusion_contMDiff Dt).of_le (by simp))
    (sphereProductInclusion_isEmbedding Dt)
    (Native.Slice.Block.productStructure_compatible Dt).tames
    (graphLagrangianObligation G φ Floer.V2.Label.vertex)
    (nativeStageParam_isLagrangianEmbedding s) (P.data s)
    (fun x ↦ ⟨roundBoundaryData G φ a F aL P s 0 (Or.inl rfl) x,
      roundBoundaryData G φ a F aL P s 1 (Or.inr rfl) x⟩)
  refine ⟨δ, hδ, C, hC, ?_⟩
  dsimp only [ordinaryStageStripSmallEnergyBound]
  rw [← range_vertexBraneParam G φ, ← range_nativeStageParam s]
  simpa only [B₀, graphBranes] using hbound

/-- Every member of the same ordinary-stage class has one positive
small-energy threshold and one nonnegative bound working simultaneously for
all of its actual stages, original full chord pairs and native strips. The
radius-squared source term and the original physical density are retained. -/
theorem ordinaryStageFamily_exists_smallEnergy_strip
    {a : Dt → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (s : Finset E)
      (x y : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
      (u : Strip (P.data s) x y) ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄,
      z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      let m := r ^ 2 + ∫ w in ball z r ∩ Floer.closedStrip, stripDensity (P.data s) u.map w
      m < δ →
        r ^ 2 * ‖fderivWithin ℝ (sphereProductInclusion Dt ∘ stripMap u.map)
            Floer.closedStrip z‖ ^ 2 ≤ C * m ∧
        r ^ 2 * floerEnergyDensityWithin σ (fun _ _ ↦ 0)
            (fun w p ↦ (P.data s).hamiltonian (w.2, p))
            (stripMap u.map) Floer.closedStrip z ≤ C * m := by
  classical
  choose δ₀ hδ₀ C₀ _hC₀ hstage using
    fun s : Finset E ↦ ordinaryStage_exists_smallEnergy_strip_at_stage G φ P s
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finset (Finset.univ : Finset (Finset E)) δ₀
    (fun s _ ↦ hδ₀ s)
  obtain ⟨C, hC, hCle⟩ := exists_nonneg_ge_of_finset
    (Finset.univ : Finset (Finset E)) C₀
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro s x y u z r hz hr hr4
  dsimp only
  intro hsmall
  have hmass : 0 ≤ r ^ 2 + ∫ w in ball z r ∩ Floer.closedStrip,
      stripDensity (P.data s) u.map w := by
    apply add_nonneg (sq_nonneg r)
    have hS : MeasurableSet (ball z r ∩ Floer.closedStrip) :=
      measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
    refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hS).2 ?_)
    filter_upwards [closedStrip_ae_le_openStrip (S := ball z r ∩ Floer.closedStrip)
      inter_subset_right] with w hw hwS
    exact u.density_nonneg (hw hwS)
  obtain ⟨hDeriv, hDensity⟩ := hstage s x y u hz hr hr4
    (hsmall.trans_le (hδle s (Finset.mem_univ _)))
  have hMul := mul_le_mul_of_nonneg_right (hCle s (Finset.mem_univ _)) hmass
  exact ⟨hDeriv.trans hMul, hDensity.trans hMul⟩

end JainFirst.Pairwise
