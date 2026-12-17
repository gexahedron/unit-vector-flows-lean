module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GaugedGraphEquation
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphVerticalTame
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TameGraphWindow
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphValues
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MovingAmbientGradient
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphEmbedding
import all JainFirst.StripCompactnessRescaling

/-! The exact moving-frame graph for arbitrary physical maps.  The same
smooth target inverse is used on the sequence and its eventual central
limit, with no change of source, Hamiltonian or boundary track. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  ContinuationCentralSmallEnergy JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Apply the inverse of the actual prescribed tapered gauge to the literal
physical source graph. This also applies to central limit maps. -/
def inversePhysicalSourceGraph (v : R2 → M) : R2 → R2 × M :=
  fun z ↦ (physicalGraphGauge W forward).symm (z,v z)

theorem inversePhysicalSourceGraph_smooth {v : R2 → M} {S : Set R2}
    (hv : ContMDiffOn Ib I ∞ v S) :
    ContMDiffOn Ib Ig ∞ (inversePhysicalSourceGraph W forward v) S :=
  (physicalGraphGauge W forward).symm.contMDiff.comp_contMDiffOn
    (contMDiff_id.contMDiffOn.prodMk hv)

theorem inversePhysicalSourceGraph_first (v : R2 → M) (z : R2) :
    (inversePhysicalSourceGraph W forward v z).1 = z := rfl

theorem inversePhysicalSourceGraph_recover (v : R2 → M) (z : R2) :
    physicalGraphGauge W forward (inversePhysicalSourceGraph W forward v z) = (z,v z) :=
  (physicalGraphGauge W forward).apply_symm_apply _

theorem inversePhysicalSourceGraph_eq_straightened
    (u : C(ChordInterval × ChordInterval, M)) :
    EqOn (inversePhysicalSourceGraph W forward (stripMap u))
      (straightenedSourceGraph W forward u) Floer.closedStrip := by
  intro z hz
  apply (physicalGraphGauge W forward).injective
  change physicalGraphGauge W forward (inversePhysicalSourceGraph W forward (stripMap u) z) =
    physicalGraphGauge W forward (straightenedSourceGraph W forward u z)
  rw [inversePhysicalSourceGraph_recover, physicalGraphGauge_recover W forward u hz]

/-- At every original interior source point the inverse graph solves
the actual pulled-back graph equation. -/
theorem inversePhysicalSourceGraph_equation {form : SmoothTwoForm I M}
    (hf : form.IsNondegenerate) {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output) {z : R2} (hz : z ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationGaugedGraphACS W forward hf D).almostComplexStructureAt
        (inversePhysicalSourceGraph W forward (stripMap u.map) z))
      (mfderiv Ib Ig (inversePhysicalSourceGraph W forward (stripMap u.map)) z).toLinearMap := by
  have hn : (Floer.closedStrip : Set R2) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  have he : inversePhysicalSourceGraph W forward (stripMap u.map) =ᶠ[𝓝 z]
      straightenedSourceGraph W forward u.map :=
    Filter.eventually_of_mem hn (fun _ h ↦ inversePhysicalSourceGraph_eq_straightened W forward u.map h)
  rw [he.eq_of_nhds, he.mfderiv_eq]
  exact continuation_gauged_graph_equation W forward hf u hz

/-- No stationarity hypothesis is imposed. The physical moving lower
label is carried to the outgoing original graph label at every source point. -/
theorem inversePhysicalSourceGraph_lower {form : SmoothTwoForm I M} {D : ContinuationData form}
    {K : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D
      (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) K) upper input output)
    {z : R2} (hz : z.2 = 0) :
    inversePhysicalSourceGraph W forward (stripMap u.map) z ∈
      {q : R2 | q.2 = 0} ×ˢ cobordismFixedBoundaryLower W.outgoingProfile K := by
  have hsz : z ∈ Floer.closedStrip := by simp [Floer.closedStrip,hz]
  rw [inversePhysicalSourceGraph_eq_straightened W forward u.map hsz]
  exact straightenedSourceGraph_lower W forward u.map K hz (u.atLower _)

/-- The upper label is unchanged by the gauge, not replaced by a model label. -/
theorem inversePhysicalSourceGraph_upper {form : SmoothTwoForm I M} {D : ContinuationData form}
    {lower : ChordInterval → Set M} {K : Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower (fun _ ↦ K) input output)
    {z : R2} (hz : z.2 = 1) :
    inversePhysicalSourceGraph W forward (stripMap u.map) z ∈
      {q : R2 | q.2 = 1} ×ˢ K := by
  have hsz : z ∈ Floer.closedStrip := by simp [Floer.closedStrip,hz]
  rw [inversePhysicalSourceGraph_eq_straightened W forward u.map hsz]
  exact straightenedSourceGraph_upper W forward u.map hz (u.atUpper _)

/-- Every original moving lower track is closed whenever the retained
outgoing lower label is closed. This holds for all times and both directions. -/
theorem moving_lower_track_isClosed
    {K : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    (hClosed : IsClosed (cobordismFixedBoundaryLower W.outgoingProfile K))
    (c : ChordInterval) :
    IsClosed (cobordismFixedBoundaryLower (movingProfile W forward c) K) := by
  let G := planarGaugeDiffeomorph (D := F) W (movingBoundaryClock forward c)
  have hset : cobordismFixedBoundaryLower (movingProfile W forward c) K =
      G.symm ⁻¹' cobordismFixedBoundaryLower W.outgoingProfile K := by
    ext x
    have h := planarGaugeMotion_lower_iff W forward c (G.symm x) K
    have hEq : planarGaugeMotion W (movingBoundaryClock forward c) (G.symm x) = x :=
      G.apply_symm_apply x
    rwa [hEq] at h
  rw [hset]
  exact hClosed.preimage G.symm.contMDiff.continuous


section Window

variable {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιg" => (Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F))
local notation "L" => Complex.equivRealProdCLM

/-- On every original compact source window, the actual moving continuation
sequence and its physical limit have the same all-order closed-strip chart
jets. The tame graph neighborhood is constructed from their compact image. -/
theorem native_moving_window_smooth_and_jets
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {Klabel : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hf.IsLagrangianEmbedding I₀ j₀) (hj₁ : hf.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile Klabel)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip D
      (fun s ↦ cobordismFixedBoundaryLower (movingProfile W forward s) Klabel)
      (fun _ ↦ range j₁) input output)
    {K : Set M} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) Floer.closedStrip K)
    {v : R2 → M} {V A : Set R2} (hV : IsOpen V) (hA : IsCompact A)
    (hVA : Floer.closedStrip ∩ V ⊆ A)
    (hv : ContinuousOn v (Floer.closedStrip ∩ V))
    (hvK : MapsTo v (Floer.closedStrip ∩ V) K)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop (Floer.closedStrip ∩ V))
    (hgrad : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ StripCompactness.complexStrip ∩ L ⁻¹' V →
      ∃ C, ∀ n, ∀ z ∈ L '' Q,
        ‖fderivWithin ℝ (ι ∘ stripMap (u n).map) Floer.closedStrip z‖ ≤ C) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (v ∘ L) (StripCompactness.complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map ∘ L)
        StripCompactness.complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) StripCompactness.complexStrip) atTop
      ((StripCompactness.complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source) := by
  let G := physicalGraphGauge (F := F) W forward
  let w (n : ℕ) := inversePhysicalSourceGraph W forward (stripMap (u n).map)
  let wLim := inversePhysicalSourceGraph W forward v
  have hGraphValues := graph_values_on_compact hA hK hVA G.symm.contMDiff.continuous
    (fun n z hz ↦ hConf n hz.1) hvK hval
  have hw (n : ℕ) : ContMDiffOn Ib Ig ∞ (w n) (Floer.closedStrip ∩ V) :=
    inversePhysicalSourceGraph_smooth W forward ((u n).smooth.mono inter_subset_left)
  have he : Isometry ιg :=
    isometry_id.prodMap (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry F)
  have he' : IsImmersion Ig 𝓘(ℝ, R2 × Y) ∞ ιg :=
    source_graph_embedding_isImmersion (ι).isImmersion
  let P : R2 × M → M := fun q ↦ (G q).2
  have hP : ContMDiff Ig I ∞ P := contMDiff_snd.comp G.contMDiff
  have hEq : ∀ n, ∀ z ∈ openStrip ∩ V,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((continuationGaugedGraphACS W forward hf D).almostComplexStructureAt (w n z))
        (mfderiv Ib Ig (w n) z).toLinearMap :=
    fun n _ hz ↦ inversePhysicalSourceGraph_equation W forward hf (u n) hz.1
  have htr₀ : ∀ n, ∀ z ∈ Floer.closedStrip ∩ V, z.2 = 0 →
      w n z ∈ {q : R2 | q.2 = 0} ×ˢ range j₀ := by
    intro n z hz hz0
    rw [hLower]
    exact inversePhysicalSourceGraph_lower W forward (u n) hz0
  have htr₁ : ∀ n, ∀ z ∈ Floer.closedStrip ∩ V, z.2 = 1 →
      w n z ∈ {q : R2 | q.2 = 1} ×ˢ range j₁ :=
    fun n _ _ hz1 ↦ inversePhysicalSourceGraph_upper W forward (u n) hz1
  have hGradGraph (Q : Set ℂ) (hQ : IsCompact Q)
      (hQS : Q ⊆ StripCompactness.complexStrip ∩ L ⁻¹' V) :
      ∃ C, ∀ n, ∀ z ∈ Q,
        ‖fderivWithin ℝ (ιg ∘ w n ∘ L) StripCompactness.complexStrip z‖ ≤ C := by
    obtain ⟨C,hC⟩ := moving_graph_compact_gradient W forward hK u hConf hQ
      (fun _ hz ↦ (hQS hz).1)
      (hgrad Q hQ hQS)
    refine ⟨C,fun n z hz ↦ ?_⟩
    have heq : EqOn (ιg ∘ w n ∘ L)
        (ιg ∘ straightenedSourceGraph W forward (u n).map ∘ L) StripCompactness.complexStrip := by
      intro q hq
      exact congrArg ιg (inversePhysicalSourceGraph_eq_straightened W forward (u n).map hq)
    rw [fderivWithin_congr heq (heq (hQS hz).1)]
    exact hC n z hz
  have hLimitCont : ContinuousOn wLim (Floer.closedStrip ∩ V) :=
    G.symm.contMDiff.continuous.comp_continuousOn (continuous_id.continuousOn.prodMk hv)
  have h := tame_graph_window_smooth_readback hf (continuationGaugedGraphACS W forward hf D)
    (gaugedGraphACS_horizontal W forward hf D) (gaugedGraphACS_vertical_tame W forward hf D)
    hj₀ hj₁ hc₀ hc₁ he he' hP hV hGraphValues.1 hGraphValues.2.1 hGraphValues.2.2.1 hw
    hLimitCont hGraphValues.2.2.2 hEq htr₀ htr₁ hGradGraph
  have hRead (f : R2 → M) : P ∘ inversePhysicalSourceGraph W forward f = f := by
    funext z
    exact congrArg Prod.snd (inversePhysicalSourceGraph_recover W forward f z)
  have hW (n : ℕ) : P ∘ w n = stripMap (u n).map := hRead _
  have hWL : P ∘ wLim = v := hRead _
  have hReadG (f : R2 → M) : P ∘ (fun z ↦ G.symm (z,f z)) = f := hRead f
  simpa only [← Function.comp_assoc, hReadG] using h

end Window

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_smooth

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_eq_straightened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_eq_straightened

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_equation

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_lower

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.inversePhysicalSourceGraph_upper

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.moving_lower_track_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.moving_lower_track_isClosed


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_moving_window_smooth_and_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_moving_window_smooth_and_jets
