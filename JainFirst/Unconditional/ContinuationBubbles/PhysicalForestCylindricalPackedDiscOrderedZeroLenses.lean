module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
import all JainFirst.StripBubble2Separation

/-! Simultaneous signed finite ghost lenses in the true native
cylindrical gauge, before comparing any parent or child marks. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale



theorem cylindrical_selected_boundary_lenses_of_zero_clean_mass
    {ι : Type} [Fintype ι]
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (hσ : StrictMono σ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {c : ι → ℕ → ℂ} (hc : ∀ i, Tendsto (c i) atTop (𝓝 0)) (hcR : ∀ i n, (c i n).im = 0)
    {d : ι → ℕ → ℝ} (hd : ∀ i n, 0 < d i n) (hd₀ : ∀ i, Tendsto (d i) atTop (𝓝 0))
    (Z : ι → Finset ℂ) :
    let B := boundarySourceAffine top q
    let w := selectedBubbleWindowMap u σ shift
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(Z i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c i n) (d i n) '' T),continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    ∃ (τ : ℕ → ℕ) (Q : ι → Target), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ i, Q i ∈ K ∧ (g.symm (q,Q i)).2 ∈ range j) ∧
      ∀ i z, z ∈ HP \ (↑(Z i) : Set ℂ) →
        Tendsto (fun n ↦ w (τ n) (B (planeRescale (c i (τ n)) (d i (τ n)) z))) atTop (𝓝 (Q i)) := by
  classical
  dsimp only
  intro hVoid
  let A := closedBall q 1
  let B := boundarySourceAffine top q
  let w := selectedBubbleWindowMap u σ shift
  let f (n : ℕ) := selectedShiftedBubbleDensity u σ shift n ∘ LInv ∘ B
  let good (n : ℕ) : Prop :=
    (∀ z ∈ SO ∩ L ⁻¹' A, LocalContinuationEquation D' (w n) (L z) ∧
      selectedShiftedBubbleDensity u σ shift n z = localContinuationDensity D' (w n) (L z)) ∧
    (∀ z ∈ A, z.2 = q.2 → (g.symm (z,w n z)).2 ∈ range j)
  let V (n : ℕ) := if good n then ball q 1 else ∅
  have hGood : ∀ᶠ n in atTop, good n := hData.native.and hTrace
  have hV (n : ℕ) : IsOpen (V n) := by
    by_cases hn : good n
    · simpa only [V,ite_eq_left hn] using (isOpen_ball : IsOpen (ball q 1))
    · simp [V,hn]
  have hVA (n : ℕ) : V n ⊆ A := by
    by_cases hn : good n
    · simpa only [V,ite_eq_left hn] using ball_subset_closedBall
    · simp [V,hn]
  have hGoodMem {n : ℕ} {z : R2} (hz : z ∈ V n) : good n := by
    by_contra hn
    simp [V,hn] at hz
  have hAt {z : R2} (hz : z ∈ openStrip) (hza : z ∈ A) : LInv z ∈ SO ∩ L ⁻¹' A := by
    have he := Complex.equivRealProdCLM.apply_symm_apply z
    refine ⟨?_,?_⟩
    · change (L (LInv z)).2 ∈ Ioo (0:ℝ) 1
      rwa [he]
    · change L (LInv z) ∈ A
      rwa [he]
  have hEq (n : ℕ) (z : R2) (hz : z ∈ openStrip ∩ V n) :
      LocalContinuationEquation D' (w n) z := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      ((hGoodMem hz.2).1 _ (hAt hz.1 (hVA n hz.2))).1
  have hfNative (n : ℕ) (z : ℂ) (hz : B z ∈ openStrip ∩ V n) :
      f n z = localContinuationDensity D' (w n) (B z) := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply,f,Function.comp_def] using
      ((hGoodMem hz.2).1 _ (hAt hz.1 (hVA n hz.2))).2
  obtain ⟨C,hC,U,hKU,htame⟩ := hData.tame_neighborhood
  let Ωg := (graphPlaneForm C hC.ne').prod Ω
  have hΩg : Ωg.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  let jG := Prod.map (graphBoundaryLine q.2) j
  have hLG : hΩg.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' q.2 hω hLag
  have hCG : IsClosed (range jG) := graphProductLabel_closed q.2 hClosed
  have hrj : range jG = {a : R2 | a.2 = q.2} ×ˢ range j := graphProductLabel_range q.2 j
  have hTr (z : R2) (hz : z.2 = q.2) (v : Target) (hv : (g.symm (z,v)).2 ∈ range j) :
      g.symm (z,v) ∈ range jG := by
    rw [hrj]
    have hf := (hFirst (g.symm (z,v))).symm.trans (congrArg Prod.fst (g.apply_symm_apply (z,v)))
    exact ⟨(congrArg Prod.snd hf).trans hz,hv⟩
  have hTr' (n : ℕ) (z : R2) (hz : z ∈ V n) (hz₂ : z.2 = q.2) :
      g.symm (z,w n z) ∈ range jG :=
    hTr z hz₂ (w n z) ((hGoodMem hz).2 z (hVA n hz) hz₂)
  have hMP : MeasurePreserving (LInv ∘ B) := Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_boundarySourceAffine top q)
  have hME : MeasurableEmbedding (LInv ∘ B) := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
    (measurableEmbedding_boundarySourceAffine top q)
  have hf (n : ℕ) : Integrable (f n) :=
    (hMP.integrable_comp_emb hME).2 (selected_shifted_bubble_density_control u σ shift n).1
  have hSmall (i : ι) (T : Set ℂ) (hT : IsCompact T) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c i n) (d i n)) T (ball (0:ℂ) 1) :=
    compact_comparable_affine_eventually_maps (ball_mem_nhds _ one_pos) (hc i) (hd i) (hd₀ i) hT
  have hEx (i : ι) (T : Set ℂ) (hT : IsCompact T) (_hTF : T ⊆ HP \ (↑(Z i) : Set ℂ)) :
      ∀ᶠ n in atTop, MapsTo (planeRescale (c i n) (d i n)) T (ball 0 1 ∩ B ⁻¹' V n) := by
    filter_upwards [hSmall i T hT,hGood] with n hn hgn z hz
    refine ⟨hn hz,?_⟩
    change B (planeRescale (c i n) (d i n) z) ∈ V n
    rw [show V n = ball q 1 from by simp [V,hgn]]
    exact boundarySourceAffine_mem_ball top q (hn hz)
  have hVoid' (i : ι) (T : Set ℂ) (hT : IsCompact T) (hTF : T ⊆ HP \ (↑(Z i) : Set ℂ)) :
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c i n) (d i n) T,f n z)
        atTop (𝓝 0) := by
    have hVoidPhysical : Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (StripCompactness.affineFootprint (c i n) (d i n) T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0) := by
      simpa only [StripCompactness.affineFootprint,planeRescale] using hVoid i T hT hTF
    refine hVoidPhysical.congr' ?_
    filter_upwards [hSmall i T hT] with n hn
    have hFoot : MapsTo B (StripCompactness.affineFootprint (c i n) (d i n) T) Floer.closedStrip := by
      intro z hz
      have hz' : z ∈ planeRescale (c i n) (d i n) '' T := by
        simpa only [StripCompactness.affineFootprint,planeRescale] using hz
      obtain ⟨k,hk,rfl⟩ := hz'
      refine boundarySourceAffine_mem_strip top hq le_rfl ⟨?_,hn hk⟩
      change 0 ≤ (planeRescale (c i n) (d i n) k).im
      simp only [planeRescale,add_im,hcR,Complex.smul_im,smul_eq_mul,zero_add]
      exact mul_nonneg (hd i n).le (hTF hk).1
    exact (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine top q) (measurableEmbedding_boundarySourceAffine top q) hFoot).symm
  have hS : q ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0:ℝ) 1
    rw [hq]
    cases top <;> simp
  obtain ⟨τ,Q,hτ,hOrigin,hQ,hVal⟩ :=
    exists_common_native_signed_boundary_lens_values_of_zero_clean_mass hσ hω
      D' g hΩg U htame hLG hCG (cylindrical_neck_euclidean_smoothEmbedding (edge := edge))
      (isCompact_closedBall q 1) hK hKU top hq (mem_closedBall_self zero_le_one)
      (hConf 0 hS) hV hVA
      (fun n ↦ ((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left)
      (fun n ↦ (hConf n).mono_left inter_subset_left) hEq hTr' hc hcR hd hd₀ Z hf hfNative hEx hVoid'
  have hLabel {z : Target} (hh : g.symm (q,z) ∈ range jG) : (g.symm (q,z)).2 ∈ range j := by
    rw [hrj] at hh
    exact hh.2
  exact ⟨τ,Q,hτ,hOrigin,fun i ↦ ⟨(hQ i).1,hLabel (hQ i).2⟩,hVal⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_lenses_of_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_lenses_of_zero_clean_mass
