module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedBoundaryProbe
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualPhysical
import all JainFirst.StripBubble2Separation

/-! Exact signed ghost and ray marks in the chosen native cylindrical
gauge. Only the original energy of fixed clean lens tests vanishes. -/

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



theorem cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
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
    {x y : Target} (hx : x ∈ K) (hy : y ∈ K) (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (hmPos : 0 < m)
    (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < width i n) (hw₀ : ∀ i, Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ) :
    let B := boundarySourceAffine top q
    let w := selectedBubbleWindowMap u σ shift
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(Z i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c n) (width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    ∀ {parent child : ℝ → Target}, MapsTo parent univ K → MapsTo child univ K →
      Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ w n (B (c n+((width (Fin.last m) n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild,Tendsto (fun n ↦ w n (B (c n+((width 0 n*R:ℝ):ℂ))))
        atTop (𝓝 (child R))) →
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        Nonempty (NativeSignedBoundaryOrderedMarkReadout B (w ∘ τ) (c ∘ τ)
          (fun i ↦ width i ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j} x y Z) := by
  classical
  dsimp only
  intro hVoid parent child hPK hCK hParent hChild rParent rChild hrParent hOut hIn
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
  have hPhysical : ∀ᶠ n in atTop,
      MapsTo B (HP ∩ ball (c n) (1*width (Fin.last m) n)) (V n) := by
    filter_upwards [hGood,hc.eventually (ball_mem_nhds _ (half_pos one_pos)),
      (hw₀ (Fin.last m)).eventually (Iio_mem_nhds (half_pos one_pos))] with n hn hcN hwN z hz
    have hz' : z ∈ ball (0:ℂ) 1 := by
      have hh := dist_triangle z (c n) 0
      have hzc : dist z (c n) < width (Fin.last m) n := by simpa only [one_mul] using mem_ball.1 hz.2
      exact mem_ball.2 (hh.trans_lt (by linarith [mem_ball.1 hcN]))
    rw [show V n = ball q 1 from by simp [V,hn]]
    exact boundarySourceAffine_mem_ball top q hz'
  have hVoid' (i : SignedBoundaryNeckMiddleIndex m) (T : Set ℂ) (hTC : IsCompact T)
      (hTdom : T ⊆ HP \ (↑(Z i) : Set ℂ)) :
      Tendsto (fun n ↦ ∫ z in StripCompactness.affineFootprint (c n) (width i.1 n) T,f n z)
        atTop (𝓝 0) := by
    obtain ⟨R,hR⟩ := hTC.isBounded.subset_closedBall (0:ℂ)
    have hScale : Tendsto (fun n ↦ width i.1 n * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using (hw₀ i.1).mul_const R
    have hFoot : ∀ᶠ n in atTop,
        MapsTo B (StripCompactness.affineFootprint (c n) (width i.1 n) T) Floer.closedStrip := by
      filter_upwards [hScale.eventually (gt_mem_nhds (half_pos one_pos)),
        hc.eventually (ball_mem_nhds 0 (half_pos one_pos))] with n hnScale hnC z hz
      have hz' : z ∈ planeRescale (c n) (width i.1 n) '' T := by
        simpa only [StripCompactness.affineFootprint,planeRescale] using hz
      obtain ⟨k,hk,rfl⟩ := hz'
      have hnC' : ‖c n‖ < 1/2 := mem_ball_zero_iff.1 hnC
      have hNorm : ‖width i.1 n • k‖ ≤ width i.1 n * R := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hw _ _)]
        exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hR hk)) (hw _ _).le
      apply boundarySourceAffine_mem_strip top hq (le_refl 1)
      refine ⟨?_,mem_ball_zero_iff.2 ((norm_add_le (c n) (width i.1 n • k)).trans_lt (by linarith))⟩
      change 0 ≤ (planeRescale (c n) (width i.1 n) k).im
      simp only [planeRescale,add_im,hcR,Complex.smul_im,smul_eq_mul,zero_add]
      exact mul_nonneg (hw _ _).le (hTdom hk).1
    have hVoidPhysical : Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (StripCompactness.affineFootprint (c n) (width i.1 n) T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0) := by
      simpa only [StripCompactness.affineFootprint,planeRescale] using hVoid i T hTC hTdom
    refine hVoidPhysical.congr' ?_
    filter_upwards [hFoot] with n hn
    exact (integral_original_neck_probe u σ shift n
      (measurePreserving_boundarySourceAffine top q) (measurableEmbedding_boundarySourceAffine top q) hn).symm
  obtain ⟨τ,hτ,hOrigin,⟨W⟩⟩ :=
    exists_native_signed_boundary_ordered_readout_of_zero_clean_mass hmPos hσ hω
      D' g hΩg U htame hLG hCG (cylindrical_neck_euclidean_smoothEmbedding (edge := edge))
      (isCompact_closedBall q 1) hK hKU top hq (mem_closedBall_self zero_le_one)
      hx hy (hTr q rfl x hxTr) hV hVA
      (fun n ↦ ((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left)
      (fun n ↦ (hConf n).mono_left inter_subset_left) hEq hTr' hc hcR width hw hw₀ hRadial one_pos
      hPhysical hf hfNative Z hVoid' hPK hCK hParent hChild hrParent hOut hIn
  have hLabel {z : Target} (hh : g.symm (q,z) ∈ range jG) : (g.symm (q,z)).2 ∈ range j := by
    rw [hrj] at hh
    exact hh.2
  exact ⟨τ,hτ,hOrigin,⟨⟨W.mark,W.first,W.last,W.confined,
    (fun i hi ↦ hLabel (W.label i hi)),W.ghost,W.outer,W.inner⟩⟩⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
