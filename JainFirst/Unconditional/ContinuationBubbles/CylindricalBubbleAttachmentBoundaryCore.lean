module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentCylindrical
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! Both edges of the original cylindrical continuation neck: same signed source,
actual moving or fixed brane, and original padded native energy. -/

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

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

/-- Exact signed source cost. Pullback by the upper half-turn preserves
area; no graph area or auxiliary density enters the hypothesis. -/
def cylindricalSelectedBoundaryPaddedMass {D : ContinuationData Ω}
    {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (top : Bool) (q : R2)
    (n : ℕ) (z : ℂ) (ε ρ α β : ℝ) : ℝ :=
  let T := boundaryNeckHalfAnnulus z (ε*α/2) (2*(ρ*β))
  volume.real T + ∫ v in T, selectedShiftedBubbleDensity u σ shift n (LInv (boundarySourceAffine top q v))

/-- The attached values are points of the actual physical target, not
membership in a common frozen label. The gauged ambient distance detects
an outer anchor only; it does not enter the equality conclusion. -/
def CylindricalSelectedBoundaryNeck {D : ContinuationData Ω}
    {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (g : Gauge) (K' : Set Target) (top : Bool) (q : R2) (x : Target) : Prop :=
  let w := selectedBubbleWindowMap u σ shift
  let B := boundarySourceAffine top q
  ∃ η > 0, ∃ θ > 0,
    ∀ {z : ℕ → ℂ} {ε ρ : ℕ → ℝ},
    Tendsto z atTop (𝓝 0) → (∀ n, 0 < ε n) → (∀ n, 0 < ρ n) →
    Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
    Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0) → (∀ n, (z n).im = 0) →
    ∀ {α β : ℝ}, 0 < α → 0 < β →
    (∀ᶠ n in atTop, cylindricalSelectedBoundaryPaddedMass u σ shift top q n
      (z n) (ε n) (ρ n) α β < θ) →
    (∀ᶠ n in atTop, let qn := B (z n + (ρ n*β : ℝ));
      dist (en (g.symm (qn,w n qn))) (en (g.symm (q,x))) < η) →
    ∀ {parent child : ℝ → Target} {y : Target},
    MapsTo parent univ K' → MapsTo child univ K' → y ∈ K' →
    Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
    (∀ t ∈ Ioo 0 (2*β/3), Tendsto (fun n ↦ w n (B (z n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t))) →
    (∀ T ≥ 2*α, Tendsto (fun n ↦ w n (B (z n + (ε n*T : ℝ)))) atTop (𝓝 (child T))) →
    x = y

theorem cylindrical_selected_boundary_neck_of_graph_input
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x : Target} (hx : x ∈ K') (hxTr : (g.symm (q,x)).2 ∈ range j) :
    CylindricalSelectedBoundaryNeck u σ shift g K' top q x := by
  let A := closedBall q 1
  let U := ball q 1
  let B := boundarySourceAffine top q
  let O := ball (0 : ℂ) 1 ∩ B ⁻¹' U
  let w := selectedBubbleWindowMap u σ shift
  have hU : IsOpen U := isOpen_ball
  have hUA : U ⊆ A := ball_subset_closedBall
  have hO : IsOpen O := isOpen_ball.inter (hU.preimage (boundarySourceAffine_smooth top q).continuous)
  have h0 : (0 : ℂ) ∈ O := ⟨mem_ball_self one_pos,by
    change B 0 ∈ U
    rw [show B 0 = q from boundarySourceAffine_zero top q]
    exact mem_ball_self one_pos⟩
  obtain ⟨he,heS⟩ := cylindrical_neck_euclidean_embedding (edge := edge)
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_cylindrical_signed_boundary_neck_attachment
    hΩ D' g hFirst hHoriz hVert hLag hClosed he heS (isCompact_closedBall q 1) hK
    top hq (mem_closedBall_self zero_le_one) hx hxTr
  refine ⟨η,hη,θ,hθ,?_⟩
  intro z ε ρ hz hε hρ hε₀ hρ₀ hRatio hzReal α β hα hβ hMass hAnchor parent child y
    hPK hCK hy hParent hChild hOut hIn
  refine hMatch hz hε hρ hε₀ hρ₀ hRatio hzReal hα hβ ?_ hAnchor hPK hCK hy
    hParent hChild hOut hIn
  let f := Complex.measurableEquivRealProd.symm ∘ B
  have hMP : MeasurePreserving f := Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_boundarySourceAffine top q)
  have hME : MeasurableEmbedding f := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
    (measurableEmbedding_boundarySourceAffine top q)
  filter_upwards [hData.native,hTrace,hMass,eventually_cylindrical_annulus_subset
    (α := fun n ↦ ε n*α/2) (β := β) (hO.mem_nhds h0) hz hρ₀] with n hn hTr hm hTO
  let T := boundaryNeckHalfAnnulus (z n) (ε n*α/2) (2*(ρ n*β))
  have hT : MeasurableSet T := (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet
  have hTO' : T ⊆ O := fun v hv ↦ hTO hv.2
  have hAt {v : R2} (hv : v ∈ openStrip ∩ U) : LInv v ∈ SO ∩ L ⁻¹' A := by
    have heq := Complex.equivRealProdCLM.apply_symm_apply v
    refine ⟨?_,?_⟩
    · change (L (LInv v)).2 ∈ Ioo (0 : ℝ) 1
      rw [heq]
      exact hv.1
    · change L (LInv v) ∈ A
      rw [heq]
      exact hUA hv.2
  have hEq (v : R2) (hv : v ∈ openStrip ∩ U) :
      LocalContinuationEquation D' (w n) v := by
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ (hAt hv)).1
  have hEqAE : (selectedShiftedBubbleDensity u σ shift n ∘ f) =ᵐ[volume.restrict T]
      (localContinuationDensity D' (w n) ∘ B) := by
    have hAe : ∀ᵐ v : ℂ, v.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem hT,ae_restrict_of_ae hAe] with v hv hne
    have him : 0 < v.im := lt_of_le_of_ne hv.1 (Ne.symm hne)
    have hv' : B v ∈ openStrip ∩ U :=
      ⟨boundarySourceAffine_mem_openStrip top hq le_rfl (hTO' hv).1 him,(hTO' hv).2⟩
    change selectedShiftedBubbleDensity u σ shift n (LInv (B v)) =
      localContinuationDensity D' (w n) (B v)
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ (hAt hv')).2
  have hInt := ((hMP.integrable_comp_emb hME).2
    (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := T)
  refine ⟨U,hU,hUA,((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left,
    (hConf n).mono inter_subset_left subset_rfl,fun _ hv ↦ (hTO' hv).1,fun _ hv ↦ (hTO' hv).2,
    hEq,fun v hv hvq ↦ hTr v (hUA hv) hvq,hInt.congr hEqAE,?_⟩
  change volume.real T + (∫ v in T, (localContinuationDensity D' (w n) ∘ B) v) < θ
  rw [← integral_congr_ae hEqAE]
  exact hm

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_neck_of_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_neck_of_graph_input
