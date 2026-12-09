module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniform
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentBoundary
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior

/-! Signed uniform boundary probes on the literal retained cylindrical
windows, with their original physical density, not graph area. -/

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

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

local notation "Punct" => ({0} : Set ℂ)ᶜ
local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))


/-- The actual signed intermediate probe, retaining the original
selection and the comparable family of true local coefficient windows.
Its positive mass is the original shifted continuation density. -/
structure CylindricalBoundaryResidualProbe
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (top : Bool) (q : R2) (c : ℕ → ℂ) (ε ρ : ℕ → ℝ) where
  pick : ℕ → ℕ
  strict : StrictMono pick
  z : ℕ → ℂ
  z0 : Tendsto z atTop (𝓝 0)
  hp : ∀ n, z n ∈ HP
  dpos : ∀ n, 0 < ‖z n-c (pick n)‖
  dzero : Tendsto (fun n ↦ ‖z n-c (pick n)‖) atTop (𝓝 0)
  inner : Tendsto (fun n ↦ ε (pick n)/‖z n-c (pick n)‖) atTop (𝓝 0)
  outer : Tendsto (fun n ↦ ‖z n-c (pick n)‖/ρ (pick n)) atTop (𝓝 0)
  threshold : ℝ
  positive : 0 < threshold
  support : ∀ᶠ n in atTop, MapsTo (boundarySourceAffine top q)
    (boundaryNeckProbe (c (pick n)) (z n)) Floer.closedStrip
  native_charge : ∀ᶠ n in atTop, threshold ≤ ∫ w in boundaryNeckProbe (c (pick n)) (z n),
    selectedShiftedBubbleDensity u (σ ∘ pick) (shift ∘ pick) n (LInv (boundarySourceAffine top q w))
  windowSize : ℝ
  windowSize_pos : 0 < windowSize
  compact_to_wider_window : ∀ A : Set ℂ, IsCompact A → A ⊆ HP \ {0} →
    ∀ᶠ n in atTop, MapsTo (aff (c (pick n)) ‖z n-c (pick n)‖) A
      (boundaryNeckHalfAnnulus (c (pick n)) (ε (pick n)*(2*((n:ℝ)+1))/4)
        (4*(ρ (pick n)*(windowSize/(2*((n:ℝ)+1))))))

/-- Specialize the verified signed diagonal boundary alternative to
the actual gauge, native label, physical compact confinement and
literal selected original density. No original energy is extended
across the exact signed edge. -/
theorem cylindrical_selected_boundary_mark_or_probe_of_graph_input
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
    {x y : Target} (hx : x ∈ K') (hy : y ∈ K') (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {parent child : ℝ → Target} (hPK : MapsTo parent univ K') (hCK : MapsTo child univ K')
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    (hOut : ∀ t ∈ Ioo 0 1, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (boundarySourceAffine top q (c n + (ρ n*t : ℝ))))
      atTop (𝓝 (parent t)))
    (hIn : ∀ T > 0, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (boundarySourceAffine top q (c n + (ε n*T : ℝ))))
      atTop (𝓝 (child T))) :
    x = y ∨ Nonempty (CylindricalBoundaryResidualProbe u σ shift top q c ε ρ) := by
  let A := closedBall q 1
  let V := ball q 1
  let B := boundarySourceAffine top q
  let O := ball (0:ℂ) 1 ∩ B ⁻¹' V
  let w := selectedBubbleWindowMap u σ shift
  let J := SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D')
  let f := Complex.measurableEquivRealProd.symm ∘ B
  have hMP : MeasurePreserving f := Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_boundarySourceAffine top q)
  have hME : MeasurableEmbedding f := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
    (measurableEmbedding_boundarySourceAffine top q)
  have hV : IsOpen V := isOpen_ball
  have hVA : V ⊆ A := ball_subset_closedBall
  have hO : IsOpen O := isOpen_ball.inter (hV.preimage (boundarySourceAffine_smooth top q).continuous)
  have h0 : (0 : ℂ) ∈ O := ⟨mem_ball_self one_pos,by
    change B 0 ∈ V
    rw [show B 0 = q from boundarySourceAffine_zero top q]
    exact mem_ball_self one_pos⟩
  obtain ⟨C,hC,U,hKU,hT⟩ := exists_tame_open_neighborhood_of_confined_graph Ω J hHoriz hVert
    (((isCompact_closedBall q 1).prod hK).image g.symm.contMDiff.continuous)
  let Ωg := (graphPlaneForm C hC.ne').prod Ω
  have hΩg : Ωg.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hΩ
  let jG := Prod.map (graphBoundaryLine q.2) j
  have hLG : hΩg.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' q.2 hω hLag
  have hCG : IsClosed (range jG) := graphProductLabel_closed q.2 hClosed
  have hTr (z : R2) (hz : z.2 = q.2) (v : Target) (hv : (g.symm (z,v)).2 ∈ range j) :
      g.symm (z,v) ∈ range jG := by
    rw [show range jG = {a : R2 | a.2 = q.2} ×ˢ range j from graphProductLabel_range q.2 j]
    have hf := (hFirst (g.symm (z,v))).symm.trans (congrArg Prod.fst (g.apply_symm_apply (z,v)))
    exact ⟨(congrArg Prod.snd hf).trans hz,hv⟩
  have htame : (U : Set (R2 × Target)) ⊆ graphTameLocus Ωg J := hT
  obtain ⟨δ,hδ,hAlt⟩ := native_boundary_attachment_or_strict_diagonal_probe hω D' g hΩg U htame
    hLG hCG (cylindrical_neck_euclidean_smoothEmbedding (edge := edge)) (isCompact_closedBall q 1) hK
    hKU top hq (mem_closedBall_self zero_le_one) hx (hTr q rfl x hxTr)
  have hAt {z : R2} (hz : z ∈ openStrip ∩ V) : LInv z ∈ SO ∩ L ⁻¹' A := by
    have he := Complex.equivRealProdCLM.apply_symm_apply z
    refine ⟨?_,?_⟩
    · change (L (LInv z)).2 ∈ Ioo (0 : ℝ) 1
      rw [he]
      exact hz.1
    · change L (LInv z) ∈ A
      rw [he]
      exact hVA hz.2
  have hLocal {n : ℕ} (hn : ∀ z ∈ SO ∩ L ⁻¹' A,
      LocalContinuationEquation D' (w n) (L z) ∧
        selectedShiftedBubbleDensity u σ shift n z = localContinuationDensity D' (w n) (L z))
      {T : Set ℂ} (hT : MeasurableSet T) (hHP : T ⊆ HP) (hTO : T ⊆ O) :
      (selectedShiftedBubbleDensity u σ shift n ∘ f) =ᵐ[volume.restrict T]
      (localContinuationDensity D' (w n) ∘ B) := by
    have hAe : ∀ᵐ v : ℂ, v.im ≠ 0 := by
      rw [ae_iff]
      simpa using Extraction.SmallEnergy.volume_setOf_im_eq_zero
    filter_upwards [ae_restrict_mem hT,ae_restrict_of_ae hAe] with z hz hnz
    have hp : 0 < z.im := lt_of_le_of_ne (hHP hz) (Ne.symm hnz)
    have ht : B z ∈ openStrip ∩ V :=
      ⟨boundarySourceAffine_mem_openStrip top hq le_rfl (hTO hz).1 hp,(hTO hz).2⟩
    change selectedShiftedBubbleDensity u σ shift n (LInv (B z)) =
      localContinuationDensity D' (w n) (B z)
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ (hAt ht)).2
  have hWide (α β : ℝ) (_hα : 0 < α) (_hβ : 0 < β) : ∀ᶠ n in atTop,
      let T := boundaryNeckHalfAnnulus (c n) (ε n*α/4) (4*(ρ n*β))
      ∃ V' : Set R2, IsOpen V' ∧ V' ⊆ A ∧ ContMDiffOn IR Iret ∞ (w n) (Floer.closedStrip ∩ V') ∧
        MapsTo (w n) (Floer.closedStrip ∩ V') K' ∧ T ⊆ ball (0:ℂ) 1 ∧ MapsTo B T V' ∧
        (∀ z ∈ openStrip ∩ V', LocalContinuationEquation D' (w n) z) ∧
        (∀ z ∈ V', z.2 = q.2 → g.symm (z,w n z) ∈ range jG) ∧
        IntegrableOn (localContinuationDensity D' (w n) ∘ B) T := by
    have hTend : Tendsto (fun n ↦ 2*ρ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hρ₀.const_mul 2
    filter_upwards [hData.native,hTrace,eventually_cylindrical_annulus_subset
      (α := fun n ↦ ε n*α/4) (β := β) (hO.mem_nhds h0) hc hTend] with n hn ht hTO
    let T := boundaryNeckHalfAnnulus (c n) (ε n*α/4) (4*(ρ n*β))
    have hTO' : T ⊆ O := fun z hz ↦ hTO ⟨hz.2.1,by nlinarith [hz.2.2]⟩
    refine ⟨V,hV,hVA,((u (σ n)).compactStripShift_smooth (shift n)).mono inter_subset_left,
      (hConf n).mono_left inter_subset_left,fun _ hz ↦ (hTO' hz).1,fun _ hz ↦ (hTO' hz).2,
      ?_,fun z hz hqz ↦ hTr z hqz (w n z) (ht z (hVA hz) hqz),?_⟩
    · intro z hz
      simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hn _ (hAt hz)).1
    · exact (((hMP.integrable_comp_emb hME).2
        (selected_shifted_bubble_density_control u σ shift n).1).integrableOn (s := T)).congr
        (hLocal hn (boundaryNeckHalfAnnulus_isCompact _ _ _).measurableSet (fun _ hz ↦ hz.1) hTO')
  rcases hAlt hc hε hρ hε₀ hρ₀ hRatio hcR hWide hPK hCK hy hParent hChild hOut hIn with
    hxy | ⟨b₀,hb₀,κ,z,hκ,hz,hd,hd₀,hI,hO',hEx,hm⟩
  · exact Or.inl hxy
  right
  let W (n : ℕ) := boundaryNeckProbe (c (κ n)) (z n)
  have hQ (n : ℕ) : W n ⊆ HP := inter_subset_left
  have hMeas (n : ℕ) : MeasurableSet (W n) :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_closedBall
  have hProbeO : ∀ᶠ n in atTop, W n ⊆ O := by
    obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds h0)
    filter_upwards [hd₀.eventually (Iio_mem_nhds hr),
      hz.eventually (ball_mem_nhds _ (half_pos hr))] with n hn hnz s hs
    apply hR
    have h₁ : dist s (z n) ≤ ‖z n-c (κ n)‖/2 := mem_closedBall.1 hs.2
    exact mem_ball.2 ((dist_triangle s (z n) 0).trans_lt (by linarith [mem_ball.1 hnz]))
  refine ⟨⟨κ,hκ,z,hz,fun n ↦ (hm n).1,hd,hd₀,hI,hO',δ,hδ,?_,?_,b₀,hb₀,hEx⟩⟩
  · filter_upwards [hProbeO] with n hn z hz
    exact boundarySourceAffine_mem_strip top hq le_rfl ⟨hQ n hz,(hn hz).1⟩
  · filter_upwards [hProbeO,hκ.tendsto_atTop.eventually hData.native] with n hn hNative
    have hh := (hm n).2.1
    change δ ≤ ∫ z in W n,(localContinuationDensity D' (w (κ n)) ∘ B) z at hh
    rw [← integral_congr_ae (hLocal hNative (hMeas n) (hQ n) hn)] at hh
    exact hh

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_mark_or_probe_of_graph_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_mark_or_probe_of_graph_input
