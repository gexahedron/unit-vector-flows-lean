module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleMixedAttachmentInterior
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualUniformNative
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorCleanGap
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonTransfer

/-! A true empty gap below the physical cylindrical clearance width replaces the moving padded full-annulus mass with compact tests of the exact native density. -/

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
local notation "aff" => StableExtraction.planeRescale


/-- The actual radius of the approaching physical edge is a valid
upper scale for the strictly interior leg. Even for a boundary
anchor the open ball of radius the clearance is inside the strip. -/
theorem cylindrical_clearance_ball_eventually_inside
    (top : Bool) {c : ℕ → ℂ} {ρ : ℕ → ℝ}
    (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, ρ n = cylindricalSphereClearance top (c n)) :
    ∀ᶠ n in atTop, ball (c n) (ρ n) ⊆ SO := by
  filter_upwards [hClear,hρ₀.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hs z hz
  have hi := (Complex.abs_im_le_norm (z-c n)).trans_lt (by simpa only [dist_eq_norm] using mem_ball.1 hz)
  rw [Complex.sub_im] at hi
  have h := abs_lt.1 hi
  change z.im ∈ Ioo (0 : ℝ) 1
  cases top <;> simp [cylindricalSphereClearance] at hn <;> constructor <;> linarith

/-- Every fixed compact test at a strictly smaller width is physically
interior, even when the true signed frozen anchor is on the boundary. -/
theorem cylindrical_width_below_clearance_exhausts_plane
    (top : Bool) {c : ℕ → ℂ} {d ρ : ℕ → ℝ}
    (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, ρ n = cylindricalSphereClearance top (c n))
    (hRatio : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {T : Set ℂ} (hT : IsCompact T) :
    ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T SO := by
  have h := interior_neck_lens_compact_eventually_in_outer_ball (c := c) hd hρ hRatio one_pos hT
  filter_upwards [h,cylindrical_clearance_ball_eventually_inside top hρ₀ hClear] with n hn hS z hz
  apply hS
  simpa only [one_mul] using hn hz

/-- Equality of the physical middle-to-sphere marks from fixed compact
tests in every admissible strict interior gap. The source centre is
the original sphere centre; the upper radius is the actual distance
to the edge and may vanish with it. An entire growing padded
annulus is not assumed to have small mass. -/
theorem cylindrical_mixed_inner_mark_of_original_clean_ring
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge) (top : Bool)
    {q : R2} {K' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    {x y : Target} (hx : x ∈ K') (hy : y ∈ K')
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 (LInv q))) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, ρ n = cylindricalSphereClearance top (c n))
    {parent child : ℝ → Target} (hPK : MapsTo parent univ K') (hCK : MapsTo child univ K')
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
      (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ rChild, Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
      (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R)))
    (hClean : ∀ (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ ε (τ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/ρ (τ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        Tendsto (fun n ↦ ∫ z in aff (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing,
          selectedShiftedBubbleDensity u σ shift (τ (κ n)) z) atTop (𝓝 0)) : x = y := by
  by_contra hm
  let w := selectedBubbleWindowMap u σ shift
  let den := selectedShiftedBubbleDensity u σ shift
  let V := openStrip ∩ ball q 1
  have hV : IsOpen V := (isOpen_Ioo.preimage continuous_snd).inter isOpen_ball
  have hVU : V ⊆ closedBall q 1 := inter_subset_right.trans ball_subset_closedBall
  have hVStrip : V ⊆ Floer.closedStrip := fun _ h ↦ Ioo_subset_Icc_self h.1
  have hWide : ∀ a > 0, ∀ b ∈ Ioo (0:ℝ) (1/8), ∀ᶠ n in atTop,
      let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
      ∃ W : Set R2, IsOpen W ∧ W ⊆ closedBall q 1 ∧ ContMDiffOn IR Iret 3 (w n) W ∧
        MapsTo (w n) W K' ∧ MapsTo L T W ∧ (∀ z ∈ W, LocalContinuationEquation D' (w n) z) ∧
        IntegrableOn (localContinuationDensity D' (w n) ∘ L) T := by
    intro a ha b hb
    have hUb : 2*b < (1/2:ℝ) := by linarith [hb.2]
    have hLoc := cylindrical_mixed_annulus_eventually_local top q (α := fun n ↦ ε n*a/4)
      hc hρ₀ hρ hClear hUb
    filter_upwards [hData.native,hLoc] with n hD hn
    let T := interiorNeckAnnulus (c n) (ε n*a/4) (4*(ρ n*b))
    have hEqR : 2*(ρ n*(2*b)) = 4*(ρ n*b) := by ring
    rw [hEqR] at hn
    have hT : MapsTo L T V := fun z hz ↦ hn hz
    refine ⟨V,hV,hVU,(((u (σ n)).compactStripShift_smooth (shift n)).mono hVStrip).of_le (by simp),
      (hConf n).mono_left hVStrip,hT,?_,?_⟩
    · intro z hz
      have h := Complex.equivRealProdCLM.apply_symm_apply z
      have hz' : LInv z ∈ SO ∩ L ⁻¹' closedBall q 1 := by
        change (L (LInv z)).2 ∈ Ioo (0:ℝ) 1 ∧ L (LInv z) ∈ closedBall q 1
        rw [h]
        exact ⟨hz.1,hVU hz⟩
      simpa only [h] using (hD _ hz').1
    · have hInt := (selected_shifted_bubble_density_control u σ shift n).1.integrableOn (s := T)
      apply hInt.congr_fun ?_ (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet
      intro z hz
      exact (hD z ⟨(hn hz).1,ball_subset_closedBall (hn hz).2⟩).2
  let he := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  obtain ⟨δ,hδ,τ,z,hτ,_hZ,_hZL,hD,hD₀,hSmall,hLarge,hPay⟩ :=
    exists_intermediate_original_neck_probe_of_attach_mismatch hΩ D' he.isEmbedding he.isImmersion (isCompact_closedBall q 1)
      hK (mem_closedBall_self zero_le_one) hx hy hc hε hρ hε₀ hρ₀ hRatio
      (by norm_num : (0:ℝ) < 1/8) hWide (fun t ↦ hPK (mem_univ t)) (fun t ↦ hCK (mem_univ t))
      hParent hChild hrParent hOut hIn hm
  let d (n : ℕ) := ‖z n-c (τ n)‖
  obtain ⟨κ,hκ,hZero⟩ := hClean τ d hτ hD hD₀ hSmall hLarge
  let R (n : ℕ) := aff (c (τ (κ n))) (d (κ n)) '' nativeInteriorProbeRing
  have hWideR := interior_neck_lens_compact_eventually_in_outer_ball (c := c ∘ τ)
    hD (fun n ↦ hρ (τ n)) hLarge (show (0:ℝ) < 1/2 by norm_num) nativeInteriorProbeRing_compact
  have hSupport : ∀ᶠ n in atTop, R n ⊆ SO ∩ L ⁻¹' ball q 1 := by
    have hLoc := cylindrical_mixed_annulus_eventually_local top q (α := fun _ ↦ 0)
      hc hρ₀ hρ hClear (show (1/4:ℝ) < 1/2 by norm_num)
    filter_upwards [(hτ.comp hκ).tendsto_atTop.eventually hLoc,hκ.tendsto_atTop.eventually hWideR] with n hn hR x hx
    apply hn
    obtain ⟨y,hy,rfl⟩ := hx
    have hz := mem_ball.1 (hR hy)
    change 0 ≤ ‖aff (c (τ (κ n))) (d (κ n)) y-c (τ (κ n))‖ ∧
      ‖aff (c (τ (κ n))) (d (κ n)) y-c (τ (κ n))‖ ≤ 2*(ρ (τ (κ n))*(1/4:ℝ))
    refine ⟨norm_nonneg _,?_⟩
    rw [dist_eq_norm] at hz
    change ‖aff (c (τ (κ n))) (d (κ n)) y-c (τ (κ n))‖ < (1/2:ℝ)*ρ (τ (κ n)) at hz
    exact hz.le.trans_eq (by ring)
  have hMass : ∀ᶠ n in atTop, δ ≤ ∫ x in R n, den (τ (κ n)) x := by
    filter_upwards [hSupport,(hτ.comp hκ).tendsto_atTop.eventually hData.native] with n hn hN
    let S := ball (z (κ n)) (d (κ n)/4)
    have hSR : S ⊆ R n :=
      native_interior_probe_subset_fixed_rescaled_ring (hD (κ n))
    have hInt := (selected_shifted_bubble_density_control u σ shift (τ (κ n))).1.integrableOn (s := R n)
    calc
      δ ≤ ∫ x in S, localContinuationDensity D' (w (τ (κ n))) (L x) := hPay (κ n)
      _ = ∫ x in S, den (τ (κ n)) x := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        have h := hn (hSR hx)
        exact (hN x ⟨h.1,ball_subset_closedBall h.2⟩).2.symm
      _ ≤ ∫ x in R n, den (τ (κ n)) x :=
        setIntegral_mono_set hInt
          (ae_of_all _ (selected_shifted_bubble_density_control u σ shift (τ (κ n))).2.1)
          hSR.eventuallySubset
  obtain ⟨n,hn,hn'⟩ := (hMass.and (hZero.eventually (Iio_mem_nhds hδ))).exists
  exact not_lt_of_ge hn hn'

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_clearance_ball_eventually_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_clearance_ball_eventually_inside

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_width_below_clearance_exhausts_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_width_below_clearance_exhausts_plane

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_inner_mark_of_original_clean_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_mixed_inner_mark_of_original_clean_ring
