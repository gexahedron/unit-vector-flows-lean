module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedInteriorActual
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootRayAnnulus
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootPlaneJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneReadoutSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPackedPlaneJunctionProbe
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling










/-! Original interior level-to-root junctions, including probes outside
and inside the retained filled-level annulus. The initial packet is
chosen once; every later full-cut exterior probe uses its original maps,
root forest, ordered levels and literal filled level value. -/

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

private theorem root_probe_limit_from_inner_and_outer
    {X : Type} [TopologicalSpace X] (f : ℕ → X) (y : X)
    (probe center : ℕ → ℂ) (q : ℂ) (outer hole : ℕ → ℝ)
    (hOuterPos : ∀ n,0 < outer n)
    (hHole : Tendsto (fun n ↦ hole n/outer n) atTop (𝓝 0))
    (hCenter : Tendsto (fun n ↦ dist (center n) q/outer n) atTop (𝓝 0))
    (hOutside : ∀ τ : ℕ → ℕ,StrictMono τ →
      (∀ᶠ n in atTop,hole (τ n) ≤ dist (probe (τ n)) q) →
      Tendsto (f ∘ τ) atTop (𝓝 y))
    (hInside : ∀ τ : ℕ → ℕ,StrictMono τ →
      Tendsto (fun n ↦ dist (probe (τ n)) (center (τ n))/outer (τ n)) atTop (𝓝 0) →
      Tendsto (f ∘ τ) atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 y) := by
  by_contra hn
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hn
  obtain ⟨τ,hτ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  by_cases hOut : ∀ᶠ n in atTop,hole (τ n) ≤ dist (probe (τ n)) q
  · obtain ⟨n,hn⟩ := ((hOutside τ hτ hOut).eventually_mem hU).exists
    exact hAvoid n hn
  · have hOften : ∃ᶠ n in atTop,dist (probe (τ n)) q < hole (τ n) := by
      simpa only [not_le] using not_eventually.mp hOut
    obtain ⟨ν,hν,hSmall⟩ := extraction_of_frequently_atTop hOften
    let sel := τ ∘ ν
    have hSel : StrictMono sel := hτ.comp hν
    have hSum : Tendsto (fun n ↦
        hole (sel n)/outer (sel n)+dist (center (sel n)) q/outer (sel n))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def,add_zero] using
        (hHole.add hCenter).comp hSel.tendsto_atTop
    have hRatio : Tendsto (fun n ↦
        dist (probe (sel n)) (center (sel n))/outer (sel n)) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ div_nonneg dist_nonneg (hOuterPos (sel n)).le) ?_ hSum
      intro n
      calc
        dist (probe (sel n)) (center (sel n))/outer (sel n) ≤
            (dist (probe (sel n)) q+dist q (center (sel n)))/outer (sel n) :=
          div_le_div_of_nonneg_right (dist_triangle _ _ _) (hOuterPos (sel n)).le
        _ ≤ (hole (sel n)+dist (center (sel n)) q)/outer (sel n) :=
          div_le_div_of_nonneg_right
            (add_le_add (hSmall n).le (le_of_eq (dist_comm _ _))) (hOuterPos (sel n)).le
        _ = _ := add_div _ _ _
    obtain ⟨n,hn⟩ := ((hInside sel hSel hRatio).eventually_mem hU).exists
    exact hAvoid (ν n) hn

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

local notation "Punct" => ({0} : Set ℂ)ᶜ


/-- Original maximality supplies the native mass tests, and one actual root
packet controls every later original nearest probe outside its full growing
circular cut. The filled-level annulus covers all probes outside its small
hole; the retained centre rate puts every remaining probe below the outer
endpoint. No outer-scale rate of the supplied probe is assumed. -/
theorem original_moving_interior_root_junction_of_actual_maximality
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (inner : Fin N)
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hqS : p (Q.root inner) ∈ Floer.closedStrip)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    {j₀ : N₀ → Target} {j₁ : N₁ → Target}
    (hLag₀ : (hω).IsLagrangianEmbedding I₀ j₀) (hLag₁ : (hω).IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))

    (hPlane : (oldActual.shapes.shape inner).edge = none)
    (hqI : p (Q.root inner) ∈ Floer.openStrip)
    {δ : ℝ} {Z : Finset R2} {v₀ w : R2 → Target}
    (hW : NativeSelectedBubbleWindows u P.subsequence (a (level (Q.root inner)) ∘ R.select)
      δ (K' (Q.root inner)) Z v₀)
    {lo₀ hi₀ : ℝ → Set Target}
    (fill : NativePunctureRemovalOutcome (D' (Q.root inner)) lo₀ hi₀ (K' (Q.root inner)) Z v₀ w)
    (hqZ : p (Q.root inner) ∈ Z)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    (hRoot : Forest.parent inner = none) :
    ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (τ : ℕ → ℕ), StrictMono τ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ probe n-
          (a (level (Q.root inner)) (R.select (sel (τ n))):ℂ))
          atTop (𝓝 (LInv (p (Q.root inner)))) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,rad n*|P.scale inner (sel (τ n))| ≤
          ContinuationLevelClass.interiorPhysicalRadius
            (P.center inner (sel (τ n))).re (P.center inner (sel (τ n))).im (L (probe n))) →
        (∀ j, Forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (τ n))) ≤
            dist (probe n) (P.center j (sel (τ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (w (p (Q.root inner)))) := by
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  let root := Q.root inner
  let q := p root
  let s := a (level root) ∘ R.select
  let shape := oldActual.shapes.shape inner
  have hEdgeNone : shape.edge = none := hPlane
  have hDom : P.domain inner = (univ : Set ℂ) := by
    simpa only [hEdgeNone,compactRootDomain] using shape.domain_eq
  let shape' : NativePhysicalChartShape (P.center inner) (P.scale inner) (univ : Set ℂ) :=
    ⟨shape.edge,hDom.symm.trans shape.domain_eq,shape.planeClearance,shape.literalEdge,shape.signedEdge⟩
  let T : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K' root) (P.map inner) univ :=
    hDom ▸ (Q.terminal inner)
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) univ (P.attachment inner) := hDom ▸ oldActual.maps inner
  have hMass := original_moving_root_native_interior_test_of_actual_maximality
    gap Q R hMax oldActual inner hK hConf hData hB hqS he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hClamp hFirst hRead hTrace hFinish
  have hEmbed : IsSmoothEmbedding Ig 𝓘(ℝ,CylindricalNeckAmbient edge) ∞ en :=
    cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  obtain ⟨ν,ρ,hole,χ,hν,_,_hχ,hρ,hρ₀,_hHole,_hHole₀,hHoleRatio,
      _hε,hε₀,hRatio,hCenter,hcν,hRays,hOuter⟩ :=
    hW.exists_original_cylindrical_sphere_root_ray_pair_with_annulus fill hqZ
      (oldActual.shapes.anchors.anchor inner) shape' (P.scale_nonzero inner) T hMap
  let Pν := P.refineOriginal ν hν
  have hRootν : ¬∃ j,NativeAffineParent Pν.center Pν.scale Pν.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hNoAncestor ⟨j,nativeAffineParent_of_strict_refine
      P.scale_nonzero (P.pair inner j) hν hj⟩
  have hClear : ∀ᶠ n in atTop,ball (P.center inner (ν n)-(s (ν n):ℂ)) (ρ n) ⊆ SO :=
    compact_original_shrinking_interior_ball_eventually_clear hqI hcν hρ₀
  have hNativeRays : NativePackedPlaneInteriorRays
      (selectedBubbleWindowMap u Pν.subsequence (s ∘ ν))
      (fun n ↦ Pν.center inner n-(s (ν n):ℂ))
      (fun n ↦ |Pν.scale inner n|) ρ (K' root) (w q) T.payload.attachmentValue := by
    obtain ⟨b,hb⟩ := hRays.inner
    refine ⟨fun _ ↦ w q,(fun t ↦ P.map inner ((χ*t:ℝ):ℂ)),
      ⟨hRays.outer_mem,hRays.mark_mem⟩,(fun _ ↦ hRays.outer_mem),
      (fun t ↦ hRays.inner_mem (mem_univ t)),tendsto_const_nhds,hRays.mark_limit,
      ⟨1,one_pos,fun t ht ↦ hRays.outer t ⟨ht.1,ht.2.le⟩⟩,⟨b,hb⟩⟩
  obtain ⟨ψ,m,width,points,Z',hψ,hOrig,_hm,hw,hw₀,hRadial,hW0,hWLast,
      hSources,hZ,_hTests,hInner,_hAncestor,hGap,hSites,hLensMass,Rmark,hMarks⟩ :=
    physical_packed_plane_original_readout_with_sources_of_native_clean_mass
      hΩ (D' root) Pν (s ∘ ν) inner (hMass.refine hν) hK
      (hData.refineOriginalForPackedPlane hν) (fun n ↦ hConf (ν n))
      hEmbed.isEmbedding hEmbed.isImmersion hcν (Eventually.of_forall hρ)
      hε₀ hρ₀ hRatio (Or.inl hRootν) hClear hNativeRays
  let sel := ν ∘ ψ
  have hSel : StrictMono sel := hν.comp hψ
  have hWFirst : width 0 = fun n ↦ |P.scale inner (sel n)| := hW0
  have hLast : width (Fin.last m) = ρ ∘ ψ := hWLast
  have hc : Tendsto (fun n ↦ P.center inner (sel n)-(s (sel n):ℂ))
      atTop (𝓝 (LInv q)) := hcν.comp hψ.tendsto_atTop
  refine ⟨sel,hSel,hOrig,?_⟩
  intro τ hτ probe rad hRad hAt hStrip hOutside hClosest
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (τ n)))
  have hScalePos : ∀ᶠ n in atTop,0 < |P.scale inner (sel (τ n))| := by
    filter_upwards [(hSel.comp hτ).tendsto_atTop.eventually (P.scale_nonzero inner)] with n hn
    exact abs_pos.2 hn
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hBound : ∀ᶠ n in atTop,|P.scale inner (sel (τ n))| * rad n ≤ distance n := by
    filter_upwards [hOutside] with n hn
    simpa only [ContinuationLevelClass.interiorPhysicalRadius_eq_native_norm,
      distance,dist_eq_norm,mul_comm] using hn
  have hPositive : ∀ᶠ n in atTop,0 < distance n := by
    filter_upwards [hScalePos,hRadPos,hBound] with n hsn hrn hn
    exact (mul_pos hsn hrn).trans_le hn
  have hLow : RadialBelow (width 0 ∘ τ) distance := by
    change Tendsto (fun n ↦ width 0 (τ n)/distance n) atTop (𝓝 0)
    rw [hWFirst]
    have hUpper : ∀ᶠ n in atTop,|P.scale inner (sel (τ n))|/distance n ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  let x (n : ℕ) := probe n-(s (sel (τ n)):ℂ)
  have hxStrip : ∀ᶠ n in atTop,x n ∈ complexStrip := by
    filter_upwards [hStrip] with n hn
    change (probe n).im ∈ Icc (0:ℝ) 1 at hn
    change (probe n-(s (sel (τ n)):ℂ)).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn
  apply root_probe_limit_from_inner_and_outer
    (fun n ↦ stripMap (u (P.subsequence (sel (τ n)))).map (L (probe n))) (w q)
    x (fun n ↦ P.center inner (sel (τ n))-(s (sel (τ n)):ℂ)) (LInv q)
    (ρ ∘ ψ ∘ τ) (hole ∘ ψ ∘ τ) (fun n ↦ hρ (ψ (τ n)))
    (hHoleRatio.comp (hψ.comp hτ).tendsto_atTop)
    (hCenter.comp (hψ.comp hτ).tendsto_atTop)
  · intro κ hκ hOut
    have hLimit := hOuter (ψ ∘ τ ∘ κ) (hψ.comp (hτ.comp hκ)) (x ∘ κ)
      (hAt.comp hκ.tendsto_atTop) (hκ.tendsto_atTop.eventually hxStrip) hOut
    refine hLimit.congr fun n ↦ ?_
    apply congrArg (stripMap (u (P.subsequence (sel (τ (κ n))))).map)
    have hReal : L (s (sel (τ (κ n))):ℂ) = (s (sel (τ (κ n))),0) := by
      ext <;> simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    change L (probe (κ n)-(s (sel (τ (κ n))):ℂ))+
      (s (sel (τ (κ n))),0) = L (probe (κ n))
    rw [map_sub,hReal,sub_add_cancel]
  · intro κ hκ hHighLocal
    have hHigh : RadialBelow
        (fun n ↦ dist (probe (κ n)) (P.center inner (sel (τ (κ n)))))
        (width (Fin.last m) ∘ (τ ∘ κ)) := by
      change Tendsto (fun n ↦ dist (probe (κ n)) (P.center inner (sel (τ (κ n))))/
        width (Fin.last m) (τ (κ n))) atTop (𝓝 0)
      rw [hLast]
      simpa only [x,Function.comp_apply,dist_sub_right] using hHighLocal
    exact native_root_plane_nearest_probe_limit_of_endpoint_ratios
      hΩ (D' root) P s inner hMass Forest hNearest hRoot sel hSel hK
      (hData.refineOriginalForPackedPlane hSel) (fun n ↦ hConf (sel n))
      he he'.contMDiff hEmbed.isEmbedding hEmbed.isImmersion hc
      width hw hw₀ hRadial hWFirst points Z' hSources hZ hInner hGap hSites
      hLensMass Rmark hMarks (τ ∘ κ) (hτ.comp hκ) (probe ∘ κ)
      (hκ.tendsto_atTop.eventually hPositive) (hLow.comp hκ.tendsto_atTop) hHigh
      (fun j hj ↦ hκ.tendsto_atTop.eventually (hClosest j hj))

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_interior_root_junction_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_interior_root_junction_of_actual_maximality
