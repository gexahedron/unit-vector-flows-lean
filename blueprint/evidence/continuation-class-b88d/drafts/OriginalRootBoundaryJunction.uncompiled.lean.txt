module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundaryActual
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOrderedSources
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootNativeReadouts
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootBoundaryProbeLimit
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalGrowingCutProbeGeometry
import all JainFirst.Unconditional.ContinuationLevelClass.OriginalRootInteriorJunction
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripCompactnessRescaling

/-! The original signed level-to-disc-root junction outside its full slow
growing rectangular cut. One actual original packet handles occupied,
vacant, and filled-level outer-annulus probes without an outer-rate premise. -/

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

open StableExtraction Floer.V4 StripPrism
local notation "aff" => StableExtraction.planeRescale
local notation "HP" => boundaryHalfPlane

local notation "Punct" => ({0} : Set ℂ)ᶜ

/-- One original same-edge disc-root packet controls every later nearest
probe outside the literal full growing rectangle. The actual slow cut-height
hypothesis ensures the compact-square clamp remains physical. Native mass,
signed occupied sources, vacant annuli and filled-level outer control are
all obtained from the original producers on the same clock. -/
theorem original_moving_boundary_root_junction_of_actual_maximality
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
    {top : Bool} (hSide : (p (Q.root inner)).2 = if top then 1 else 0)
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hqS : p (Q.root inner) ∈ Floer.closedStrip)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (heGraph : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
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
    (hFirst : ∀ X : R2 × Target, (gauge X).1 = X.1)
    {Fₑ Hₑ Nₑ : Type}
    [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    [TopologicalSpace Hₑ] {Iₑ : ModelWithCorners ℝ Fₑ Hₑ} [Iₑ.Boundaryless]
    [TopologicalSpace Nₑ] [ChartedSpace Hₑ Nₑ] [IsManifold Iₑ ∞ Nₑ]
    {jₑ : Nₑ → Target} (hLagₑ : (hω).IsLagrangianEmbedding Iₑ jₑ) (hClosedₑ : IsClosed (range jₑ))
    (hLabelₑ : range jₑ = if top then range j₁ else range j₀)
    (hTraceₑ : ∀ᶠ n in atTop, ∀ z ∈ closedBall (p (Q.root inner)) 1, z.2 = (p (Q.root inner)).2 →
      (gauge.symm (z,selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n z)).2 ∈ range jₑ)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root inner)) 1,
      let w := selectedWindowGaugedComplexGraph gauge u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hω (D' (Q.root inner)) gauge (L (LInv (p (Q.root inner))))
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner)))

    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω (D' (Q.root inner))) q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω (D' (Q.root inner))) q (0,v)).2)
    (hEdge : (oldActual.shapes.shape inner).edge = some top)
    {δ : ℝ} {Z : Finset R2} {v₀ w : R2 → Target}
    (hW : NativeSelectedBubbleWindows u P.subsequence (a (level (Q.root inner)) ∘ R.select)
      δ (K' (Q.root inner)) Z v₀)
    {lo₀ hi₀ : ℝ → Set Target}
    (fill : NativePunctureRemovalOutcome (D' (Q.root inner)) lo₀ hi₀ (K' (Q.root inner)) Z v₀ w)
    (hqZ : p (Q.root inner) ∈ Z)
    (hxTr : (gauge.symm (p (Q.root inner),w (p (Q.root inner)))).2 ∈ range jₑ)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (Forest : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows Forest)
    (hRoot : Forest.parent inner = none) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      ∀ (ψ : ℕ → ℕ),StrictMono ψ → ∀ (probe : ℕ → ℂ) (rad : ℕ → ℝ),
        Tendsto rad atTop atTop →
        Tendsto (fun n ↦ rad n*|P.scale inner (sel (ψ n))|) atTop (𝓝 0) →
        Tendsto (fun n ↦ probe n-
          (a (level (Q.root inner)) (R.select (sel (ψ n))):ℂ))
          atTop (𝓝 (LInv (p (Q.root inner)))) →
        (∀ᶠ n in atTop,L (probe n) ∈ Floer.closedStrip) →
        (∀ᶠ n in atTop,(stripParameter (probe n).re,chordParameter (probe n).im) ∈
          if top then nativeUpperDiscExterior (P.center inner (sel (ψ n))).re
            |P.scale inner (sel (ψ n))| (rad n)
          else nativeLowerDiscExterior (P.center inner (sel (ψ n))).re
            |P.scale inner (sel (ψ n))| (rad n)) →
        (∀ j,Forest.parent j = none → ∀ᶠ n in atTop,
          dist (probe n) (P.center inner (sel (ψ n))) ≤ dist (probe n) (P.center j (sel (ψ n)))) →
        Tendsto (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n)))
          atTop (𝓝 (w (p (Q.root inner)))) := by
  have hNoAncestor := hNearest.no_ancestor inner hRoot
  let root := Q.root inner
  let q := p root
  let hShape := oldActual.shapes.shape inner
  have hEdgeSome : hShape.edge = some top := hEdge
  have hDom : P.domain inner = HP := by
    simpa only [hEdgeSome,compactRootDomain] using hShape.domain_eq
  let T : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K' root) (P.map inner) HP :=
    hDom ▸ (Q.terminal inner)
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) HP (P.attachment inner) := hDom ▸ oldActual.maps inner
  let shift := a (level root) ∘ R.select
  let shape' : NativePhysicalChartShape (P.center inner) (P.scale inner) HP :=
    ⟨hShape.edge,hDom.symm.trans hShape.domain_eq,hShape.planeClearance,hShape.literalEdge,hShape.signedEdge⟩
  have hMass := original_moving_root_native_boundary_test_of_actual_maximality
    gap Q R hMax oldActual inner hK hConf hData hSide hB hqS he₀ he₀' heGraph he'
      hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hClamp hFirst hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
  obtain ⟨C,points,hole,_hc,_hReal,hSources,hF,_hHole,_hHole₀,hHoleRatio,hCenter,hOuter⟩ :=
    hW.exists_original_disc_root_telescope_with_sources_and_annulus
      fill hqZ top hNoAncestor (oldActual.shapes.anchors.anchor inner) shape' hEdge T hMap
  obtain ⟨τ,hτ,hOrig,Rmark,hMarks⟩ :=
    C.boundary_readout_of_native_maximal_tests top hSide (D' root) gauge hFirst hHoriz hVert
      hLagₑ hClosedₑ hK hxTr hNoAncestor hShape hEdge
      (oldActual.shapes.anchors.anchor inner) hConf hData hTraceₑ hMass
  let B := C.bands
  let base := C.preselect ∘ B.select
  let sel := base ∘ τ
  have hBaseSel : StrictMono base := C.prestrict.comp B.strict
  have hSel : StrictMono sel := hBaseSel.comp hτ
  have hFirstWidth : B.width 0 = fun n ↦ |P.scale inner (base n)| := B.first
  refine ⟨sel,hSel,hOrig,?_⟩
  intro ψ hψ probe rad hRad hSlow hAt hStrip hOutside hClosest
  let distance (n : ℕ) := dist (probe n) (P.center inner (sel (ψ n)))
  have hScalePos : ∀ᶠ n in atTop,0 < |P.scale inner (sel (ψ n))| := by
    filter_upwards [(hSel.comp hψ).tendsto_atTop.eventually (P.scale_nonzero inner)] with n hn
    exact abs_pos.2 hn
  have hRadPos : ∀ᶠ n in atTop,0 < rad n := hRad.eventually_gt_atTop 0
  have hLiteral : ∀ᶠ n in atTop,(P.center inner (sel (ψ n))).im = if top then 1 else 0 :=
    (hSel.comp hψ).tendsto_atTop.eventually (hShape.literalEdge top hEdge)
  have hBound : ∀ᶠ n in atTop,|P.scale inner (sel (ψ n))| * rad n ≤ distance n := by
    filter_upwards [hSlow.eventually (Iio_mem_nhds zero_lt_one),hScalePos,hRadPos,
      hLiteral,hStrip,hOutside] with n hSlowN hsn hrn he hz ho
    have hCut : |P.scale inner (sel (ψ n))| * rad n ∈ Icc (0:ℝ) 1 :=
      ⟨(mul_pos hsn hrn).le,by simpa only [mul_comm] using hSlowN.le⟩
    have hzI : (probe n).im ∈ Icc (0:ℝ) 1 := hz
    cases top
    · have hCentre : ((P.center inner (sel (ψ n))).re:ℂ) = P.center inner (sel (ψ n)) := by
        apply Complex.ext
        · rfl
        · simpa only [Complex.ofReal_im,Bool.false_eq_true,ite_false] using he.symm
      have h := ContinuationLevelClass.native_lower_exterior_radius_le hCut hzI ho
      rwa [hCentre] at h
    · have hCentre : ((P.center inner (sel (ψ n))).re:ℂ)+Complex.I =
          P.center inner (sel (ψ n)) := by
        apply Complex.ext
        · simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
        · simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,ite_true] using he.symm
      have h := ContinuationLevelClass.native_upper_exterior_radius_le hCut hzI ho
      rwa [hCentre] at h
  have hPositive : ∀ᶠ n in atTop,0 < distance n := by
    filter_upwards [hScalePos,hRadPos,hBound] with n hsn hrn hn
    exact (mul_pos hsn hrn).trans_le hn
  have hLow : RadialBelow (B.width 0 ∘ τ ∘ ψ) distance := by
    change Tendsto (fun n ↦ B.width 0 (τ (ψ n))/distance n) atTop (𝓝 0)
    rw [hFirstWidth]
    have hUpper : ∀ᶠ n in atTop,|P.scale inner (sel (ψ n))|/distance n ≤ 1/rad n := by
      filter_upwards [hPositive,hRadPos,hBound] with n hpn hrn hn
      exact (div_le_div_iff₀ hpn hrn).2 (by simpa only [one_mul] using hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) dist_nonneg)
      hUpper ?_
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hRad
  let x (n : ℕ) := probe n-(shift (sel (ψ n)):ℂ)
  have hxStrip : ∀ᶠ n in atTop,x n ∈ complexStrip := by
    filter_upwards [hStrip] with n hn
    change (probe n).im ∈ Icc (0:ℝ) 1 at hn
    change (probe n-(shift (sel (ψ n)):ℂ)).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hn
  apply root_probe_limit_from_inner_and_outer
    (fun n ↦ stripMap (u (P.subsequence (sel (ψ n)))).map (L (probe n))) (w q)
    x (fun n ↦ P.center inner (sel (ψ n))-(shift (sel (ψ n)):ℂ)) (LInv q)
    (B.width (Fin.last B.m) ∘ τ ∘ ψ) (hole ∘ τ ∘ ψ)
    (fun n ↦ B.width_pos (Fin.last B.m) (τ (ψ n)))
    (hHoleRatio.comp (hτ.comp hψ).tendsto_atTop)
    (hCenter.comp (hτ.comp hψ).tendsto_atTop)
  · intro κ hκ hOut
    have hLimit := hOuter (τ ∘ ψ ∘ κ) (hτ.comp (hψ.comp hκ)) (x ∘ κ)
      (hAt.comp hκ.tendsto_atTop) (hκ.tendsto_atTop.eventually hxStrip) hOut
    refine hLimit.congr fun n ↦ ?_
    apply congrArg (stripMap (u (P.subsequence (sel (ψ (κ n))))).map)
    have hReal : L (shift (sel (ψ (κ n))):ℂ) = (shift (sel (ψ (κ n))),0) := by
      ext <;> simp only [Complex.equivRealProdCLM_apply,Complex.ofReal_re,Complex.ofReal_im]
    change L (probe (κ n)-(shift (sel (ψ (κ n))):ℂ))+
      (shift (sel (ψ (κ n))),0) = L (probe (κ n))
    rw [map_sub,hReal,sub_add_cancel]
  · intro κ hκ hHighLocal
    have hHigh : RadialBelow
        (fun n ↦ dist (probe (κ n)) (P.center inner (sel (ψ (κ n)))))
        (B.width (Fin.last B.m) ∘ τ ∘ (ψ ∘ κ)) := by
      change Tendsto (fun n ↦ dist (probe (κ n)) (P.center inner (sel (ψ (κ n))))/
        B.width (Fin.last B.m) (τ (ψ (κ n)))) atTop (𝓝 0)
      simpa only [x,Function.comp_apply,dist_sub_right] using hHighLocal
    exact C.boundary_nearest_probe_limit_of_endpoint_ratios
      top hSide (D' root) gauge hFirst hLagₑ hClosedₑ hK Forest hNearest hRoot hShape hEdge
      (oldActual.shapes.anchors.anchor inner) hConf hData hTraceₑ hMass points hSources hF
      τ hτ Rmark hMarks (ψ ∘ κ) (hψ.comp hκ) (probe ∘ κ)
      (hκ.tendsto_atTop.eventually hStrip) (hκ.tendsto_atTop.eventually hPositive)
      (hLow.comp hκ.tendsto_atTop) hHigh
      (fun j hj ↦ hκ.tendsto_atTop.eventually (hClosest j hj))

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_root_junction_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_root_junction_of_actual_maximality
