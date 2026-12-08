module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedOuterCleanMass
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedBoundarySelected














/-! The single signed clean native compact test is discharged by actual-map
maximality. The projected test is exactly the original signed physical
footprint, and the original packed centre is not replaced. -/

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
local notation "HP" => boundaryHalfPlane

local notation "Punct" => ({0} : Set ℂ)ᶜ

/-- The actual outer signed compact tests vanish on a true old-clean
mixed gap. Both a nonconstant comparable disc and a strictly smaller
charged terminal would enlarge the same actual-map maximum. -/
theorem original_moving_root_native_boundary_test_of_actual_maximality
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
    (hq : p (Q.root inner) ∈ Floer.closedStrip)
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
    : OriginalMovingRootBoundaryCompactMassExclusion P inner (a (level (Q.root inner)) ∘ R.select)
      top (p (Q.root inner)) := by
  intro ν hν d hd hd₀ hInner hAd hDrift F₀ F hF hSign hLens T hT hTF
  let Qν := Q.refineOriginal ν hν
  let Rν := R.refineOriginal ν hν
  let hνT := hν.tendsto_atTop
  let q := p (Q.root inner)
  let s := a (level (Q.root inner)) ∘ R.select ∘ ν
  let c := P.center inner ∘ ν
  let c₀ n := c n-(s n:ℂ)
  have he (n : ℕ) : originalMovingRootProjectedCentre top q s c n =
      cylindricalComparableCentre top s c₀ n :=
    original_moving_root_projected_centre_eq_comparable top q hSide s c n
  have hD' : Tendsto (fun n ↦ (cylindricalComparableCentre top s c₀ n-((s n:ℂ)+c₀ n))/(d n:ℂ))
      atTop (𝓝 0) := by
    refine hDrift.congr fun n ↦ ?_
    change (originalMovingRootProjectedCentre top q s c n-c n)/(d n:ℂ) =
      (cylindricalComparableCentre top s c₀ n-((s n:ℂ)+c₀ n))/(d n:ℂ)
    rw [he,show (s n:ℂ)+c₀ n = c n by simp [c₀]]
  have hSign' : ∀ site ∈ HP \ (F : Set ℂ), (0:ℂ)+((if top then -(1:ℝ) else 1):ℂ)*site ∉ F₀ := by
    intro z hz
    have h := hSign z hz
    cases top <;> simpa [compactBoundaryPhysicalOffset] using h
  obtain ⟨hSupport,hLimit⟩ := cylindrical_actual_mixed_outer_clean_fixed_mass_zero
    gap Qν Rν hMax (oldActual.refineOriginal hν)
    inner hd hd₀ hInner hAd hK (fun n ↦ hConf (ν n))
    (hData.refineOriginalForPackedPlane hν) F₀ F hF hLens hSide (ℓ := 0) hD' hSign'
    (hνT.eventually hB) hq he₀ he₀' heGraph he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hClamp
    hFirst hLagₑ hClosedₑ hLabelₑ (hνT.eventually hTraceₑ) (hνT.eventually hRead)
    (hνT.eventually hTrace) hFinish hT hTF
  have hEq (n : ℕ) : originalNeckProbeFootprint (boundarySourceAffine top q) (s n)
      (planeRescale (compactSignedNeckCenter top q (c₀ n)) (d n) '' T) =
      physicalBubbleFootprint (cylindricalComparableCentre top s c₀ n)
        (cylindricalComparableScale top d n) T := by
    have h := original_moving_root_signed_lens_footprint_eq top q s c n (d n) T
    rw [he] at h
    exact h
  refine ⟨hSupport.mono (fun n h ↦ ?_),hLimit.congr (fun n ↦ ?_)⟩
  · change originalNeckProbeFootprint (boundarySourceAffine top q) (s n)
        (planeRescale (compactSignedNeckCenter top q (c₀ n)) (d n) '' T) ⊆ Floer.closedStrip
    rw [hEq]
    exact h
  · change (∫ z in physicalBubbleFootprint (cylindricalComparableCentre top s c₀ n)
        (cylindricalComparableScale top d n) T, continuationDensity D (u (P.subsequence (ν n))).map z) =
        ∫ z in originalNeckProbeFootprint (boundarySourceAffine top q) (s n)
          (planeRescale (compactSignedNeckCenter top q (c₀ n)) (d n) '' T),
            continuationDensity D (u (P.subsequence (ν n))).map z
    rw [hEq]

private theorem original_moving_cylindrical_signed_cast_domain_mark
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : ContinuationData form}
    {q : R2} {lo hi K : Set M} {v : ℂ → M} {S S' : Set ℂ} (e : S = S')
    (T : FrozenPayloadOnChart D q lo hi K v S) :
    (e ▸ T : FrozenPayloadOnChart D q lo hi K v S').payload.attachmentValue = T.payload.attachmentValue := by
  subst S'
  rfl

/-- Actual selected signed first-root mark, proved by the finite
ordered physical telescope and the same original maximal packing.
The filled old level and accepted disc supply the actual marks. -/
theorem original_moving_boundary_root_mark_of_actual_maximality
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
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hEdge : (oldActual.shapes.shape inner).edge = some top)
    {δ : ℝ} {Z : Finset R2} {v₀ w : R2 → Target}
    (hW : NativeSelectedBubbleWindows u P.subsequence (a (level (Q.root inner)) ∘ R.select)
      δ (K' (Q.root inner)) Z v₀)
    {lo₀ hi₀ : ℝ → Set Target}
    (fill : NativePunctureRemovalOutcome (D' (Q.root inner)) lo₀ hi₀ (K' (Q.root inner)) Z v₀ w)
    (hqZ : p (Q.root inner) ∈ Z)
    (hxTr : (gauge.symm (p (Q.root inner),w (p (Q.root inner)))).2 ∈ range jₑ) :
    (Q.terminal inner).payload.attachmentValue = w (p (Q.root inner)) := by
  let root := Q.root inner
  let q := p root
  let hShape := oldActual.shapes.shape inner
  have hEdgeSome : hShape.edge = some top := hEdge
  have hDom : P.domain inner = HP := by
    simpa only [hEdgeSome,compactRootDomain] using hShape.domain_eq
  let T : FrozenPayloadOnChart (D' root) q (lo root) (hi root) (K' root) (P.map inner) HP :=
    hDom ▸ (Q.terminal inner)
  have hMark : T.payload.attachmentValue = (Q.terminal inner).payload.attachmentValue :=
    original_moving_cylindrical_signed_cast_domain_mark hDom (Q.terminal inner)
  have hMap : NativePhysicalAffineMapReadback u P.subsequence (P.center inner) (P.scale inner)
      (P.map inner) HP (P.attachment inner) := hDom ▸ oldActual.maps inner
  have hMass := original_moving_root_native_boundary_test_of_actual_maximality
    gap Q R hMax oldActual inner hK hConf hData hSide hB hqS he₀ he₀' heGraph he'
      hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hClamp hFirst hLagₑ hClosedₑ hLabelₑ hTraceₑ hRead hTrace hFinish
  have hout := NativeSelectedBubbleWindows.original_cylindrical_disc_root_mark_match
    top hSide (D' root) gauge hFirst hHoriz hVert hLagₑ hClosedₑ hK hRoot hShape hEdge
    (oldActual.shapes.anchors.anchor inner) hConf hData hTraceₑ hMass hW fill hqZ hxTr T hMap
  exact hMark.symm.trans hout

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_root_native_boundary_test_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_root_native_boundary_test_of_actual_maximality

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_root_mark_of_actual_maximality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.original_moving_boundary_root_mark_of_actual_maximality
