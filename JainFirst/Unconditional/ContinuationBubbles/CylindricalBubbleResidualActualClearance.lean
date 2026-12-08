module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualPerParent
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestClearance
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximal
import all JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryFootprint

/-! At a genuine real attachment of a sphere to its signed parent, the
mixed comparable scale is forced by the literal physical edge clearance. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

/-- Derive the precise mixed source scales for the actual nearest old
signed parent. No comparable radius is chosen as an independent
analytic premise; positivity is repaired only on a discarded prefix. -/
theorem cylindrical_actual_real_parent_clearance
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ δ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀} {P : PhysicalAffinePacking u δ N}
    {Q : FrozenPayloadPackingTrimmed D' p lo hi K' P}
    {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hActual : FrozenPayloadPackingActualMaps level a R)
    {inner parent : Fin N} {top : Bool}
    (hPlane : (hActual.shapes.shape inner).edge = none)
    (hEdge : (hActual.shapes.shape parent).edge = some top)
    (hParent : immediateNativeAncestor P inner parent) {z : ℂ} (hz : z.im = 0)
    (hRelative : Tendsto (fun n ↦ (P.center inner n-P.center parent n)/(P.scale parent n : ℂ))
      atTop (𝓝 z)) :
    ∃ (c : ℕ → ℂ) (d : ℕ → ℝ),
      P.center inner = (fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) + c n) ∧
      Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))) ∧
      (p (Q.root inner)).2 = (if top then 1 else 0) ∧
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n)) ∧
      Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/P.scale parent n) atTop (𝓝 0) ∧
      (∀ j q, q ∈ P.attachment j →
        Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 q) →
        Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
        Tendsto (fun n ↦ d n/P.scale j n) atTop (𝓝 0)) := by
  let c (n : ℕ) := P.center inner n - (a (level (Q.root inner)) (R.select n) : ℂ)
  let d₀ (n : ℕ) := cylindricalSphereClearance top (P.center inner n)
  let d (n : ℕ) := if 0 < d₀ n then d₀ n else 1
  obtain ⟨hPos,hZero,hIn,hOut⟩ :=
    native_real_attachment_has_clearance_scale ((hActual.shapes.shape inner).planeClearance hPlane)
      (hActual.shapes.shape parent) hEdge hRelative hz (P.scale_nonzero inner)
      (hActual.shapes.anchors.anchor parent).2
  have hdEq : d =ᶠ[atTop] d₀ := hPos.mono fun n hn ↦ by
    change 0 < d₀ n at hn
    simp [d,hn]
  have hdPos (n : ℕ) : 0 < d n := by
    by_cases h : 0 < d₀ n <;> simp [d,h]
  have hC : P.center inner =
      (fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) + c n) := by
    funext n
    dsimp [c]
    abel
  have hReal (n : ℕ) : cylindricalSphereClearance top (c n) = d₀ n := by
    cases top <;> simp [c,d₀,cylindricalSphereClearance,Complex.sub_im]
  have hIm : Tendsto (fun n ↦ (c n).im) atTop (𝓝 (p (Q.root inner)).2) := by
    simpa only [c,Function.comp_def,Complex.equivRealProdCLM_symm_apply_im] using
      (Complex.continuous_im.tendsto (LInv (p (Q.root inner)))).comp
        (hActual.shapes.anchors.anchor inner).1
  have hSide : (p (Q.root inner)).2 = (if top then 1 else 0) := by
    have hClear : Tendsto (fun n ↦ cylindricalSphereClearance top (c n)) atTop (𝓝 0) :=
      hZero.congr fun n ↦ (hReal n).symm
    cases top
    · simp only [Bool.false_eq_true,ite_false,cylindricalSphereClearance] at hClear ⊢
      exact tendsto_nhds_unique hIm hClear
    · simp only [ite_true,cylindricalSphereClearance] at hClear ⊢
      have hOne : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := tendsto_nhds_unique (hOne.sub hIm) hClear
      linarith
  have hIn' : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine hIn.congr' ?_
    filter_upwards [hdEq] with n hn
    change |P.scale inner n|/d₀ n = |P.scale inner n/d n|
    rw [abs_div,abs_of_pos (hdPos n),hn]
  have hOut' : Tendsto (fun n ↦ d n/P.scale parent n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine hOut.congr' ?_
    filter_upwards [hdEq] with n hn
    change d₀ n/|P.scale parent n| = |d n/P.scale parent n|
    rw [abs_div,abs_of_pos (hdPos n),hn]
  exact ⟨c,d,hC,(hActual.shapes.anchors.anchor inner).1,hSide,hdPos,hZero.congr' hdEq.symm,
    hdEq.mono fun n hn ↦ hn.trans (hReal n).symm,hIn',hOut',
    cylindrical_scale_below_full_ancestral_chain P hParent hOut'⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_real_parent_clearance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_real_parent_clearance
