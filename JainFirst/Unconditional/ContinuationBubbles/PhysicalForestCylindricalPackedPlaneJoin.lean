module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrderedChain
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior

/-! The exact moving-cylindrical sphere-to-plane edge in the selected
physical bubble packing. The moving graph input is the original chart
for the selected root, and saturation rejects each admissible fixed
clean test. The resulting ordered chain uses literal physical centres,
not a replacement compact strip or an assumed annular residual. -/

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

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

/-- A packed moving/cylindrical sphere attaching to its actual nearest
packed plane contributes a complete physical neck chain between the
existing infinity mark and the filled parent's attaching value.
The actual rays, clearance, and every intervening band are produced on
one original strict subsequence. -/
theorem cylindrical_sphere_to_nearest_packed_plane_chain_of_clean_tests
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (oldActual : FrozenPayloadPackingActualMaps level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n-a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (inner outer : Fin N) (hNear : immediateNativeAncestor P inner outer)
    (hPlane : (oldActual.shapes.shape inner).edge = none)
    (hOuterPlane : (oldActual.shapes.shape outer).edge = none) {z : ℂ}
    (hAt : Tendsto (fun n ↦ (P.center inner n-P.center outer n)/(P.scale outer n:ℂ)) atTop (𝓝 z))
    (hK : IsCompact (K' (Q.root inner)))
    {gauge : Gauge}
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) gauge u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    (hClean : p (Q.root inner) ∈ Floer.closedStrip →
      NativePackedPlaneFixedCleanMass P (a (level (Q.root inner)) ∘ R.select) inner) :
    z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
        Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel)
          (Q.terminal inner).payload.attachmentValue (P.map outer z)) := by
  obtain ⟨_hRoot,hzA,hzD,τ,hτ,_,hρ,hρ₀,hRatio,hClear,⟨hRays⟩⟩ :=
    physical_cylindrical_nearest_packed_planes_native_rays Q R oldActual hOrder hUnique inner outer
      hNear hPlane hOuterPlane hAt
  refine ⟨hzA,hzD,?_⟩
  let Pτ := P.refineOriginal τ hτ
  let a₀ := a (level (Q.root inner)) ∘ R.select
  let c (n : ℕ) := P.center inner n-(a₀ n:ℂ)
  let ρ (n : ℕ) := |Pτ.scale outer n|
  have hτT := hτ.tendsto_atTop
  have hc : Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))) :=
    (oldActual.shapes.anchors.anchor inner).1
  have hcτ : Tendsto (c ∘ τ) atTop (𝓝 (LInv (p (Q.root inner)))) := hc.comp hτT
  have hq : p (Q.root inner) ∈ Floer.closedStrip := by
    have hClosed : IsClosed (Complex.im ⁻¹' Icc (0:ℝ) 1) :=
      isClosed_Icc.preimage Complex.continuous_im
    have hx : LInv (p (Q.root inner)) ∈ Complex.im ⁻¹' Icc (0:ℝ) 1 := by
      apply hClosed.mem_of_tendsto hcτ
      filter_upwards [hρ,hClear] with n hn hm
      exact Ioo_subset_Icc_self (hm (mem_ball_self hn))
    have hqEq : L (LInv (p (Q.root inner))) = p (Q.root inner) :=
      Complex.equivRealProdCLM.apply_symm_apply _
    rw [← hqEq]
    exact hx
  have hMass := hClean hq
  have hε₀ : Tendsto (fun n ↦ |Pτ.scale inner n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using ((oldActual.refineOriginal hτ).shapes.anchors.anchor inner).2.abs
  have hHier :
      (¬ ∃ j, NativeAffineParent Pτ.center Pτ.scale Pτ.attachment inner j) ∨
      ∃ j, immediateNativeAncestor Pτ inner j ∧
        ∃ U : ℝ, ∀ᶠ n in atTop,ρ n ≤ U * |Pτ.scale j n| :=
    Or.inr ⟨outer,(immediateNativeAncestor_refineOriginal_iff P hτ inner outer).2 hNear,
      1,Eventually.of_forall fun _ ↦ by rw [one_mul]⟩
  let hEmb := cylindrical_neck_euclidean_smoothEmbedding (edge := edge)
  obtain ⟨sel,hSel,hOrig,hChain⟩ := physical_packed_plane_ordered_chain_of_native_clean_mass
    hΩ (D' (Q.root inner)) Pτ (a₀ ∘ τ) inner (hMass.refine hτ) hK
    (hData.refineOriginalForPackedPlane hτ) (fun n ↦ hConf (τ n))
    hEmb.isEmbedding hEmb.isImmersion hcτ hρ hε₀ hρ₀ hRatio hHier hClear hRays
  exact ⟨τ ∘ sel,hτ.comp hSel,hOrig,hChain⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_sphere_to_nearest_packed_plane_chain_of_clean_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_sphere_to_nearest_packed_plane_chain_of_clean_tests
