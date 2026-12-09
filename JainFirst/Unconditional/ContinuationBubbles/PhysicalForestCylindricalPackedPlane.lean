module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneJoin
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneMass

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
theorem cylindrical_actual_sphere_to_nearest_packed_plane_chain
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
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
    {B : ℝ} (hB : ∀ᶠ n in atTop,(u (P.subsequence n)).energy ≤ B)
    {V₀ W₀ : Type} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
    [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
    {e₀ : Target → V₀} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion Iret 𝓘(ℝ,V₀) ∞ e₀)
    {e : R2 × Target → W₀} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W₀) ∞ e)
    {read : W₀ → V₀} (hReadS : ContDiff ℝ 1 read)
    {F₀ H₀ B₀ F₁ H₁ B₁ : Type}
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace B₀] [ChartedSpace H₀ B₀] [IsManifold I₀ ∞ B₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace B₁] [ChartedSpace H₁ B₁] [IsManifold I₁ ∞ B₁]
    {j₀ : B₀ → Target} {j₁ : B₁ → Target}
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
      (K' (Q.root inner)) top (if top then range j₁ else range j₀) (if top then hi (Q.root inner) else lo (Q.root inner))) :
    z ∈ P.attachment outer ∧ z ∈ P.domain outer ∧
      ∃ sel : ℕ → ℕ, StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
        Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel)
          (Q.terminal inner).payload.attachmentValue (P.map outer z)) :=
  cylindrical_sphere_to_nearest_packed_plane_chain_of_clean_tests gap Q R oldActual
    hOrder hUnique inner outer hNear hPlane hOuterPlane hAt hK hConf hData
    (fun hq ↦ cylindrical_actual_packed_plane_fixed_clean_mass gap Q R hMax oldActual inner
      hK hConf hData hB hq he₀ he₀' he he' hReadS hLag₀ hLag₁ hClosed₀ hClosed₁ hClamp
      hFirst hRead hTrace hFinish)

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_sphere_to_nearest_packed_plane_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_actual_sphere_to_nearest_packed_plane_chain
