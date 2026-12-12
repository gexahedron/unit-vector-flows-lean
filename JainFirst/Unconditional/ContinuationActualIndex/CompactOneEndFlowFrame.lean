module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameAttachment
public import JainFirst.Unconditional.ContinuationActualIndex.CompactFinalizeSameGauge

/-! The full chord flow at either retained end, with literal coefficient and trace readback. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance indexCompactOneEndCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance indexCompactOneEndCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance indexCompactOneEndCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance indexCompactOneEndCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance indexCompactOneEndCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance indexCompactOneEndContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "Sclosed" => Floer.closedStrip
local instance indexCompactOneFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (D → UnitSphere)} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {a₀ : HilbertParameters}
  {S : SpatialStripTube (sphereProductModel D) (M := (D → UnitSphere)) δ planes}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := (D → EuclideanSpace ℝ (Fin 2))) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := (D → EuclideanSpace ℝ (Fin 2))) 4}

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exactCompactOneEnd_withFlowFrame
    (hω : form.IsSymplectic) (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft).matrix)
    (l : C(ChordInterval, ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (out : Bool) {P : StripData form} (hSide : P = if out = true then Pminus else Pplus)
    {g₀ g₁ : Set Target} (g : HamiltonianChord P g₀ g₁)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g.val t)
    {r gap : ℝ} (hr : 0 < r) (hEnd : ContinuationEndJetsAt u out g.val r)
    (lower upper : BraneData I Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hg₀ : g.val (chordParameter 0) ∈ lower.support) (hg₁ : g.val (chordParameter 1) ∈ upper.support)
    (hGap : δ < gap) (hSpec : EndSpectralRealization P lower upper (chordFlow P 0) g gap)
    (normalize : A → Target) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo incl univ U) (hleft : LeftInverse normalize incl)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, Fibre) Target Fibre ∞) (hx : g.val chordStart ∈ ψ.source)
    (P₀ P₁ : Submodule ℝ Fibre)
    (hP₀ : ∀ v, v ∈ P₀ ↔ lower.TangentAt (g.val (chordParameter 0))
      ((continuationRetainedCertFrameSphereProduct u.map Ft).frame (side out,chordParameter 0) v))
    (hP₁ : ∀ v, v ∈ P₁ ↔ upper.TangentAt (g.val (chordParameter 1))
      ((continuationRetainedCertFrameSphereProduct u.map Ft).frame (side out,chordParameter 1) v)) :
    (∀ z ∈ Sclosed, C.background z =
      (compactRetainedFeature u.map (continuationRetainedCertFrameSphereProduct u.map Ft) l z,
        fderivWithin ℝ (compactRetainedFeature u.map (continuationRetainedCertFrameSphereProduct u.map Ft) l) Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius,
      T.smoothReadout ((compactRetainedFeature u.map (continuationRetainedCertFrameSphereProduct u.map Ft) l z).2,x) =
        incl (S.tube (z,x))) →
    let β := closedFrozenFeatureJet (compactRetainedFrozenFeature u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft) out)
    ContDiffOn ℝ ∞ β Width ∧
    (∃ B ≥ 0, ∀ᶠ s in (if (!out) = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
      ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|)) ∧
    ∃ R : NormalizedEndAttachment δ P₀ P₁ (fun t ↦ C.principal (a₀, β t,0))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β t,x)) 0),
      ∀ t ∈ Width, ∀ v : Fibre,
        (Ft.tangentFromModel (side out,chordParameter t) (R.gauge t v) : Fibre) =
          chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t
            ((partialChartFrame ψ (g.val chordStart) hx).symm v) := by
  intro hbg hRead
  let F := continuationRetainedCertFrameSphereProduct u.map Ft
  have hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g.val (chordParameter z.2)) Sclosed :=
    g.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have geo : CompactRetainedEndFeatureData u.map F l out r :=
    compactRetainedEndFeatureData_of_nativeEnd u Ft hCert l hl out g.val hEnd hg hFace
  have hEndH (t : ℝ) (y : Target) : (family.data a₀).hamiltonian
      (((if out = true then (-2 : ℝ) else 2),t),y) = P.hamiltonian (t,y) := by
    cases out
    · have hP : P = Pplus := hSide
      rw [hP]
      exact (family.exact_positive a₀).hamiltonian 2 (by norm_num) t y
    · have hP : P = Pminus := hSide
      rw [hP]
      exact (family.exact_negative a₀).hamiltonian (-2) (by norm_num) t y
  have hEndJ (t : ℝ) (y : Target) : D₀.complexStructure.tangentEndomorphism
      (((if out = true then (-2 : ℝ) else 2),t),y) = P.complexStructure.tangentEndomorphism (t,y) := by
    rw [← family.sameComplexStructure a₀]
    cases out
    · have hP : P = Pplus := hSide
      rw [hP]
      exact (family.exact_positive a₀).complexStructure 2 (by norm_num) t y
    · have hP : P = Pminus := hSide
      rw [hP]
      exact (family.exact_negative a₀).complexStructure (-2) (by norm_num) t y
  obtain ⟨cert,hcert⟩ :=
    exists_compactEndAttachment_withFlowFrame P hω g lower upper hLag₀ hLag₁ hg₀ hg₁
      hGap hSpec family a₀ incl j₀ j₁ u.map F T out hFace geo.feature_width geo.frame_width hEndH hEndJ
      normalize hU hN hiU hleft ψ hx P₀ P₁ hP₀ hP₁
  obtain ⟨hβ,hB,R,hR⟩ := CompactRetainedEnd.finalize_sameGauge hω.isNondegenerate C u.map F j₀ j₁ T l hl out hr geo
    normalize hU hN hiU hleft P₀ P₁ cert hbg hRead
  refine ⟨hβ,hB,R,?_⟩
  rw [hR]
  exact hcert

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
