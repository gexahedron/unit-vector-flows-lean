module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmExactPhysicalEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactOneEndFeature
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactEndGeometry

/-! Attach the certified exact compact physical end to the literal retained state coefficients. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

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

local instance fredholmCompactEndFinalizeCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactEndFinalizeCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactEndFinalizeCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmCompactEndFinalizeCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmCompactEndFinalizeCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmCompactEndFinalizeContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

namespace CompactRetainedEnd

abbrev readout (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u F.matrix) (x : Feature × Fibre) : A :=
  T.smoothReadout (x.1.2,x.2)

abbrev clock (x : Feature) : Point := (x.1,x.2.1)

abbrev principalModel
    (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u F.matrix)
    (a₀ : HilbertParameters) (out : Bool) (data : ContinuationData form)
    (normalize : A → Target) (t : ℝ) : Fibre →L[ℝ] Fibre :=
  NativeSelectedContinuationSection.principal (readout u F j₀ j₁ T) clock
    (continuationSpatialAmbientStructure incl normalize data.complexStructure)
    (a₀, frozenFeatureJet (compactRetainedFrozenFeature u F out) t,0)

abbrev potentialModel
    (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u F.matrix)
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (out : Bool) (normalize : A → Target) (t : ℝ) : Fibre →L[ℝ] Fibre :=
  fderiv ℝ (fun x : Fibre ↦ NativeSelectedContinuationSection.zeroth (readout u F j₀ j₁ T) clock
    (continuationSpatialAmbientStructure incl normalize D₀.complexStructure)
    (selectedContinuationAmbientHamiltonian incl normalize family)
    (a₀, frozenFeatureJet (compactRetainedFrozenFeature u F out) t,x)) 0

abbrev SignedResult (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (positive : Bool) (r : ℝ) (P₀ P₁ : Submodule ℝ Fibre) (β : ℝ → Jet) : Prop :=
  ContDiffOn ℝ ∞ β Width ∧
  (∃ B ≥ 0, ∀ᶠ s in (if positive = true then (atTop : Filter ℝ) else atBot), ∀ t ∈ Width,
    ‖C.background (s,t) - β t‖ ≤ B * Real.exp (-r * |s|)) ∧
  Nonempty (NormalizedEndAttachment δ P₀ P₁ (fun t ↦ C.principal (a₀, β t,0))
    (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β t,x)) 0))

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem finalize (hω : form.IsNondegenerate)
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u F.matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (out : Bool) {r : ℝ} (hr : 0 < r)
    (geo : CompactRetainedEndFeatureData u F l out r)
    (normalize : A → Target) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo incl univ U) (hleft : LeftInverse normalize incl)
    (P₀ P₁ : Submodule ℝ Fibre)
    (hC : NormalizedEndAttachment δ P₀ P₁ (principalModel u F j₀ j₁ T a₀ out D₀ normalize)
      (potentialModel u F j₀ j₁ T family a₀ out normalize))
    (hbg : ∀ z ∈ Sclosed, C.background z =
      (compactRetainedFeature u F l z, fderivWithin ℝ (compactRetainedFeature u F l) Sclosed z))
    (hTube : ∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius,
      readout u F j₀ j₁ T (compactRetainedFeature u F l z,x) = incl (S.tube (z,x))) :
    SignedResult C (!out) r P₀ P₁
      (closedFrozenFeatureJet (compactRetainedFrozenFeature u F out)) := by
  let χ := compactRetainedFeature u F l
  let χInf := compactRetainedFrozenFeature u F out
  let q := readout u F j₀ j₁ T
  have hc : ContDiff ℝ ∞ (clock (D := D)) := contDiff_fst.prodMk contDiff_snd.fst
  have hClock (z : Point) (hz : z ∈ Sclosed) : clock (χ z) = (continuationBoundedLength 1 z.1,z.2) := by
    change (l (stripParameter z.1), (chordParameter z.2 : ℝ)) = _
    rw [hl, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  obtain ⟨hq,hGeom⟩ := compactFrozenReadoutGeometry incl j₀ j₁ u F T out
  have hIn (t : ℝ) (_ : t ∈ Width) :
      Injective (vertical q (χInf t,(0 : Fibre))) := (hGeom t).2.2
  have hCentre (t : ℝ) (_ : t ∈ Width) : q (χInf t,(0 : Fibre)) ∈ U := by
    have he : q (χInf t,(0 : Fibre)) = incl (u (side out,chordParameter t)) := (hGeom t).1
    rw [he]
    exact hiU (mem_univ _)
  unfold SignedResult
  exact C.exactPhysicalEndAttachment (E := Fibre) (M := Target) (X := Feature)
    hω (!out) hr incl (incl).contMDiff normalize hU hN hiU hleft
    q hq clock hc χ geo.actual_smooth hClock hTube hbg χInf geo.limit_smooth geo.limit_rate hIn hCentre P₀ P₁ hC

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.CompactRetainedEnd.finalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finalize

end CompactRetainedEnd

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
