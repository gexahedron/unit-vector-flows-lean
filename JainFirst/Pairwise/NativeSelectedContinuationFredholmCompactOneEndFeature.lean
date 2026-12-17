module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmProjectedSphereJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFeatureJet

/-! Literal compact continuation feature data along the supplied full original chord. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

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

local instance fredholmCompactEndFeatureCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactEndFeatureCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactEndFeatureCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmCompactEndFeatureCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmCompactEndFeatureCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "tail" out => ite (out = true) (atBot : Filter ℝ) atTop
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

abbrev compactRetainedFeature
    (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (l : C(ChordInterval,ℝ)) : Point → Feature :=
  let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
  stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u F.matrix))

abbrev compactRetainedFrozenFeature
    (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (out : Bool) : ℝ → Feature := compactContinuationFrozenFeature incl u F.matrix out

/-- Smoothness and quantitative tails of the very same geometric feature
as in the section constructor, retaining the actual limiting frame. -/
structure CompactRetainedEndFeatureData
    (u : C(Square, Target)) (F : CobordismFixedBoundaryAmbientFrame incl u)
    (l : C(ChordInterval,ℝ)) (out : Bool) (r : ℝ) : Prop where
  actual_smooth : ContDiffOn ℝ ∞ (compactRetainedFeature u F l) Sclosed
  limit_smooth : ContDiffOn ℝ ∞ (fun z : Point ↦ compactRetainedFrozenFeature u F out z.2) Sclosed
  feature_width : ContDiffOn ℝ ∞ (compactRetainedFrozenFeature u F out) Width
  frame_width : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width
  limit_rate : FullChordJet (compactRetainedFeature u F l)
    (fun z : Point ↦ compactRetainedFrozenFeature u F out z.2)
    (if (!out) = true then (atTop : Filter ℝ) else atBot) (fun s ↦ Real.exp (-r * |s|))

theorem compactRetainedFrameJet_of_nativeEnd
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {L₀ L₁ : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ L₀ L₁ input output)
    (out : Bool) (g : C(ChordInterval, Target)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) Sclosed)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix) :
    let F := continuationRetainedCertFrameSphereProduct u.map Ft
    let a (z : Point) := F.matrix (side out,chordParameter z.2)
    ContDiffOn ℝ ∞ a Sclosed ∧
      FullChordJet (stripMap F.matrix) a (tail out) (fun s ↦ Real.exp (-r * |s|)) := by
  let π (d : D) (a : Target) := a d
  have hπ (d : D) : ContMDiff I (𝓡 2) ∞ (π d) :=
    contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2) (i := d)
  let v : C(Square, Target) := u.map
  have hv (q : Square) (d : D) : v q d = π d (u.map q) := rfl
  exact projectedSphere_productFrame_fullChordJet
    (E := Fibre) (H := ModelPi (fun _ : D ↦ R²)) (M := Target) («I» := I) (ι := D)
    u out g hEnd hg hFace π hπ v hv Ft hCert

theorem compactRetainedEndFeatureData_of_frameJet
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {L₀ L₁ : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ L₀ L₁ input output)
    (F : CobordismFixedBoundaryAmbientFrame incl u.map)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (out : Bool) (g : C(ChordInterval, Target)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) Sclosed)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t)
    (hFInf : ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (side out,chordParameter z.2)) Sclosed)
    (hFJ : FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (side out,chordParameter z.2))
      (tail out) (fun s ↦ Real.exp (-r * |s|))) :
    CompactRetainedEndFeatureData u.map F l out r := by
  let tArg (t : ℝ) : Point := (0,t)
  have hArg : ContDiffOn ℝ ∞ tArg Width := contDiffOn_const.prodMk contDiffOn_id
  have hInArg : MapsTo tArg Width Sclosed := fun _ h ↦ h
  let χ := compactRetainedFeature u.map F l
  let χInf := compactRetainedFrozenFeature u.map F out
  have hJets : ContDiffOn ℝ ∞ χ Sclosed ∧
      ContDiffOn ℝ ∞ (fun z : Point ↦ χInf z.2) Sclosed ∧
      FullChordJet χ (fun z : Point ↦ χInf z.2) (tail out) (fun s ↦ Real.exp (-r * |s|)) :=
    compactContinuation_fullFeatureJet
      (E := Fibre) (H := ModelPi (fun _ : D ↦ R²)) (M := Target) («I» := I) («A» := A)
      u incl F out g hEnd hg hFace l hl hFInf hFJ
  have hχW : ContDiffOn ℝ ∞ χInf Width := hJets.2.1.comp hArg hInArg
  have hFW : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width :=
    hFInf.comp hArg hInArg
  refine ⟨hJets.1,hJets.2.1,hχW,hFW,?_⟩
  have hTailEq : (if (!out) = true then (atTop : Filter ℝ) else atBot) = tail out := by
    cases out <;> rfl
  rw [hTailEq]
  exact hJets.2.2

theorem compactRetainedEndFeatureData_of_nativeEnd
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {L₀ L₁ : ChordInterval → Set Target}
    {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ L₀ L₁ input output)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (out : Bool) (g : C(ChordInterval, Target)) {r : ℝ}
    (hEnd : ContinuationEndJetsAt u out g r)
    (hg : ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun z : Point ↦ g (chordParameter z.2)) Sclosed)
    (hFace : ∀ t : ChordInterval, u.map (side out,t) = g t) :
    CompactRetainedEndFeatureData u.map (continuationRetainedCertFrameSphereProduct u.map Ft) l out r := by
  let F := continuationRetainedCertFrameSphereProduct u.map Ft
  have hJet := compactRetainedFrameJet_of_nativeEnd u out g hEnd hg hFace Ft hCert
  exact compactRetainedEndFeatureData_of_frameJet u F l hl out g hEnd hg hFace hJet.1 hJet.2

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.compactRetainedEndFeatureData_of_nativeEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compactRetainedEndFeatureData_of_nativeEnd

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
