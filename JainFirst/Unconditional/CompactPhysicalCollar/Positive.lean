module

public import JainFirst.Unconditional.CompactEndPhase.Matrices
public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesJetsCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.CompactPhysicalCollar.Shift
public import JainFirst.Unconditional.CompactPhysicalCollar.Collar
import all JainFirst.Floer.StripDomain

/-! Choose the physical positive frames before the length and retain their actual boundary planes. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Matrix Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.CompactPhysicalCollar
open JainFirst.Unconditional.CompactEndFrames

open JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt norm_le_three_of_mem
  stripParameter_zero)

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Λ" => HilbertParameters
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.CompactCompositionError
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (uniqueDiffOn_closedStrip')

local notation "S₀" => Floer.closedStrip
variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Target" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Amb" => D → Vec3
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Amb
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Amb
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

attribute [local instance] assemblyJetProper

open ContinuationEquationContinuity JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

theorem positive_frames
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    {D₀ : Floer.ContinuationData σ} {Pminus Pplus : StripData σ} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {P : StripData σ}
    (hcol : PositiveExactCollar (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) P
      (range j₀) (range j₁))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, D → UnitSphere)} {x y : HamiltonianChord P (range j₀) (range j₁)}
    (C : ChordFlowCoordinates P (range j₀) (range j₁) x.val V)
    (w : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) x.val output)
    (u : Strip P y x) (F : AmbientFlow C)
    (hBu : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap u.map z)) Floer.closedStrip z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (fun z ↦
      cobordismFixedBoundary_sphereProductInclusion D (stripMap w.map z)) Floer.closedStrip z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ T : PositiveCollar (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) δ C w u,
      CompactTraceFamily j₀ j₁ (N := T.start) (positiveBreakingPreglue C w u)
        T.frame
        (fun R hR ↦ (T.frames R hR).planes) := by
  classical
  obtain ⟨n₀, -⟩ := x.property.1
  obtain ⟨n₁, -⟩ := x.property.2.1
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨N,hN⟩ := exists_positiveBreakingPreglueAt C w u hcol
  have hd : Tendsto (fun L : ℝ ↦ L / 2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hg := eventually_good C w.map u.map w.smooth u.smooth w.atInput u.atOutput
  have hy : ∀ᶠ R in atTop, positiveBreakingPreglue C w u R =
      compactStripShift (-(R/2)) (splice C w.map u.map (R/2)) := by
    filter_upwards [eventually_ge_atTop N,hd.eventually hg] with R hR h
    exact positive_shift C w u (hN.at_length R hR) h
  obtain ⟨U,Bp,Bf,hu⟩ := shifted_frames C F w.map u.map
    w.smooth u.smooth w.atInput u.atOutput hBw hBu
    (positiveBreakingPreglue C w u) (fun R ↦ -(R/2)) hy
  obtain ⟨K₀,K₁,hK₀,hK₀L,hK₁,hK₁L,hKev⟩ := exists_positive_boundaryCompacts C w u hcol
  let c := x.val chordStart
  obtain ⟨B,hB⟩ := F.features_bound c
  obtain ⟨A,ℓ,hℓ,hfst,_,hro,hNatural,hA⟩ := exists_uniformFramedSections_natural
    j₀ j₁ (hσ).isNondegenerate family a₀ hδ
    (F.compact_features c) (fun _ hf ↦ F.features_actual c hf) hB
    (hK₀.image (incl).contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀L)
    (hK₁.image (incl).contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁L) Bp Bf
  obtain ⟨start,hs⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and
    (hu.and (hKev.and (positive_valid C w u U hcol))))
  have hAt := hN.mono (hs start le_rfl).1
  choose H hF hfeat hBound using fun R (hR : start ≤ R) ↦ (hs R hR).2.1.2
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ W : FramedSectionAt (family.data a₀) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) y.val output A
        (positiveBreakingPreglue C w u R),
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature incl (positiveBreakingPreglue C w u R)
          (H R hR).matrix) ∧
        W.planes = cobordismFixedBoundaryTracePlanes j₀ j₁ (positiveBreakingPreglue C w u R)
          (H R hR).frame (hAt.at_length R hR).atLower (hAt.at_length R hR).atUpper := by
    have hr := hAt.at_length R hR
    have ht := (hs R hR).2.2.1
    refine hA (positiveBreakingPreglue C w u R) hr.smooth hr.atLower hr.atUpper (H R hR)
      (hfeat R hR) (fun s ↦ ⟨_,(ht s).1,rfl⟩) (fun s ↦ ⟨_,(ht s).2,rfl⟩)
      (hs R hR).2.1.1 (hBound R hR) y.val output
      (fun t ↦ ⟨hr.atOutput t,hr.atInput t⟩) (R / 2 - 1) (R / 2 + 1) ?_
    intro z hz hz'
    refine hr.off_splice z hz ?_
    rw [mem_Icc,not_and_or,not_le,not_le] at hz'
    rcases hz' with h|h
    · rw [lt_abs]; right; linarith
    · rw [lt_abs]; left; linarith
  refine ⟨{
    start := start
    coefficients := A
    frames := fun R hR ↦ Classical.choose (hframes R hR)
    preglue_at := hAt
    flow := F
    transports := U
    valid := fun R hR ↦ (hs R hR).2.2.2
    clock := ℓ
    clock_eq := hℓ
    frame := H
    follows := hF
    frameFeature_eq := hfst
    natural := hNatural
    readout_centre := hro
    features_eq := fun R hR ↦ (Classical.choose_spec (hframes R hR)).1 },?_,?_⟩
  · intro R hR
    exact ⟨(hAt.at_length R hR).atLower,(hAt.at_length R hR).atUpper,
      (Classical.choose_spec (hframes R hR)).2⟩
  · refine ⟨incl '' K₀,incl '' K₁,hK₀.image (incl).contMDiff.continuous,
      image_sphereIncl_subset j₀ hK₀L,hK₁.image (incl).contMDiff.continuous,
      image_sphereIncl_subset j₁ hK₁L,?_⟩
    intro R hR q
    have ht := (hs R hR).2.2.1
    exact ⟨⟨_,(ht q).1,rfl⟩,⟨_,(ht q).2,rfl⟩⟩

end JainFirst.Unconditional.CompactPhysicalCollar
