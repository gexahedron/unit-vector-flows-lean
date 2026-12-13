module
public import JainFirst.Unconditional.CompactEndFrames.Family
public import JainFirst.Unconditional.CompactEndFrames.Sections
public import JainFirst.Unconditional.CompactEndFrames.Pieces
public import JainFirst.Unconditional.CompactEndFrames.Translate
public import JainFirst.Unconditional.CompactCompositionFrames.Trace

public import JainFirst.Unconditional.CompactEndFrames.Restored
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEquationContinuity.FramesNaturality
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! For all large necks, the original translated preglue lies in the same compact frame and trace sets. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndConstructFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)

local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactAtConstructDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactAtConstructDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactAtConstructJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

open JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CompactEndResidual

local notation "J" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Target" => (D → UnitSphere)
local notation "ν" => (volume.restrict openStrip : Measure Point)


open JainFirst.Unconditional.CompactCompositionFrames (AmbientFlow Transports)
open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "S₀" => Floer.closedStrip
local notation "Iₛ" => sphereProductModel D

variable {R : RoundTrip E} (m : NondegenerateEnd R.base R.lower R.upper)
  (e : Breaking R) {δ : ℝ}


open JainFirst.Unconditional.CompactCompositionFrames (retained_frames trace_compacts)
open JainFirst.Unconditional.CompactCompositionInverse (BaseWeight)
open JainFirst.Native.BlockG2 (lengthShift)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

theorem family_of_embeddings
    (j₀ : SmoothEmbedding I₀ Iₛ ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ Iₛ ∞ N₁ Target)
    (hl : range j₀ = R.lower) (hh : range j₁ = R.upper)
    (hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = R.transverse.low)
    (hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = R.transverse.high)
    (F : AmbientFlow (e.chart m)) (hδ : 0 ≤ δ) (hw : BaseWeight R δ) :
    Nonempty (Family m e δ) := by
  classical
  have hn₀ : e.chord.val chordStart ∈ range j₀ := hl.symm ▸ e.chord.property.1
  have hn₁ : e.chord.val chordFinish ∈ range j₁ := hh.symm ▸ e.chord.property.2.1
  obtain ⟨n₀,-⟩ := hn₀
  obtain ⟨n₁,-⟩ := hn₁
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨ha,hb,he,hf,hal,hau,hbl,hbu⟩ := e.pieces
  obtain ⟨Ba,Bb,hBa,hBb⟩ := e.piece_bounds hw
  obtain ⟨U,Bp,Bf,hBp,hBf,hu⟩ := retained_frames (e.chart m) F e.left e.right ha hb he hf
    (Ba := Ba) (Bb := Bb) hBa hBb
  obtain ⟨K₀,K₁,hK₀,hl₀,hK₁,hl₁,hK⟩ := trace_compacts (e.chart m) e.left e.right
    ha hb he hf hal hau hbl hbu
  have hK₀i : K₀ ⊆ range j₀ := by rw [hl]; exact hl₀
  have hK₁i : K₁ ⊆ range j₁ := by rw [hh]; exact hl₁
  let c := e.chord.val chordStart
  obtain ⟨_,hΛ⟩ := F.features_bound c
  obtain ⟨A,ℓ,ro,hn,hro,hℓ,hframe,hrot,hread,hA⟩ := uniform_sections R e.length j₀ j₁ hδ
    (F.compact_features c) (fun _ hf ↦ F.features_actual c hf) hΛ
    (hK₀.image (J).contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀i)
    (hK₁.image (J).contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁i) Bp Bf
  rw [hj₀,hj₁,hl,hh] at hA
  have hd : Tendsto (fun L : ℝ ↦ L/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hev : ∀ᶠ L in atTop, 4 ≤ L ∧ Nonempty (AtLength m e δ F U A ℓ Bp Bf L) := by
    filter_upwards [eventually_ge_atTop (4:ℝ),hd.eventually hu,hd.eventually hK,
      e.preglue_geometry m] with L ht hU hk hg
    obtain ⟨hp,S,hs,hft,hf'⟩ := hU
    obtain ⟨hy,hsm,hends,hoff⟩ := hg
    obtain ⟨hp',Fr,hFr,hft',hb'⟩ := translate_frame (e.chart m) F e.left e.right U (R := L)
      hp S hs hft hf' (e.translation L) (e.preglue m L) hy
    have htrace (s : ChordInterval) :
        e.preglue m L (s,chordStart) ∈ K₀ ∧ e.preglue m L (s,chordFinish) ∈ K₁ := by
      rw [hy,compactStripShift_apply,compactStripShift_apply]
      exact hk (lengthShift (e.translation L) s)
    obtain ⟨W,⟨Φ⟩,hW⟩ := hA _ hsm
      (fun s ↦ hl₀ (htrace s).1) (fun s ↦ hl₁ (htrace s).2) Fr hft'
      (fun s ↦ ⟨_,(htrace s).1,rfl⟩) (fun s ↦ ⟨_,(htrace s).2,rfl⟩)
      hp' hb' e.input.val e.output.val hends _ _ hoff
    exact ⟨ht,⟨⟨hp',Fr,hFr,hb',W,Φ,hW⟩⟩⟩
  obtain ⟨S,hS⟩ := eventually_atTop.mp hev
  exact ⟨⟨F,U,A,ℓ,ro,hn,hro,hℓ,hframe,hrot,hread,Bp,hBp,Bf,hBf,S,(hS S le_rfl).1,
    fun L hL ↦ Classical.choice (hS L hL).2⟩⟩


end JainFirst.Unconditional.CompactEndFrames
