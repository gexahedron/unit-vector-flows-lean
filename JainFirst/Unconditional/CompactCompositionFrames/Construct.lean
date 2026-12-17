module

public import JainFirst.Unconditional.CompactCompositionFrames.Family

/-! Construction on an arbitrary matched pair of the compact comparison. The exterior branes are the two fixed physical boundary embeddings. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionFrames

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

local instance compactUniformFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactUniformDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactUniformDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactUniformJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


variable {R : RoundTrip E} (p : R.Matched) {δ : ℝ}

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The given embeddings are retained on both legs and throughout the composition. -/
theorem nonempty_family_of_embeddings
    (j₀ : SmoothEmbedding I₀ Iₛ ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ Iₛ ∞ N₁ Target)
    (hl : range j₀ = R.lower) (hh : range j₁ = R.upper)
    (hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = R.transverse.low)
    (hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = R.transverse.high)
    (m : NondegenerateEnd R.base R.lower R.upper)
    (F : AmbientFlow p.chart) (hδ : 0 ≤ δ) : Nonempty (Family p δ) := by
  classical
  have hn₀ : p.chord.val chordStart ∈ range j₀ := hl.symm ▸ p.chord.property.1
  have hn₁ : p.chord.val chordFinish ∈ range j₁ := hh.symm ▸ p.chord.property.2.1
  obtain ⟨n₀,-⟩ := hn₀
  obtain ⟨n₁,-⟩ := hn₁
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨Ba,hBa⟩ := compact_piece_bound R.forward R.bf m R.transverse p.output p.chord p.left
  obtain ⟨Bb,hBb⟩ := compact_piece_bound R.reverse R.br R.transverse m p.chord p.input p.right
  obtain ⟨U,Bp,Bf,hBp,hBf,hu⟩ := retained_frames p.chart F p.left.map p.right.map
    p.left.smooth p.right.smooth p.left.atInput p.right.atOutput hBa hBb
  obtain ⟨K₀,K₁,hK₀,hl₀,hK₁,hl₁,hK⟩ := trace_compacts p.chart p.left.map p.right.map
    p.left.smooth p.right.smooth p.left.atInput p.right.atOutput
    p.left.atLower p.left.atUpper p.right.atLower p.right.atUpper
  have hK₀i : K₀ ⊆ range j₀ := by rw [hl]; exact hl₀
  have hK₁i : K₁ ⊆ range j₁ := by rw [hh]; exact hl₁
  let c := p.chord.val chordStart
  obtain ⟨_,hΛ⟩ := F.features_bound c
  obtain ⟨A,hframe,hrot,hread,hA⟩ := uniform_compact_sections R j₀ j₁ hδ
    (F.compact_features c) (fun _ hf ↦ F.features_actual c hf) hΛ
    (hK₀.image (J).contMDiff.continuous) (image_sphereIncl_subset j₀ hK₀i)
    (hK₁.image (J).contMDiff.continuous) (image_sphereIncl_subset j₁ hK₁i) Bp Bf
  rw [hj₀,hj₁,hl,hh] at hA
  have hev : ∀ᶠ T in atTop, 4 ≤ T ∧ Nonempty (AtLength p δ F U A Bp Bf T) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),hu,hK,p.admissible] with T ht hU hk hg
    obtain ⟨hp,Fr,hFr,hft,hf⟩ := hU
    obtain ⟨ℓ,hℓ,hℓ'⟩ := clocks_compactified T (by linarith)
    have hzero (z : Point) (hz : z ∈ Floer.openStrip) (hw : z.1 ∉ Icc (-1 : ℝ) 1) :
        continuationNativeResidual (R.datum T) (p.preglue T) z = 0 := by
      exact selected_off_window R.forward R.reverse R.bf R.br R.c p.chart p.left p.right
        (by linarith) hg hz (lt_of_not_ge fun h ↦ hw (abs_le.mp h))
    obtain ⟨W,hW⟩ := hA T ht ℓ hℓ hℓ' (p.preglue T) hg.smooth
      (fun s ↦ (p.boundary hg s).1) (fun s ↦ (p.boundary hg s).2) Fr hft
      (fun s ↦ ⟨_,(hk s).1,rfl⟩) (fun s ↦ ⟨_,(hk s).2,rfl⟩) hp hf p.input.val p.output.val
      (p.outer_chords hg) (-1) 1 hzero
    exact ⟨ht,⟨⟨hg,hp,Fr,hFr,hf,ℓ,hℓ,W,hW⟩⟩⟩
  obtain ⟨S,hS⟩ := eventually_atTop.mp hev
  exact ⟨⟨F,U,A,hframe,hrot,hread,Bp,hBp,Bf,hBf,S,(hS S le_rfl).1,
    fun T hT ↦ Classical.choice (hS T hT).2⟩⟩

end JainFirst.Unconditional.CompactCompositionFrames
