module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingTrack
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedBoundary
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks

/-! Regularity on the moving lower track of the relative family.
Both transition clocks enter the same graph embedding. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open NativeCylindricalSelectedComparison

open Floer Floer.V4 CylindricalGraphBraneAttachment NativeCylindricalGraph
  NativeCylindricalOriginalEnds NativeCylindricalReindex GraphTrace
  NativeSelectedContinuationZeroCharts Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Lower" => ℝ × (V → TrineLevel)
local notation "IL" => (ModelWithCorners.prod 𝓘(ℝ)
  (JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport.nativeVertexModel V))
local notation "FL" => ℝ × (V → Fin 3 → ℝ)
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) I)
local notation "hω" => (SmoothTwoForm.IsSymplectic.isNondegenerate
  (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic RD)))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)

/-- The original lower embedding over the moving graph, with the original
vertex carrier and the actual two-transition neck clock. -/
def jointLowerTrack (q : ℝ × Lower) : Target :=
  planarGaugeMotion W (compactClock forward T (stripParameter q.1))
    (lowerEmbedding (profile := W.outgoingProfile) G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1)) q.2)

private theorem jointLowerTrack_slice (s : ℝ) :
    (fun p ↦ jointLowerTrack G φ edge P W forward T (s,p)) =
      (lowerEmbedding G φ edge P (profile_smooth W forward T (stripParameter s))) := by
  funext p
  simp only [jointLowerTrack, lowerEmbedding_apply, planarGaugeMotion]
  rw [profile_eq_shear]

/-- All slices of the prescribed moving lower trace are the literal
Lagrangian embeddings, not an assumed moving totally real condition. -/
theorem jointLowerTrack_isLagrangian (s : ℝ) :
    (hω).IsLagrangianEmbedding IL
      (fun p ↦ jointLowerTrack G φ edge P W forward T (s,p)) := by
  rw [jointLowerTrack_slice]
  exact lowerEmbedding_isLagrangian G φ edge P _

theorem jointLowerTrack_range (s : ℝ) :
    range (fun p ↦ jointLowerTrack G φ edge P W forward T (s,p)) =
      cobordismFixedBoundaryLower (profile W forward T (stripParameter s))
        (compactSupport edge (chordFinalLower P G.vertexConstraint)) := by
  rw [jointLowerTrack_slice, lowerEmbedding_range]

/-- The actual prescribed lower track has the full geometry required by the
retained moving native-zero consumer. These are geometric identities of the
already-selected track, independent of any strip regularity. -/
theorem jointLowerTrack_hasGeometry :
    let g := jointLowerTrack G φ edge P W forward T
    ContMDiff (𝓘(ℝ).prod IL) I ∞ g ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ).prod IL) IG ∞ (boundaryTrackGraph g) ∧
      (∀ s, (hω).IsLagrangianEmbedding IL (fun p ↦ g (s,p))) ∧
      ∀ s, range (fun p ↦ g (s,p)) =
        cobordismFixedBoundaryLower (profile W forward T (stripParameter s))
          (compactSupport edge (chordFinalLower P G.vertexConstraint)) := by
  let j := lowerEmbedding (profile := W.outgoingProfile) G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1))
  have hClock : ContDiff ℝ ∞ (fun r : ℝ ↦ compactClock forward T (stripParameter r)) :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  have hg : ContMDiff (𝓘(ℝ).prod IL) I ∞ (jointLowerTrack G φ edge P W forward T) :=
    (contMDiff_planarGaugeMotion W).comp
      (((hClock).contMDiff.comp contMDiff_fst).prodMk
        (j.contMDiff.comp contMDiff_snd))
  have hEmb := movingTrackGraph_isSmoothEmbedding W
    (fun r ↦ compactClock forward T (stripParameter r))
    (hClock) j
  exact ⟨hg,hEmb,jointLowerTrack_isLagrangian G φ edge P W forward T,
    jointLowerTrack_range G φ edge P W forward T⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4) (hx : x ∈ S.region)
  (D : ContinuationData form) (hω : form.IsNondegenerate)
  (principal : Point → E → E →L[ℝ] E) (lower : Point → E → E)
  (hCoefficients : ∀ w ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
    principal w v = S.continuationPrincipalInFrame D w v ∧
      lower w v = S.continuationZerothResidualInFrame D w v)
  (hWeak : IsWeakCauchyRiemannOn 4 complexClosedStrip
    (fun z v ↦ principal (z.re,z.im) v) (fun z v ↦ -lower (z.re,z.im) v)
    (fun z ↦ S.fullBoundedValue x (z.re,z.im)))

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

include hx hCoefficients hWeak in
/-- A completed solution with a genuine moving graph below and a fixed
upper embedding is smooth up to both boundaries. -/
theorem movingRelative_physicalSmooth_closedStrip
    (g : ℝ × N₀ → M) (hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod Ic I) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s,p)))
    (j₁ : SmoothEmbedding I₁ I ∞ N₁ M) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hSides : ∀ s, S.map x (stripParameter s, chordStart) ∈ range (fun p ↦ g (s,p)) ∧
      S.map x (stripParameter s, chordFinish) ∈ range j₁)
    (hi : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
  have hLower (s : ℝ) :
      ((s : ℂ), stripMap (S.map x) (stripBoundaryPoint false (s : ℂ))) ∈
        range (boundaryTrackGraph g) := by
    have hh : S.map x (stripParameter s,chordStart) ∈ range (fun p ↦ g (s,p)) := by
      exact (hSides s).1
    obtain ⟨p,hp⟩ := hh
    refine ⟨(s,p),Prod.ext rfl ?_⟩
    rw [stripBoundaryPoint_ofReal]
    have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
    change g (s,p) = S.map x (stripParameter (1 * s),chordParameter 0)
    rw [one_mul,h₀]
    exact hp
  have hUpper (s : ℝ) :
      stripMap (S.map x) (stripBoundaryPoint true (s : ℂ)) ∈ range j₁ := by
    rw [stripBoundaryPoint_ofReal]
    have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
    change S.map x (stripParameter ((-1) * s),chordParameter 1) ∈ range j₁
    rw [h₁]
    exact (hSides ((-1) * s)).2
  intro w hw₀
  rcases w with ⟨s,t⟩
  change 0 ≤ t ∧ t ≤ 1 at hw₀
  rcases eq_or_lt_of_le hw₀.1 with h0 | h0
  · subst t
    exact continuation_completed_physicallySmooth_at_track_edge S x hx D hω
      principal lower hCoefficients hWeak g hg hEmb hLag false s hLower
  rcases eq_or_lt_of_le hw₀.2 with h1 | h1
  · subst t
    exact continuation_completed_physicallySmooth_at_fixed_edge S x hx D hω
      principal lower hCoefficients hWeak j₁ hj₁ true s hUpper
  have h : (s,t) ∈ Floer.openStrip := ⟨h0,h1⟩
  exact ((hi _ h).contMDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds h)).contMDiffWithinAt

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
