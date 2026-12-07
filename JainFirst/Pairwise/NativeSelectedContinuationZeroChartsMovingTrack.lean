module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsTrackAdapted
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents

/-! The two physical traces of the selected moving continuation really are
the totally real graphs used by the adapted chart. The lower graph is lifted
by the literal prescribed shear at the real strip position. -/

@[expose] public noncomputable section

open Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 NativeCylindricalSelectedComparison
  CylindricalGraphBraneAttachment NativeCylindricalGraph NativeCylindricalReindex
  GraphTrace Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Ic" => 𝓘(ℝ, ℂ)
local notation "Ir" => 𝓘(ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

private def realAxisEmbedding : SmoothEmbedding Ir Ic ∞ ℝ ℂ :=
  SmoothEmbedding.ofIsSmoothEmbedding Complex.ofRealCLM
    (Complex.ofRealCLM.isSmoothEmbedding_of_injective Complex.ofReal_injective)

variable {D : Type} [Fintype D]
local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod Ic (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "IG" => (ModelWithCorners.prod Ic I)

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The given physical shear, applied at a smooth source clock, is still a
diffeomorphism on the graph target. The original source component is fixed. -/
def movingTrackGraphShear (clock : ℝ → ℝ) (hclock : ContDiff ℝ ∞ clock) :
    (ℂ × M) ≃ₘ^∞⟮IG, IG⟯ (ℂ × M) where
  toFun := fun q ↦ (q.1, planarGaugeMotion W (clock q.1.re) q.2)
  invFun := fun q ↦ (q.1, planarGaugeMotion W (-clock q.1.re) q.2)
  left_inv q := by
    change (q.1, planarGaugeMotion W (-clock q.1.re)
      (planarGaugeMotion W (clock q.1.re) q.2)) = q
    rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
  right_inv q := by
    change (q.1, planarGaugeMotion W (clock q.1.re)
      (planarGaugeMotion W (-clock q.1.re) q.2)) = q
    rw [planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]
  contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_planarGaugeMotion W).comp
    (((hclock.comp Complex.reCLM.contDiff).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
  contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_planarGaugeMotion W).comp
    ((((hclock.comp Complex.reCLM.contDiff).neg).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

variable {F HN N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace HN] {IN : ModelWithCorners ℝ F HN} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]

/-- The actual moving track graph is the image of the product real boundary
under the true position-dependent planar shear. -/
theorem movingTrackGraph_isSmoothEmbedding
    (clock : ℝ → ℝ) (hclock : ContDiff ℝ ∞ clock) (j : SmoothEmbedding IN I ∞ N M) :
    Manifold.IsSmoothEmbedding (ModelWithCorners.prod Ir IN) IG ∞
      (boundaryTrackGraph fun q : ℝ × N ↦ planarGaugeMotion W (clock q.1) (j q.2)) := by
  let d := movingTrackGraphShear (D := D) W clock hclock
  have he : boundaryTrackGraph (fun q : ℝ × N ↦ planarGaugeMotion W (clock q.1) (j q.2)) =
      d ∘ (realAxisEmbedding.prodMap j) := by
    funext q
    rw [Function.comp_apply, SmoothEmbedding.prodMap_apply]
    have hAxis : realAxisEmbedding q.1 = (q.1 : ℂ) := by
      simp only [realAxisEmbedding, SmoothEmbedding.ofIsSmoothEmbedding_apply, Complex.ofRealCLM_apply]
    rw [hAxis]
    change ((q.1 : ℂ), planarGaugeMotion W (clock q.1) (j q.2)) =
      ((q.1 : ℂ), planarGaugeMotion W (clock (q.1 : ℂ).re) (j q.2))
    rw [Complex.ofReal_re]
  rw [he]
  exact d.isSmoothEmbedding_comp (by simp) (realAxisEmbedding.prodMap j).isSmoothEmbedding

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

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

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The original lower embedding over the moving graph, with the original
vertex carrier and the already fixed horizontal endpoint clock. -/
def physicalLowerContinuationTrack (q : ℝ × Lower) : Target :=
  planarGaugeMotion W (movingBoundaryClock forward (stripParameter q.1))
    (lowerEmbedding (profile := W.outgoingProfile) G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1)) q.2)

private theorem physicalLowerContinuationTrack_slice (s : ℝ) :
    (fun p ↦ physicalLowerContinuationTrack G φ edge P W forward (s,p)) =
      (lowerEmbedding G φ edge P (contDiff_movingProfile_at_boundary W forward (stripParameter s))) := by
  funext p
  simp only [physicalLowerContinuationTrack, lowerEmbedding_apply, planarGaugeMotion]
  rw [movingProfile_eq_shear]

/-- All slices of the prescribed moving lower trace are the literal
Lagrangian embeddings, not an assumed moving totally real condition. -/
theorem physicalLowerContinuationTrack_isLagrangian (s : ℝ) :
    (hω).IsLagrangianEmbedding IL
      (fun p ↦ physicalLowerContinuationTrack G φ edge P W forward (s,p)) := by
  rw [physicalLowerContinuationTrack_slice]
  exact lowerEmbedding_isLagrangian G φ edge P _

theorem physicalLowerContinuationTrack_range (s : ℝ) :
    range (fun p ↦ physicalLowerContinuationTrack G φ edge P W forward (s,p)) =
      cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s))
        (compactSupport edge (chordFinalLower P G.vertexConstraint)) := by
  rw [physicalLowerContinuationTrack_slice, lowerEmbedding_range]

/-- The actual prescribed lower track has the full geometry required by the
retained moving native-zero consumer. These are geometric identities of the
already-selected track, independent of any strip regularity. -/
theorem physicalLowerContinuationTrack_hasGeometry :
    let g := physicalLowerContinuationTrack G φ edge P W forward
    ContMDiff (𝓘(ℝ).prod IL) I ∞ g ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ).prod IL) IG ∞ (boundaryTrackGraph g) ∧
      (∀ s, (hω).IsLagrangianEmbedding IL (fun p ↦ g (s,p))) ∧
      ∀ s, range (fun p ↦ g (s,p)) =
        cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s))
          (compactSupport edge (chordFinalLower P G.vertexConstraint)) := by
  let j := lowerEmbedding (profile := W.outgoingProfile) G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1))
  have hg : ContMDiff (𝓘(ℝ).prod IL) I ∞ (physicalLowerContinuationTrack G φ edge P W forward) :=
    (contMDiff_planarGaugeMotion W).comp
      (((contDiff_movingBoundaryClock_stripParameter forward).contMDiff.comp contMDiff_fst).prodMk
        (j.contMDiff.comp contMDiff_snd))
  have hEmb := movingTrackGraph_isSmoothEmbedding W
    (fun r ↦ movingBoundaryClock forward (stripParameter r))
    (contDiff_movingBoundaryClock_stripParameter forward) j
  exact ⟨hg,hEmb,physicalLowerContinuationTrack_isLagrangian G φ edge P W forward,
    physicalLowerContinuationTrack_range G φ edge P W forward⟩

/-- The adapted chart for the actual prescribed moving lower boundary. -/
theorem exists_physicalLowerContinuation_adaptedChart
    (D' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD))
    (s : ℝ) (y : Target)
    (hy : y ∈ cobordismFixedBoundaryLower (movingProfile W forward (stripParameter s))
      (compactSupport edge (chordFinalLower P G.vertexConstraint))) :
    ∃ ψ : PartialDiffeomorph IG 𝓘(ℝ, (ℝ × FL) × (ℝ × FL))
        (ℂ × Target) ((ℝ × FL) × (ℝ × FL)) ∞,
      ((s : ℂ), y) ∈ ψ.source ∧ IsAdaptedChart (boundaryTrackComplex D' false)
        (range (boundaryTrackGraph (physicalLowerContinuationTrack G φ edge P W forward)))
        ψ.toOpenPartialHomeomorph := by
  let j := lowerEmbedding (profile := W.outgoingProfile) G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1))
  let g := physicalLowerContinuationTrack G φ edge P W forward
  have hg : ContMDiff (𝓘(ℝ).prod IL) I ∞ g :=
    (contMDiff_planarGaugeMotion W).comp
      (((contDiff_movingBoundaryClock_stripParameter forward).contMDiff.comp contMDiff_fst).prodMk
        (j.contMDiff.comp contMDiff_snd))
  have hEmb := movingTrackGraph_isSmoothEmbedding W
    (fun r ↦ movingBoundaryClock forward (stripParameter r))
    (contDiff_movingBoundaryClock_stripParameter forward) j
  have hLag := physicalLowerContinuationTrack_isLagrangian G φ edge P W forward
  have hy' : y ∈ range (fun p ↦ g (s,p)) := by
    rw [physicalLowerContinuationTrack_range]
    exact hy
  obtain ⟨p, hp⟩ := hy'
  have hdim := (hLag s).isLagrangianMap.two_mul_finrank
    ((hLag s).isImmersion.mfderiv_injective (by simp) p)
  exact exists_boundaryTrack_adaptedChart D' false hω g hg hEmb hLag hdim _ ⟨(s,p), Prod.ext rfl hp⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
