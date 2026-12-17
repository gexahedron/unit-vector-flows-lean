module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleVisits
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertUniversalFromRegion

/-!
# Universal surjectivity for the actual cylindrical Hilbert family

The initial buffered window and its single retained family discharge the
support, protected-end and regular-visit requirements of the native
universal-derivative theorem.  The remaining analytic premise is exactly
Fredholmness of the supplied native spatial linearization at the original
full strip.  No regular parameter or count is selected here.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Analysis Floer Floer.V4 GraphTrace NativeInterface.V2
  Native.Slice.Block.F3 Native.StripAnalysis UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

namespace ActualFamily

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {E : Type} [Fintype E] [DecidableEq E] {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {s : Finset E} {a : Dart E → Vec3}
  (F : ActualFamily (bufferedWindow W) edge hRef upper hUpper s a)

local notation "RD" => NativeCylindricalReindex.RemainingDart edge
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "ν" => (volume.restrict openStrip : Measure (ℝ × ℝ))

local instance : IsManifold (sphereProductModel RD) ∞ (RD → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : RD ↦ 𝓡 2) (M := fun _ : RD ↦ UnitSphere)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀ (Model (NativeCylindricalReindex.RemainingDart edge)) ∞
    N₀ (Target (NativeCylindricalReindex.RemainingDart edge))}
  {j₁ : SmoothEmbedding I₁ (Model (NativeCylindricalReindex.RemainingDart edge)) ∞
    N₁ (Target (NativeCylindricalReindex.RemainingDart edge))}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (NativeCylindricalReindex.RemainingDart edge → EuclideanSpace ℝ (Fin 2)))}
  {P' : Set ((UnitSphere × UnitSphere) ×
    (NativeCylindricalReindex.RemainingDart edge → UnitSphere))}
  {rest : Set (NativeCylindricalReindex.RemainingDart edge → UnitSphere)}
  {b : HilbertParameters}
  {input output : HamiltonianChord (F.data b)
    (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
    (cobordismFixedBoundaryUpper hR rest)}
  (u : Strip (F.data b) input output)
  {frame : CobordismFixedBoundaryAmbientFrame
    (cobordismFixedBoundary_fullAmbientInclusion
      (NativeCylindricalReindex.RemainingDart edge)) u.map}
  {tube : CobordismFixedBoundaryCompactTube
    (cobordismFixedBoundary_fullAmbientInclusion
      (NativeCylindricalReindex.RemainingDart edge)) j₀ j₁ u.map frame.matrix}
  (C : CobordismFixedBoundarySpatialSectionData (F.data b) tube δ planes)

/-- At any member of the one initially selected actual family, the full
native universal derivative is surjective as soon as the original
spatial linearization is Fredholm.  Both end-graph protection and an
active regular visit follow from the actual incoming geometry. -/
theorem universal_surjective_of_fredholm
    (hFred : C.linearization.IsFredholm)
    (hEnds :
      ((input.val chordStart).1.1.im = 0 ∧
        (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) ∨
      ((output.val chordStart).1.1.im = 0 ∧
        (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)) :
    ∃ (P₀ : HilbertParameters → StripLp (E := Fibre) 4)
      (L : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      P₀ b = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L b ∧
      (∀ c, P₀ c =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (frame.frame (stripParameter z.1, chordParameter z.2)).symm
          (stripResidual (F.data c) u.map z)) ∧
      Surjective (C.linearization.coprod L) := by
  have hZero := hamiltonian_zero F b
  have hH : 0 < 8 * R * horizontalTraceRotation.im :=
    mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hu := cobordismFixedBoundary_crossFibre_nonstationary hR
    (bufferedWindow W).incomingProfile P' rest (F.data b) hZero u (by
      intro h
      have he := congrArg Complex.im h
      rcases hEnds with ⟨hx, hy⟩ | ⟨hy, hx⟩ <;> rw [hx, hy] at he <;> linarith)
  apply exists_cobordismFixedBoundary_hilbertUniversalSurjective_of_activeRegion u C
    (nondegenerate RD) hZero
    (NativeCylindricalOriginalEnds.actualSharedData edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im))
    F.normalize F.ambientOpen_isOpen F.normalize_smooth F.inclusion_mem
    F.normalize_inclusion F.baseCoefficient F.base_valid F.base_eq
    F.support F.cutoff F.cutoff_smooth F.radius_pos F.data b
    (fun c ↦ (F.sameHamiltonian c).trans (F.sameHamiltonian b).symm)
    F.jointSmooth F.coefficient rfl
    (freeRegion_closure_isCompact RD (bufferedWindow W)) F.cutoff_active F.cutoff_support
    (fun c q hq ↦ F.frozen c q (Or.inr hq)) _ hFred hu
    (crossIncoming_free_visit W RD (bufferedWindow W).incomingProfile P' rest
      (F.data b) u hZero hEnds)
  intro out t
  cases out
  · exact incoming_chord_protected F b P' rest input t
  · exact incoming_chord_protected F b P' rest output t

end ActualFamily

end JainFirst.Pairwise.NativeCylindricalAdmissible
