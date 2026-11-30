module

public import JainFirst.NativeInterface.Ends
public import JainFirst.Native.SliceStationaryStrips
public import JainFirst.GluingSpliceSpectral
public import JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.SphereProduct
import all JainFirst.Native.SliceCornerChords
import all JainFirst.Floer.Strip
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual vertex-block chord ends

The endpoint planes are the kernels of the actual manifold derivatives of the
great-circle equations and the vertex sum. The zero Hamiltonian has identity flow,
and the four corners give nondegenerate pair data in the frozen interface. The
asymptotic operator on the tangent space at each corner has a positive lower bound.

All derivatives of the chart difference of a stationary strip vanish. This verifies
the frozen all-orders decay predicate in that sector only. Decay for nonstationary
strips, intrinsic Sobolev charts, and Fredholmness of their derivatives are separate
obligations; none is a premise hidden in these endpoint results.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

/-- The lower endpoint plane, using the actual great-circle defining derivative. -/
def lowerTangent (t : ℝ) (p : Fin 3 → UnitSphere) :
    Submodule ℝ (TangentSpace (sphereProductModel (Fin 3)) p) :=
  (mvfderiv vertexModel (normalEquations t) p).ker

/-- The upper endpoint plane, using the actual vertex-sum defining derivative. -/
def upperTangent (p : Fin 3 → UnitSphere) :
    Submodule ℝ (TangentSpace (sphereProductModel (Fin 3)) p) :=
  (mvfderiv vertexModel vertexSum p).ker

/-- The lower plane agrees with the explicit linearization already used by SLICE2. -/
theorem lowerTangent_eq (t : ℝ) (p : Fin 3 → UnitSphere) :
    lowerTangent t p = (torusDifferential t p).ker :=
  congrArg LinearMap.ker (mvfderiv_normalEquations t p)

/-- The upper plane agrees with the explicit linearization already used by SLICE2. -/
theorem upperTangent_eq (p : Fin 3 → UnitSphere) :
    upperTangent p = (vertexDifferential p).ker :=
  congrArg LinearMap.ker (mvfderiv_vertexSum p)

/-- The frozen Hamiltonian-flow condition is satisfied by the actual identity flow. -/
theorem identity_hamiltonianFlow :
    NativeInterface.HamiltonianFlow stripData (fun _ p ↦ p) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  intro s _ p
  rw [mfderiv_const]
  simp only [stripData_hamiltonian, SmoothTwoForm.hamiltonianVectorField_const]
  rfl

/-- P0 nondegeneracy for the vertex-block data, with its defining-map tangent planes. -/
theorem nondegeneratePair {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3) :
    NativeInterface.NondegeneratePair stripData
      (L₀ := vertexTorus t) (L₁ := trine) (lowerTangent t) upperTangent
      (fun _ p ↦ p) := by
  apply NativeInterface.nondegeneratePair_zero stripData stripData_hamiltonian
    (lowerTangent t) upperTangent
  intro p hp hq
  exact vertex_mvfderiv_isCompl ht0 ht p ⟨hp, hq⟩

/-- There is no common infinitesimal endpoint direction at any of the four corners. -/
theorem corner_tangent_inf_eq_bot {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) : lowerTangent t p.val ⊓ upperTangent p.val = ⊥ :=
  (vertex_mvfderiv_isCompl ht0 ht p.val p.property).disjoint.eq_bot

/-- Both endpoint planes have real dimension three at every block corner. -/
theorem corner_tangent_finrank {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    finrank ℝ (lowerTangent t p.val) = 3 ∧ finrank ℝ (upperTangent p.val) = 3 := by
  have hd : finrank ℝ (TangentSpace vertexModel p.val) = 6 := by
    simp [vertexModel, sphereProductModel, Module.finrank_pi_fintype]
  have hsum := Submodule.finrank_add_eq_of_isCompl
    (vertex_mvfderiv_isCompl ht0 ht p.val p.property)
  have hl := LinearMap.finrank_range_add_finrank_ker
    (mvfderiv vertexModel (normalEquations t) p.val).toLinearMap
  have hu := LinearMap.finrank_range_add_finrank_ker
    (mvfderiv vertexModel vertexSum p.val).toLinearMap
  have hrl := (mvfderiv vertexModel (normalEquations t) p.val).range.finrank_le
  have hru := (mvfderiv vertexModel vertexSum p.val).range.finrank_le
  change finrank ℝ (lowerTangent t p.val) + finrank ℝ (upperTangent p.val) = _ at hsum
  change _ + finrank ℝ (lowerTangent t p.val) = _ at hl
  change _ + finrank ℝ (upperTangent p.val) = _ at hu
  simp only [finrank_fin_fun, Fintype.card_fin, finrank_euclideanSpace] at hrl hru
  rw [hd] at hl hu hsum
  constructor <;> omega

/-- The clean-end correction space is zero dimensional in the transverse block. -/
theorem corner_clean_finrank {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) : finrank ℝ ↥(lowerTangent t p.val ⊓ upperTangent p.val) = 0 := by
  rw [corner_tangent_inf_eq_bot ht0 ht p]
  exact finrank_bot ℝ _

/-- The six-dimensional real vector space used by the actual corner chart. -/
abbrev CornerCoordinates := Fin 3 → EuclideanSpace ℝ (Fin 2)

private theorem exists_cornerFrame {t : ℝ} (p : Corner t) :
    ∃ e : TangentSpace vertexModel p.val ≃L[ℝ] CornerCoordinates,
      e.toContinuousLinearMap = mvfderiv vertexModel (extChartAt vertexModel p.val) p.val := by
  obtain ⟨e, he⟩ := isInvertible_mfderiv_extChartAt
    (I := vertexModel) (mem_extChartAt_source p.val)
  refine ⟨e.trans (NormedSpace.fromTangentSpace _), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change NormedSpace.fromTangentSpace _ (e v) = _
  rw [show e v = mfderiv vertexModel 𝓘(ℝ, CornerCoordinates)
    (extChartAt vertexModel p.val) p.val v from DFunLike.congr_fun he v]
  rfl

/-- The actual derivative of the preferred extended chart at the corner. -/
def cornerFrame {t : ℝ} (p : Corner t) :
    TangentSpace vertexModel p.val ≃L[ℝ] CornerCoordinates :=
  Classical.choose (exists_cornerFrame p)

/-- The corner frame is the displayed chart derivative, rather than an arbitrary norm. -/
theorem cornerFrame_eq {t : ℝ} (p : Corner t) :
    (cornerFrame p).toContinuousLinearMap =
      mvfderiv vertexModel (extChartAt vertexModel p.val) p.val :=
  Classical.choose_spec (exists_cornerFrame p)

/-- The lower endpoint plane in the actual corner chart. -/
def lowerCornerPlane {t : ℝ} (p : Corner t) : Submodule ℝ CornerCoordinates :=
  (lowerTangent t p.val).map (cornerFrame p).toLinearMap

/-- The upper endpoint plane in the same corner chart. -/
def upperCornerPlane {t : ℝ} (p : Corner t) : Submodule ℝ CornerCoordinates :=
  (upperTangent p.val).map (cornerFrame p).toLinearMap

/-- Both endpoint planes remain complementary in the actual corner chart. -/
theorem corner_planes_isCompl {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) : IsCompl (lowerCornerPlane p) (upperCornerPlane p) :=
  Submodule.isCompl_map (cornerFrame p).toLinearEquiv
    (vertex_mvfderiv_isCompl ht0 ht p.val p.property)

/-- The actual limiting complex structure, transported by the corner chart derivative. -/
def cornerStructure {t : ℝ} (p : Corner t) :
    AlmostComplexStructure CornerCoordinates where
  toLinearMap := (cornerFrame p).toLinearMap.comp
    (((potentialProductStructure (Fin 3)).almostComplexStructureAt p.val).toLinearMap.comp
      (cornerFrame p).symm.toLinearMap)
  square_neg := by
    apply LinearMap.ext
    intro v
    change cornerFrame p
      ((potentialProductStructure (Fin 3)).almostComplexStructureAt p.val
        ((cornerFrame p).symm (cornerFrame p
          ((potentialProductStructure (Fin 3)).almostComplexStructureAt p.val
            ((cornerFrame p).symm v))))) = -v
    simp only [ContinuousLinearEquiv.symm_apply_apply, AlmostComplexStructure.apply_apply,
      map_neg, ContinuousLinearEquiv.apply_symm_apply]

/-- The asymptotic chord operator has a positive spectral lower bound at each corner,
in the actual corner chart norm. No isometric trivialization is assumed. -/
theorem exists_corner_spectralGap {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) :
    ∃ gap > 0, ∀ v : ℝ → CornerCoordinates,
      ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ lowerCornerPlane p → v 1 ∈ upperCornerPlane p →
      gap ^ 2 * (∫ r in Icc (0 : ℝ) 1, ‖v r‖ ^ 2) ≤
        ∫ r in Icc (0 : ℝ) 1,
          ‖Floer.asymptoticOperator (fun _ ↦ cornerStructure p) (fun _ ↦ 0) v r‖ ^ 2 := by
  apply StripGluing.exists_chord_spectralGap continuous_const continuous_const
  apply (StripGluing.transverseChordPlanes_iff_disjoint_map continuous_const
    (lowerCornerPlane p) (upperCornerPlane p)).2
  simpa [show (1 : Module.End ℝ CornerCoordinates) = LinearMap.id from rfl] using
    (corner_planes_isCompl ht0 ht p).disjoint

/-- Every stationary strip satisfies the literal frozen all-orders decay predicate
at every rate, since its chart difference is identically zero. -/
theorem stationary_exponentialChordAsymptotics {t : ℝ} {input output : Chord t}
    (u : Strip stripData input output) (hu : ¬u.Nonstationary) (rate : ℝ) :
    NativeInterface.ExponentialChordAsymptotics stripData u rate := by
  have hm := stationary_strip_map u hu
  have he := stationary_strip_endpoints u hu
  subst input
  have hc (r : ChordInterval) : output.val r = output.val chordStart := by
    have h := (cornerChordEquiv t).apply_symm_apply output
    exact congrArg (fun x : Chord t ↦ x.val r) h.symm
  have hmap (z : ℝ × ℝ) : stripMap u.map z = output.val chordStart := by
    rw [hm]
    rfl
  intro out x₀ K _ _ hK k
  refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
  intro s r hr _
  refine ⟨?_, ?_⟩
  · simpa only [hmap, hc, ite_self] using hK r hr
  have hzero :
      (fun z : ℝ × ℝ ↦ extChartAt (sphereProductModel (Fin 3)) x₀
        (stripMap u.map z) - extChartAt (sphereProductModel (Fin 3)) x₀
          ((if out then output else output).val (chordParameter z.2))) = 0 := by
    funext z
    simp only [hmap, ite_self, hc, sub_self, Pi.zero_apply]
  rw [hzero, iteratedFDerivWithin_zero]
  simp

end JainFirst.Native.Slice.Block
