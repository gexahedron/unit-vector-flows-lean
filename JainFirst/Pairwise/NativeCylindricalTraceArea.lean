module

public import JainFirst.Pairwise.NativeCylindricalTraceAtlas
public import JainFirst.Pairwise.NativeCylindricalTraceRelativeHomology
public import JainFirst.Native.BlockC2RelativeNaturality
public import JainFirst.DiscAreaClass
import all JainFirst.Native.BlockC2RelativeNaturality

/-!
# Actual relative symplectic area of the cylindrical trace

The proved smooth proper embedding defines the integration pairing of
the native ambient symplectic form on integral relative homology. Its
restriction to the literal incoming torus is the integration pairing of
that same form there. Thus every actual smooth disc class and its area
come from an incoming relative class. The geometric Maslov character and
the numerical hemisphere normalization are not postulated here.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti CategoryTheory
open scoped ContinuousMap ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false

local notation "M" => (ℂ × (UnitSphere × UnitSphere))
local notation "Iₘ" => ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iᵥ" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Iₜ" => ModelWithCorners.prod (𝓡 1) (𝓡 1)
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ

/-- Choose the already constructed atlas on the exact cylindrical carrier. -/
abbrev cylindricalTraceSmoothAtlas {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  (cylindricalTrace_isProperLagrangian hR (by linarith)).choose

theorem cylindricalTraceSmoothAtlas_isManifold {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    letI := cylindricalTraceSmoothAtlas hR hsmall
    IsManifold Iᵥ ∞ (cylindricalTrace hR) :=
  (cylindricalTrace_isProperLagrangian hR (by linarith)).choose_spec.1

theorem cylindricalTraceSmoothAtlas_isLagrangian {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    letI := cylindricalTraceSmoothAtlas hR hsmall
    nativeLiftedCollarNondegenerate.IsLagrangianEmbedding Iᵥ
      (Subtype.val : cylindricalTrace hR → M) :=
  (cylindricalTrace_isProperLagrangian hR (by linarith)).choose_spec.2.1

/-- The native product form used by both relative pairs is symplectic. -/
theorem cylindricalTraceAmbientForm_isSymplectic : nativeLiftedCollarForm.IsSymplectic :=
  (SymplecticForm.isSymplectic_constSmooth stdComplexSymplecticForm).prod
    isSymplectic_sphereProduct

theorem cylindricalTraceAmbientForm_closed : mextDeriv nativeLiftedCollarForm.val = 0 :=
  (SmoothForm.isClosed_def _).mp cylindricalTraceAmbientForm_isSymplectic.isClosed

/-- The torus embedding is smooth in its original two circle coordinates. -/
theorem contMDiff_traceIncomingCylindricalTorusAmbient {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    ContMDiff Iₜ Iₘ ∞ (traceIncomingCylindricalTorusAmbient hR hsmall hq) := by
  change ContMDiff Iₜ Iₘ ∞ (fun p : Circle × Circle ↦
    (horizontalPlanarArc R (-1) horizontalTraceRotation q,
      nativeCircleBundle (surgeryEquator p.1, p.2)))
  exact contMDiff_const.prodMk (contMDiff_nativeCircleBundle.comp
    ((surgeryEquator_isSmoothEmbedding.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

section Area

variable {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8)

include hsmall

theorem contMDiff_cylindricalTrace_inclusion :
    letI := cylindricalTraceSmoothAtlas hR hsmall
    ContMDiff Iᵥ Iₘ ∞ (Subtype.val : cylindricalTrace hR → M) := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  exact (cylindricalTraceSmoothAtlas_isLagrangian hR hsmall).isSmoothEmbedding.contMDiff

theorem cylindricalTrace_pullback_zero :
    letI := cylindricalTraceSmoothAtlas hR hsmall
    mpullback Iᵥ Iₘ (Subtype.val : cylindricalTrace hR → M) nativeLiftedCollarForm.val = 0 := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  exact JainFirst.mpullback_eq_zero_of_isLagrangianEmbedding nativeLiftedCollarNondegenerate
    (cylindricalTraceSmoothAtlas_isLagrangian hR hsmall)

/-- Integration of the actual ambient form on the actual complete relative pair. -/
def cylindricalTraceRelativeArea :
    (cylindricalTracePair hR).singularHomology Zₘ 2 ⟶ Rₘ := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  let := cylindricalTraceSmoothAtlas_isManifold hR hsmall
  let := (isClosed_cylindricalTrace hR (by linarith)).sigmaCompactSpace
  exact JainFirst.relativeArea (contMDiff_cylindricalTrace_inclusion hR hsmall) IsEmbedding.subtypeVal
    nativeLiftedCollarForm cylindricalTraceAmbientForm_closed (cylindricalTrace_pullback_zero hR hsmall)

/-- The incoming torus is smooth as a map into the chosen actual trace atlas. -/
theorem contMDiff_traceIncomingCylindricalTorusMap {q : ℝ} (hq : 5 * R < q) :
    letI := cylindricalTraceSmoothAtlas hR hsmall
    ContMDiff Iₜ Iᵥ ∞ (traceIncomingCylindricalTorusMap hR hsmall hq) := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  exact ((cylindricalTraceSmoothAtlas_isLagrangian hR hsmall).isSmoothEmbedding.contMDiff_iff_comp).mpr
    (contMDiff_traceIncomingCylindricalTorusAmbient hR hsmall hq)

theorem cylindricalTraceIncomingTorus_pullback_zero {q : ℝ} (hq : 5 * R < q) :
    mpullback Iₜ Iₘ (traceIncomingCylindricalTorusAmbient hR hsmall hq)
      nativeLiftedCollarForm.val = 0 := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  change mpullback Iₜ Iₘ ((Subtype.val : cylindricalTrace hR → M) ∘
    traceIncomingCylindricalTorusMap hR hsmall hq) nativeLiftedCollarForm.val = 0
  rw [mpullback_comp
    ((contMDiff_traceIncomingCylindricalTorusMap hR hsmall hq).mdifferentiable (by simp))
    ((contMDiff_cylindricalTrace_inclusion hR hsmall).mdifferentiable (by simp)),
    cylindricalTrace_pullback_zero, mpullback_zero]

/-- Integration on the incoming torus pair, using the same actual product form. -/
def cylindricalTraceIncomingRelativeArea {q : ℝ} (hq : 5 * R < q) :
    (cylindricalTraceIncomingPair hR hsmall hq).singularHomology Zₘ 2 ⟶ Rₘ :=
  JainFirst.relativeArea (contMDiff_traceIncomingCylindricalTorusAmbient hR hsmall hq)
    (traceIncomingCylindricalTorusAmbient_isEmbedding hR hsmall hq)
    nativeLiftedCollarForm cylindricalTraceAmbientForm_closed
    (cylindricalTraceIncomingTorus_pullback_zero hR hsmall hq)

/-- The restriction of the trace's geometric area character is the geometric
area character of its literal incoming torus. No supplied character is used. -/
theorem cylindricalTraceRelativeArea_incoming {q : ℝ} (hq : 5 * R < q) :
    TopPair.singularHomologyMap (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 ≫
        cylindricalTraceRelativeArea hR hsmall =
      cylindricalTraceIncomingRelativeArea hR hsmall hq := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  let := cylindricalTraceSmoothAtlas_isManifold hR hsmall
  let := (isClosed_cylindricalTrace hR (by linarith)).sigmaCompactSpace
  exact Native.Slice.Block.relativeArea_naturality
    (contMDiff_traceIncomingCylindricalTorusAmbient hR hsmall hq)
    (traceIncomingCylindricalTorusAmbient_isEmbedding hR hsmall hq)
    (contMDiff_cylindricalTrace_inclusion hR hsmall) IsEmbedding.subtypeVal contMDiff_id
    (contMDiff_traceIncomingCylindricalTorusMap hR hsmall hq) rfl
    nativeLiftedCollarForm cylindricalTraceAmbientForm_closed
    (cylindricalTraceIncomingTorus_pullback_zero hR hsmall hq)
    nativeLiftedCollarForm cylindricalTraceAmbientForm_closed
    (cylindricalTrace_pullback_zero hR hsmall) (mpullback_id _)

/-- The integral area of an actual smooth disc is the constructed relative pairing. -/
theorem cylindricalTraceDisc_area_eq (u : Floer.Disc Iₘ (cylindricalTrace hR)) :
    u.area nativeLiftedCollarForm = cylindricalTraceRelativeArea hR hsmall u.relClass := by
  let := cylindricalTraceSmoothAtlas hR hsmall
  let := cylindricalTraceSmoothAtlas_isManifold hR hsmall
  let := (isClosed_cylindricalTrace hR (by linarith)).sigmaCompactSpace
  exact DiscAreaComparison.area_eq_relativeArea_of_isLagrangianEmbedding nativeLiftedCollarForm
    cylindricalTraceAmbientForm_isSymplectic
    (cylindricalTraceSmoothAtlas_isLagrangian hR hsmall) u

/-- Every actual trace disc class has an incoming relative representative
with exactly the same geometric symplectic area. -/
theorem cylindricalTraceDisc_exists_incoming_class {q : ℝ} (hq : 5 * R < q)
    (u : Floer.Disc Iₘ (cylindricalTrace hR)) :
    ∃ a : ↥((cylindricalTraceIncomingPair hR hsmall hq).singularHomology Zₘ 2),
      TopPair.singularHomologyMap (cylindricalTraceIncomingPairMap hR hsmall hq) Zₘ 2 a = u.relClass ∧
        u.area nativeLiftedCollarForm = cylindricalTraceIncomingRelativeArea hR hsmall hq a := by
  obtain ⟨a, ha⟩ := cylindricalTraceIncomingPairMap_homologyTwo_surjective hR hsmall hq u.relClass
  refine ⟨a, ha, ?_⟩
  rw [cylindricalTraceDisc_area_eq hR hsmall, ← ha, ← ModuleCat.comp_apply,
    cylindricalTraceRelativeArea_incoming]

end Area

end JainFirst.Pairwise.GraphTrace
