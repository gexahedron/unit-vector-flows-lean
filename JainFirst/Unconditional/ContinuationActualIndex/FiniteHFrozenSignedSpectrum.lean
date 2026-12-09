module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenNormalizedTrace
public import JainFirst.Unconditional.ContinuationActualIndex.StationaryGapReadback
public import JainFirst.Unconditional.ContinuationActualIndex.MovingStationarySpecSmooth
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The two literal frozen finite-H boundary conditions read the original
stationary signed ODE tests at their independently retained gaps. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 ContinuationRemovable JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  NativeInterface NativeInterface.V2 StripGluing Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "Width" => Icc (0 : ℝ) 1
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- No choice of new end frame, new gap, or zero-shift transversality. -/
theorem finiteH_frozenNormalizedEnds_signedTests
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (τ : C(Square, ℝ)) (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀) (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁)
    (lo hi : BraneData I Target)
    (hLo : ∀ d, (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordStart))) = lo)
    (hHi : ∀ d, (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
      (planarGaugeDiffeomorph (D := D) W (τ (face d,chordFinish))) = hi)
    (A : StripData ωE) (g : Bool → Chord A lo.support hi.support)
    (hChord : ∀ d t, u (face d,t) = (g d).val t)
    (gap : Bool → ℝ) {δ : ℝ} (hWeight : ∀ d, AdmissibleWeight δ (gap d))
    (hSpectrum : ∀ d, EndSpectralRealization A lo hi (fun _ x ↦ x) (g d) (gap d)) :
    let E (d : Bool) : Fibre ≃L[ℝ] TangentSpace I (u (face d,chordStart)) :=
      ((F.frame (face d,chordStart)).trans ((planarGaugeDiffeomorph (D := D) W
        (τ (face d,chordStart))).mfderivToContinuousLinearEquiv
          (by simp) (v (face d,chordStart))) : Fibre ≃L[ℝ] Fibre)
    let x (d : Bool) := u (face d,chordStart)
    let κ (d : Bool) := compactClock forward T (face d)
    let gain (d : Bool) := κ d *
      selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    let Q (d b : Bool) : Submodule ℝ Fibre := if b = true then
      (mfderiv I₁ I j₁ (hv₁ (face d)).choose).range.comap
        (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
      else (mfderiv I₀ I j₀ (hv₀ (face d)).choose).range.comap
        (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
    let Jspec (d : Bool) (t : ℝ) : AlmostComplexStructure Fibre :=
      ((ContinuationData.ofStripData A).targetStructure (0,t) (x d)).transport
        (E d).symm.toLinearEquiv
    (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width) ∧
    0 ≤ δ ∧ (∀ d, δ < gap d) ∧
    (let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
      ∀ d a, |a| < gap d → TransverseChordPlanes (shiftGenerator (Jspec d) a)
        (continuationIndexNormalizedEndPlanes Q gain d false)
        (continuationIndexNormalizedEndPlanes Q gain d true)) := by
  intro E x κ gain Q Jspec
  have hEnd (d : Bool) (t : ChordInterval) : u (face d,t) = x d := by
    have h := (hSpectrum d).1 (t : ℝ) t.property
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at h
    exact (hChord d t).trans (h.trans (hChord d chordStart).symm)
  have hNorm := finiteH_frozenNormalizedPlanes_tangentAt W forward T τ hτ u v hvRead F hRot hEnd
    j₀ j₁ hv₀ hv₁ lo hi hLo hHi
  have hSmooth (d : Bool) :
      ContDiff ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) := by
    let ψ := extChartPartialDiffeomorph I ∞ (x d)
    have hψ : x d ∈ ψ.source :=
      (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
    exact stationaryEndFixedFrame_spec_contDiff A (x d) (E d) ψ hψ
  refine ⟨fun d ↦ (hSmooth d).contDiffOn,(hWeight false).1.le,fun d ↦ (hWeight d).2,?_⟩
  dsimp only
  let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  intro d a ha
  let e : Fibre ≃L[ℝ] TangentSpace I ((g d).val chordStart) := E d
  let L (t : ℝ) : Fibre ≃L[ℝ] TangentSpace I ((g d).val (chordParameter t)) := E d
  have hL (t : ℝ) (_ht : t ∈ Width) (w : Fibre) : L t w =
      tangentSpaceCast I ((g d).val chordStart) ((g d).val (chordParameter t)) (e w) := rfl
  have hg (t : ℝ) (ht : t ∈ Width) : (g d).val (chordParameter t) = x d :=
    ((hSpectrum d).1 t ht).trans (hChord d chordStart).symm
  have hJ (t : ℝ) (ht : t ∈ Width) (w : Fibre) : L t (Jspec d t w) =
      A.complexStructure.tangentEndomorphism (t,(g d).val (chordParameter t)) (L t w) := by
    change E d (Jspec d t w) =
      (A.complexStructure.tangentEndomorphism (t,(g d).val (chordParameter t)) (E d w) : Fibre)
    rw [show Jspec d t w = (E d).symm
      (((ContinuationData.ofStripData A).targetStructure (0,t) (x d)) (E d w)) from rfl,
      (E d).apply_symm_apply, ContinuationData.targetStructure_apply]
    simpa only [ContinuationData.ofStripData, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp, ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using
      (congrArg (fun y : Target ↦ (A.complexStructure.tangentEndomorphism (t,y) (E d w) : Fibre))
        (hg t ht).symm)
  have hP₀ (w : Fibre) (hw : w ∈ continuationIndexNormalizedEndPlanes Q gain d false) :
      lo.TangentAt ((g d).val (chordParameter 0)) (L 0 w) := by
    change lo.TangentAt ((g d).val (chordParameter 0)) (E d w)
    rw [hg 0 ⟨le_rfl,zero_le_one⟩]
    exact (hNorm d false w).1 hw
  have hP₁ (w : Fibre) (hw : w ∈ continuationIndexNormalizedEndPlanes Q gain d true) :
      hi.TangentAt ((g d).val (chordParameter 1)) (L 1 w) := by
    change hi.TangentAt ((g d).val (chordParameter 1)) (E d w)
    rw [hg 1 ⟨zero_le_one,le_rfl⟩]
    exact (hNorm d true w).1 hw
  exact transverse_actualStationaryEnd_of_retainedGap lo hi (g d) (hSpectrum d)
    e L hL (Jspec d) hJ (fun a' ↦ (hSmooth d).continuous.const_smul (-a'))
    (continuationIndexNormalizedEndPlanes Q gain d false)
    (continuationIndexNormalizedEndPlanes Q gain d true) hP₀ hP₁ a ha

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenNormalizedEnds_signedTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_frozenNormalizedEnds_signedTests

end JainFirst.Unconditional.ContinuationActualIndex
