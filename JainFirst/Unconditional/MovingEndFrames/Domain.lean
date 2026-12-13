module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! One readout domain on a compact set of actual frames at the fixed reference parameter. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance movingEndDomainLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance movingEndDomainFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndDomainProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)


def endClock (x : Feature) : Point := (x.1,x.2.1)

theorem endClock_smooth : ContDiff ℝ ∞ (endClock (D := D)) :=
  contDiff_fst.prodMk contDiff_snd.fst

def endReadout (T : ℝ) (ro : Base × Fibre → Ambient) (x : Feature × Fibre) : Ambient :=
  relativePhysicalReadout W forward 0 endClock (fun y ↦ ro (y.1.2,y.2)) (T,x)

theorem endReadout_smooth (T : ℝ) {ro : Base × Fibre → Ambient} (hs : ContDiff ℝ ∞ ro) :
    ContDiff ℝ ∞ (endReadout W forward T ro) :=
  (contDiff_relativePhysicalReadout W forward 0 endClock_smooth
    (hs.comp (contDiff_fst.snd.prodMk contDiff_snd))).comp (contDiff_const.prodMk contDiff_id)

theorem end_domain (T : ℝ) {ro : Base × Fibre → Ambient} (hs : ContDiff ℝ ∞ ro)
    {K : Set Base} (hc : IsCompact K) (ha : ∀ f ∈ K, ActualFrameFeature incl f)
    (hz : ∀ f ∈ K, fiberDerivative ro (f,0) = f.2.2 ∧ ro (f,0) = f.2.1)
    (ℓ : C(Square,ℝ)) (L : ℝ) {r₀ : ℝ} (h₀ : 0 < r₀) :
    ∃ (U : Set Jet) (r : ℝ), IsOpen U ∧
      (range ℓ ×ˢ K) ×ˢ closedBall (0 : Point →L[ℝ] Feature) L ⊆ U ∧ 0 < r ∧ r ≤ r₀ ∧
      U ×ˢ ball (0 : Fibre) r ⊆ domain (endReadout W forward T ro) (ambientSphereOpen (D := D)) := by
  let raw : Feature × Fibre → Ambient := fun y ↦ ro (y.1.2,y.2)
  have hr : ContDiff ℝ ∞ raw := hs.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have he : domain (endReadout W forward T ro) (ambientSphereOpen (D := D)) =
      domain raw (ambientSphereOpen (D := D)) :=
    domain_relativePhysicalReadout_eq W forward 0 endClock_smooth hr T
  rw [he]
  refine exists_uniformCoefficientDomain raw hr isOpen_ambientSphereOpen
    (((isCompact_range ℓ.continuous).prod hc).prod (isCompact_closedBall _ _)) ?_ h₀
  rintro ⟨f,J₀⟩ ⟨⟨_,hf⟩,_⟩
  have hv : vertical raw (f,0) = fiberDerivative ro (f.2,0) := by
    have H := hasFDerivAt_fiberDerivative raw (hr.differentiable (by simp) (f,0))
    have H' := hasFDerivAt_fiberDerivative ro (hs.differentiable (by simp) (f.2,0))
    simpa only [vertical,fiberDerivative] using H.unique H'
  obtain ⟨x,hx,e,he⟩ := ha f.2 hf
  change Injective (vertical raw (f,0)) ∧ ro (f.2,0) ∈ ambientSphereOpen (D := D)
  rw [hv,(hz _ hf).1,(hz _ hf).2,← hx]
  refine ⟨fun v w h ↦ e.injective ?_,inclusion_mem_ambientSphereOpen _⟩
  apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x
  rwa [← he,← he]

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
