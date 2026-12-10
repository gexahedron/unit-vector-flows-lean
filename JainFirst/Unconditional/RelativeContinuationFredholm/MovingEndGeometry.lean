module

public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingFeatureEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmZeroHEndAttachment
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.NativeSelectedContinuationSectionGauge

/-! The limiting readout of the relative chart at its actual cutoff has
zero relative shear. Its vertical frame is exactly the retained raw frame
at the original chord, including the full time dependence of that frame.
This is the geometry required by the existing zero-Hamiltonian end
normalization, without replacing the zeroth-order potential by zero. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
open JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {Index : Type} [Fintype Index]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion Index
local notation "side" out => ite (out = true) chordStart chordFinish
local notation "Width" => Icc (0 : ℝ) 1

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- The actual cap lies strictly beyond both transition windows. -/
theorem relativeReference_cap_mem_sourceTails (Tref : ℝ) (out : Bool) :
    (if out = true then -((|Tref| + 2) + 1) else (|Tref| + 2) + 1) ∈
      JainFirst.Pairwise.NativeRelativeContinuationSection.sourceTails (|Tref| + 2) := by
  by_cases hout : out = true
  · rw [ite_eq_left hout]
    exact Or.inl (show -((|Tref| + 2) + 1) ≤ -(|Tref| + 2) from
      neg_le_neg (le_add_of_nonneg_right zero_le_one))
  · rw [ite_eq_right hout]
    exact Or.inr (show |Tref| + 2 ≤ (|Tref| + 2) + 1 from
      le_add_of_nonneg_right zero_le_one)

/-- At the frozen relative feature the actual finite readout has the
same state derivative as its original compact tube. -/
theorem relativeReference_frozenReadoutGeometry
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (Tref : ℝ) (u : C(Square, Target))
    (F : CobordismFixedBoundaryAmbientFrame incl (sectionGaugePhysicalMap W forward Tref 0 u))
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁
      (sectionGaugePhysicalMap W forward Tref 0 u) F.matrix)
    (out : Bool) (x₀ : Target)
    (hFace : ∀ τ : ChordInterval, u (side out,τ) = x₀) :
    let v := sectionGaugePhysicalMap W forward Tref 0 u
    let χ := relativeReferenceFrozenFeature incl v F.matrix (|Tref| + 2) out
    let clock : Feature → Point := fun x ↦ (x.1,x.2.1)
    let raw : Feature × Fibre → Ambient := fun p ↦ T.smoothReadout (p.1.2,p.2)
    let q : Feature × Fibre → Ambient := fun p ↦
      relativePhysicalReadout W forward 0 clock raw (Tref,p)
    ∀ t ∈ Width,
      clock (χ t) = ((if out = true then -((|Tref| + 2) + 1) else (|Tref| + 2) + 1),t) ∧
      q (χ t,(0 : Fibre)) = incl x₀ ∧
      Injective (vertical q (χ t,(0 : Fibre))) ∧
      ∀ w : Fibre, vertical q (χ t,(0 : Fibre)) w =
        mfderiv I 𝓘(ℝ,Ambient) incl x₀
          (F.frame (side out,chordParameter t) w) := by
  dsimp only
  intro t ht
  let v := sectionGaugePhysicalMap W forward Tref 0 u
  let a : Square := (side out,chordParameter t)
  let χ := relativeReferenceFrozenFeature incl v F.matrix (|Tref| + 2) out
  let clock : Feature → Point := fun x ↦ (x.1,x.2.1)
  let raw : Feature × Fibre → Ambient := fun p ↦ T.smoothReadout (p.1.2,p.2)
  let q : Feature × Fibre → Ambient := fun p ↦
    relativePhysicalReadout W forward 0 clock raw (Tref,p)
  let s₀ : ℝ := if out = true then -((|Tref| + 2) + 1) else (|Tref| + 2) + 1
  let base := cobordismFixedBoundaryFeature incl v F.matrix a
  have hClock : clock (χ t) = (s₀,t) := by
    change (s₀,(chordParameter t : ℝ)) = _
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]
  have hClockZero : relativeFiniteClock forward 0 (Tref,clock (χ t)) = 0 := by
    rw [hClock, relativeFiniteClock_eq_sectionGaugeClock forward 0 Tref
      (show (s₀,t) ∈ Floer.closedStrip from ht)]
    exact (referenceClock_common_tails forward Tref
      (relativeReference_cap_mem_sourceTails Tref out) (chordParameter t)).2
  have hEq (x : Fibre) : q (χ t,x) = T.smoothReadout (base,x) := by
    change planarGaugeAmbientMotion W (relativeFiniteClock forward 0 (Tref,clock (χ t)))
      (T.smoothReadout (base,x)) = _
    rw [hClockZero]
    simp only [planarGaugeAmbientMotion, cylindricalTestComplexShear, zero_mul, add_zero]
  have hRaw : ContDiff ℝ ∞ raw := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hc : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_relativePhysicalReadout W forward 0 hc hRaw).comp
      (contDiff_const.prodMk contDiff_id)
  have hV : vertical q (χ t,(0 : Fibre)) =
      fiberDerivative T.smoothReadout (base,0) := by
    have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (χ t,0))
    have hT := hasFDerivAt_fiberDerivative T.smoothReadout
      (T.readout_smooth.differentiable (by simp) (base,0))
    have he := hQ.congr_of_eventuallyEq
      (Eventually.of_forall (fun x : Fibre ↦ (hEq x).symm))
    simpa only [vertical, fiberDerivative] using he.unique hT
  have hvFace : v a = x₀ := by
    have H := sectionGaugePhysicalMap_chords W forward Tref 0 u (chordParameter t)
    cases out
    · exact H.2.trans (hFace (chordParameter t))
    · exact H.1.trans (hFace (chordParameter t))
  have hCentre : q (χ t,(0 : Fibre)) = incl x₀ := by
    rw [hEq, ← T.exact_readout a 0 (mem_ball_self T.radius_pos), T.center_eq, hvFace]
  have hFinal (w : Fibre) : vertical q (χ t,(0 : Fibre)) w =
      mfderiv I 𝓘(ℝ,Ambient) incl x₀ (F.frame a w) := by
    rw [hV, T.center_deriv, F.matrix_eq]
    exact congrArg (fun x : Target ↦ mfderiv I 𝓘(ℝ,Ambient) incl x (show Fibre from F.frame a w)) hvFace
  refine ⟨hClock,hCentre,?_,hFinal⟩
  intro v₀ v₁ he
  apply (F.frame a).injective
  apply (incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x₀
  exact (hFinal v₀).symm.trans (he.trans (hFinal v₁))

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
