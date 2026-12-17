module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
public import JainFirst.Pairwise.NativeSelectedContinuationSectionGauge
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit
import all JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.StripDomain

/-! Build the very same moving-boundary compact tube frame with controlled
first jet from the original end jets. The pullback gauge does not change any
sphere coordinate, and the planar frame is exactly constant. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R³" => Fin 3 → ℝ
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

variable {D : Type} [Fintype D]
local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The metadata retains the same ambient frame, not three unrelated end
frames. The identity planar block never contributes a raw matrix derivative. -/
def MovingFrameRotationData
    (v : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame incl v) : Prop :=
  let v₀ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.1, v.continuous.fst.snd.fst⟩
  let v₁ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.2, v.continuous.fst.snd.snd⟩
  let d : C(Square, D → UnitSphere) := ⟨fun q ↦ (v q).2, v.continuous.snd⟩
  ∃ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport d),
    SphereStripCertifiedTails v₀ T₀.matrix ∧ SphereStripCertifiedTails v₁ T₁.matrix ∧
    (∀ k, SphereStripCertifiedTails (stripSphereCoordinate d k) (Td.coords k).matrix) ∧
    ∀ q : Square, F.matrix q =
      ((ContinuousLinearMap.id ℝ ℂ).prodMap
        (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
          ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
        ((continuationRetainedCertFrameSphereProduct d Td).matrix q)

/-- At the exact original weighted continuation map choose one tube-ready
frame whose whole operator-norm first jet is bounded. The sphere factors
retain the actual (possibly nonconstant) chord paths. -/
theorem exists_planarGauge_fullAmbientFrameBounded_of_actualEndJets_withTransport
    {form : SmoothTwoForm I M} {A : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip A lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ) :
    let v := planarGaugePullbackCenter W forward u.map
    ∃ F : CobordismFixedBoundaryAmbientFrame incl v,
      (∃ B ≥ 0, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ B) ∧
      MovingFrameRotationData v F := by
  dsimp only
  let v := planarGaugePullbackCenter W forward u.map
  have hv := planarGaugePullbackCenter_smooth W forward u.map u.smooth
  let c : C(Square, ℂ) := ⟨fun q ↦ (v q).1.1, v.continuous.fst.fst⟩
  let v₀ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.1, v.continuous.fst.snd.fst⟩
  let v₁ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.2, v.continuous.fst.snd.snd⟩
  let d : C(Square, D → UnitSphere) := ⟨fun q ↦ (v q).2, v.continuous.snd⟩
  have hv₀ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap v₀) Floer.closedStrip :=
    fun z hz ↦ (hv z hz).fst.snd.fst
  have hv₁ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap v₁) Floer.closedStrip :=
    fun z hz ↦ (hv z hz).fst.snd.snd
  have hd : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap d) Floer.closedStrip :=
    fun z hz ↦ (hv z hz).snd
  let j₀ : M → R³ := fun x ↦ rawSphere x.1.2.1
  let j₁ : M → R³ := fun x ↦ rawSphere x.1.2.2
  let j (k : D) : M → R³ := fun x ↦ rawSphere (x.2 k)
  have hj₀ : ContMDiff I 𝓘(ℝ, R³) ∞ j₀ := contMDiff_unitSphere_raw.comp
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))
  have hj₁ : ContMDiff I 𝓘(ℝ, R³) ∞ j₁ := contMDiff_unitSphere_raw.comp
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))
  have hj (k : D) : ContMDiff I 𝓘(ℝ, R³) ∞ (j k) := contMDiff_unitSphere_raw.comp
    ((contMDiff_apply (i := k)).comp contMDiff_snd)
  obtain ⟨B₀, hB₀, hRd₀⟩ := global_firstJet_bound_of_continuationStripFullEndJets hEnd j₀ hj₀
  obtain ⟨B₁, hB₁, hRd₁⟩ := global_firstJet_bound_of_continuationStripFullEndJets hEnd j₁ hj₁
  have hRd (k : D) : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ rawSphere (stripMap d w k)) Floer.closedStrip z‖ ≤ B :=
    by
      have heq : (fun w ↦ rawSphere (stripMap d w k)) = j k ∘ stripMap u.map := by
        funext w
        rfl
      rw [heq]
      exact global_firstJet_bound_of_continuationStripFullEndJets hEnd (j k) (hj k)
  obtain ⟨F₀, ⟨C₀, hC₀, hF₀⟩, T₀, hT₀, hEq₀⟩ := exists_nativeContinuation_sphereFrameBounded_withTransport v₀ hv₀ hB₀ hRd₀
  obtain ⟨F₁, ⟨C₁, hC₁, hF₁⟩, T₁, hT₁, hEq₁⟩ := exists_nativeContinuation_sphereFrameBounded_withTransport v₁ hv₁ hB₁ hRd₁
  obtain ⟨Fd, ⟨Cd, hCd, hFd⟩, Td, hTd, hEqd⟩ := exists_nativeContinuation_productSphereFrameBounded_withTransport d hd hRd
  let Fc := cobordismFixedBoundary_complexFrame c
  have hFc : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap Fc.matrix) Floer.closedStrip z‖ ≤ 0 := by
    intro z _
    change ‖fderivWithin ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ ℂ) Floer.closedStrip z‖ ≤ 0
    rw [fderivWithin_const_apply]
    exact le_of_eq ContinuousLinearMap.opNorm_zero
  obtain ⟨C₂, hC₂, hF₂⟩ := (F₀.prodMap_firstJetBound F₁ hC₀ hC₁ hF₀ hF₁)
  obtain ⟨C₃, hC₃, hF₃⟩ := Fc.prodMap_firstJetBound (F₀.prodMap F₁) le_rfl hC₂ hFc hF₂
  let F := ((Fc.prodMap (F₀.prodMap F₁)).prodMap Fd)
  have h : (c.prodMk (v₀.prodMk v₁)).prodMk d = v := ContinuousMap.ext fun _ ↦ rfl
  change ∃ F : CobordismFixedBoundaryAmbientFrame incl v,
    (∃ B ≥ 0, ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ B) ∧
    MovingFrameRotationData v F
  rw [← h]
  refine ⟨F, (Fc.prodMap (F₀.prodMap F₁)).prodMap_firstJetBound Fd hC₃ hCd hF₃ hFd,
    T₀, T₁, Td, hT₀, hT₁, hTd, ?_⟩
  intro q
  change ((Fc.prodMap (F₀.prodMap F₁)).prodMap Fd).matrix q = _
  rw [hEq₀, hEq₁, hEqd]
  rfl

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
