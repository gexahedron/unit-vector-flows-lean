module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHCertifiedInverseCenter

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNonnegativeBudget
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHSameCertifiedFrameBudget
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.StripDomain

/-! Choose one certified frame on the already specified inverse center of
the literal finite round trip, before making its native tube. The same
frame, budgets, and three rotation certificates are returned for the
physical feature and its downstream operator. -/

/-! This additive extension includes the original zero-neck state. All
physical data and the proof are retained; only the unnecessary strict
positivity premise is weakened to nonnegativity. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- For the exact compactified inverse center of the one original strip,
choose the certified product frame once, with the very matrix later used by
the physical feature. No frame or center is replaced after selecting a tube. -/
theorem exists_finiteH_inverseCenter_certifiedFramePackage_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip D₀ lower upper input output)
    {δ : ℝ} (hEnd : ContinuationStripFullEndJets u δ)
    (v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) S) :
    (∃ Br ≥ (0 : ℝ), ∀ z ∈ S,
      ‖fderivWithin ℝ (finiteNeckClockExtended forward T) S z‖ ≤ Br) ∧
    (∃ Bv ≥ (0 : ℝ), ∀ z ∈ S,
      ‖fderivWithin ℝ (fun w : Point ↦
        incl (finiteNeckInverseGraph W forward T (stripMap u.map) w).2) S z‖ ≤ Bv) ∧
    let v₀ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.1, v.continuous.fst.snd.fst⟩
    let v₁ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.2, v.continuous.fst.snd.snd⟩
    let vD : C(Square, D → UnitSphere) := ⟨fun q ↦ (v q).2, v.continuous.snd⟩
    ∃ F : CobordismFixedBoundaryAmbientFrame incl v,
      (∃ BF ≥ (0 : ℝ), ∀ z ∈ S, ‖fderivWithin ℝ (stripMap F.matrix) S z‖ ≤ BF) ∧
      ∃ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
        SphereStripCertifiedTails v₀ T₀.matrix ∧ SphereStripCertifiedTails v₁ T₁.matrix ∧
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate vD d) (Td.coords d).matrix) ∧
        ∀ q, F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
          (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
            ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
          ((continuationRetainedCertFrameSphereProduct vD Td).matrix q) := by
  obtain ⟨hClock, hMap⟩ := exists_finiteNeckInverseGraph_ambient_firstJetBound_nonnegative W forward hT u hEnd
  refine ⟨hClock, hMap, ?_⟩
  intro v₀ v₁ vD
  have hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) S :=
    (contMDiff_snd.comp_contMDiffOn (finiteNeckInverseGraph_smooth W forward T u.smooth)).congr
      (fun z hz ↦ hvRead hz)
  have hv₀ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap v₀) S :=
    fun z hz ↦ (hv z hz).fst.snd.fst
  have hv₁ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap v₁) S :=
    fun z hz ↦ (hv z hz).fst.snd.snd
  have hvD : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap vD) S :=
    fun z hz ↦ (hv z hz).snd
  obtain ⟨T₀, hT₀⟩ := exists_sphereStripTransport_certified v₀ hv₀
  obtain ⟨T₁, hT₁⟩ := exists_sphereStripTransport_certified v₁ hv₁
  obtain ⟨Td, hTd⟩ := exists_stripProductTransport_certified vD hvD
  let vP : C(Square, ℂ) := ⟨fun q ↦ (v q).1.1, v.continuous.fst.fst⟩
  let F₀ := continuationRetainedCertFrameSphere v₀ T₀
  let F₁ := continuationRetainedCertFrameSphere v₁ T₁
  let Fd := continuationRetainedCertFrameSphereProduct vD Td
  let Fc := cobordismFixedBoundary_complexFrame vP
  let Fprod : CobordismFixedBoundaryAmbientFrame incl ((vP.prodMk (v₀.prodMk v₁)).prodMk vD) :=
    (Fc.prodMap (F₀.prodMap F₁)).prodMap Fd
  have hvProd : (vP.prodMk (v₀.prodMk v₁)).prodMk vD = v := ContinuousMap.ext fun _ ↦ rfl
  let F : CobordismFixedBoundaryAmbientFrame incl v := hvProd ▸ Fprod
  have hCast {a b : C(Square, Target)} (h : a = b)
      (F' : CobordismFixedBoundaryAmbientFrame incl a) :
      (h ▸ F' : CobordismFixedBoundaryAmbientFrame incl b).matrix = F'.matrix := by
    cases h
    rfl
  have hMatrix (q : Square) : F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
      (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
        ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
      ((continuationRetainedCertFrameSphereProduct vD Td).matrix q) := by
    exact congrArg (fun M ↦ M q) (hCast hvProd Fprod)
  have hiSmooth : ContDiffOn ℝ ∞ (incl ∘ stripMap v) S :=
    ((incl).contMDiff.comp_contMDiffOn hv).contDiffOn
  obtain ⟨Bv, hBv₀, hBv⟩ := hMap
  have hiRead : EqOn (incl ∘ stripMap v)
      (fun z ↦ incl (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) S :=
    fun z hz ↦ congrArg (incl : Target → _) (hvRead hz)
  have hiB (z : Point) (hz : z ∈ S) :
      ‖fderivWithin ℝ (incl ∘ stripMap v) S z‖ ≤ Bv := by
    rw [fderivWithin_congr hiRead (hiRead hz)]
    exact hBv z hz
  exact ⟨F, exists_sameCertifiedFrame_matrix_firstJetBound v F hiSmooth hBv₀ hiB
    T₀ T₁ Td hT₀ hT₁ hTd hMatrix, T₀, T₁, Td, hT₀, hT₁, hTd, hMatrix⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteH_inverseCenter_certifiedFramePackage_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteH_inverseCenter_certifiedFramePackage_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
