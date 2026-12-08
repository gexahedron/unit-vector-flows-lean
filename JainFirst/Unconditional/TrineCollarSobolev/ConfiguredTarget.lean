module

public import JainFirst.Unconditional.TrineCollarSobolev.UnaryTarget
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Unconditional.TrineCollarSobolev.SelectedConfiguration
public import JainFirst.Unconditional.StageCollarSobolev.UnaryEnds
import JainFirst.Floer.V4.Cards.NodesDomains

/-! Exact marked native configuration of every originally chosen trine
collar parameter, with the originally retained two end gaps. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Analysis.NativeCoherentBrokenCollar
  JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.UnaryStrip
  JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.NativeBaseStage
  JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre

/-- The target is the same physical map on the punctured source; only the
fibre's dependent type follows the actual native configuration record. -/
def trineOriginalRebasedFrame (q u : ℂ → TrineProduct) (B : BundleFrame (I := I₃) q) :
    BundleFrame (I := I₃) u :=
  fun z ↦ (tangentSpaceCast I₃ _ _).trans (B z)

private theorem trineOriginalRebasedFrame_sobolev {d : Domain 1}
    {Q : Perturbation (form := trineProductForm) d} {source : SobolevData}
    {δ gap : ℝ} {q u : ℂ → TrineProduct}
    {B : BundleFrame (I := I₃) q} {P : Fin 2 → ℂ → Submodule ℝ Fibre}
    (hEq : EqOn u q d.surface)
    (h : SobolevRealization Q source δ gap 4 trineOriginalUnaryBranes q B P) :
    SobolevRealization Q source δ gap 4 trineOriginalUnaryBranes u (trineOriginalRebasedFrame q u B) P := by
  obtain ⟨hp,hGap,hValid,hCyl,hBound,hSmooth,hNorm,hSect⟩ := h
  refine ⟨hp,hGap,hValid,hCyl,?_,hSmooth.congr hEq,?_,?_⟩
  · intro i z hz v
    let w : Fibre := v
    let S (y : TrineProduct) := B z w ∈ P i z ↔ (trineOriginalUnaryBranes i).TangentAt y
      (show TangentSpace I₃ y from w)
    change S (u z)
    rw [hEq (d.side_subset_surface i hz)]
    exact hBound i z hz w
  · obtain ⟨K,hK,hK₀⟩ := hNorm
    exact ⟨K,hK,fun z hz v ↦ hK₀ z hz (show Fibre from v)⟩
  · intro ξ hξ
    apply (hSect ξ hξ).congr
    intro z hz
    apply Bundle.TotalSpace.ext
    · exact hEq hz
    · apply heq_of_eq
      rfl

variable {ε : ℝ} {rate δ : ℝ} {hδ : 0 < δ}
  {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le}
  {C : TrineCoherentCorrectionFamily A hδ.le Csl}
  (K : JainFirst.Pairwise.NativeTrineCoherentCollar.CollarFamily C hδ)
  (b : TrineHeightBrokenConfigurations (F.data a))
  (t : Ioo (0 : ℝ) (1 / K.neck)) (d : PolygonDomain 1)
  (gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ)
  (hAcceptance : PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
    (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap)

local notation "G" => NativeRetainedUnaryGeometry.Trine.geometry F a
local notation "hMark" => (NativeRetainedUnaryGeometry.Trine.markedStripData F a false true)
local notation "hClosed" => NativeRetainedUnaryGeometry.Trine.label_closed
local notation "rNeck" => reciprocalNeckHomeomorph K.neck_pos t
local notation "hrNeck" => K.original_neck_le.trans (rNeck).property.le

include hAcceptance in
/-- The actual native configuration, not merely a separate polygon map
with the same values. The rebased frame uses the literal original packet
at its retained correction; the cast compares its tangent fibres at their
provably equal physical values on the punctured closed domain. -/
theorem trineOriginalConfiguredSobolevRealization (source : SobolevData)
    (hValid : source.Valid d)
    (hCyl : CylindricalOnEnds (polygonData (F.data a) d) source δ) :
    let U := trineOriginalUnaryConfiguration K b t d
    let u := U.val.2.solution.toFun
    let q := trineOriginalUnaryMap C b (rNeck).val hrNeck d
    let B := trineOriginalUnaryFrame C b (rNeck).val hrNeck d
    SobolevRealization ((unaryMarkedData G (![false,true] : Fin 2 → Bool) U.val.1).1)
      source δ (min (gap b.1) (gap b.2.1)) 4 trineOriginalUnaryBranes u
      (trineOriginalRebasedFrame q u B) (trineOriginalUnaryPlanes (A := A) b (rNeck).val d) := by
  let U := trineOriginalUnaryConfiguration K b t d
  let u := U.val.2.solution.toFun
  let q := trineOriginalUnaryMap C b (rNeck).val hrNeck d
  let B := trineOriginalUnaryFrame C b (rNeck).val hrNeck d
  let P := trineOriginalUnaryPlanes (A := A) b (rNeck).val d
  have hMarkEq : (unaryMarkedData G (![false,true] : Fin 2 → Bool) U.val.1).1 =
      polygonData (F.data a) U.val.1 :=
    congrArg Sigma.fst (hMark U.val.1)
  have hDom : U.val.1 = d := (trineOriginalUnaryConfiguration_readback K b t d).1
  have hRead : EqOn u q d.surface := (trineOriginalUnaryConfiguration_readback K b t d).2
  have hExact := trineOriginalUnarySobolevRealization C b (rNeck).val hrNeck d source
    (originalTrineCollarWeight_below_pairGap b gap hAcceptance) hValid hCyl
  have hRebase := trineOriginalRebasedFrame_sobolev (q := q) (u := u) (B := B) (P := P) hRead hExact
  change SobolevRealization ((unaryMarkedData G (![false,true] : Fin 2 → Bool) U.val.1).1)
    source δ (min (gap b.1) (gap b.2.1)) 4 trineOriginalUnaryBranes u
    (trineOriginalRebasedFrame q u B) P
  rw [hMarkEq]
  let Accepted (D' : PolygonDomain 1) := SobolevRealization (polygonData (F.data a) D')
    source δ (min (gap b.1) (gap b.2.1)) 4 trineOriginalUnaryBranes u
    (trineOriginalRebasedFrame q u B) P
  exact Eq.mp (congrArg Accepted hDom.symm) hRebase

include hAcceptance in
/-- Sobolev realization of the actual originally selected unary
configuration, with the constructed source measure, directions and
two-ended weight. Both gap inequalities are inherited from the same
retained pair acceptance; no source normalization is supplied. -/
theorem trineOriginalConfiguredSobolevRealization_originalData :
    let U := trineOriginalUnaryConfiguration K b t d
    let u := U.val.2.solution.toFun
    let q := trineOriginalUnaryMap C b (rNeck).val hrNeck d
    let B := trineOriginalUnaryFrame C b (rNeck).val hrNeck d
    SobolevRealization ((unaryMarkedData G (![false,true] : Fin 2 → Bool) U.val.1).1)
      (JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData d δ)
      δ (min (gap b.1) (gap b.2.1)) 4 trineOriginalUnaryBranes u
      (trineOriginalRebasedFrame q u B) (trineOriginalUnaryPlanes (A := A) b (rNeck).val d) :=
  trineOriginalConfiguredSobolevRealization K b t d gap hAcceptance _
    (JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData_valid d δ)
    (JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData_cylindrical
      (polygonData (F.data a) d)
      (fun i ↦ congrArg (fun e : StripLikeEnd d i ↦ e.toFun) (polygonData_endChart (F.data a) d i))
      δ)

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalConfiguredSobolevRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalConfiguredSobolevRealization

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trineOriginalConfiguredSobolevRealization_originalData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trineOriginalConfiguredSobolevRealization_originalData
