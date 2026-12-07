module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationGeometry
import all JainFirst.Floer.V4.PairExistence.SpatialGramInverse
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes

/-!
The same smooth normalized finite coefficients read the actual restored
principal and zeroth residual at every neck. The range projection of an
injective vertical derivative is unchanged by precomposition with an
invertible coordinate map. Thus the original Gram readout transforms
by the inverse real twist, without asserting complex linearity.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

section Gram

variable {E F H₁ H₂ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (e : E ≃L[ℝ] H₁) (f : F ≃L[ℝ] H₂)

theorem spatialGramLeftInverse_comp_equiv (L : E →L[ℝ] F) (hL : Injective L)
    (Q : E ≃L[ℝ] E) :
    spatialGramLeftInverse e f (L.comp Q.toContinuousLinearMap) =
      Q.symm.toContinuousLinearMap.comp (spatialGramLeftInverse e f L) := by
  let A : H₁ →L[ℝ] H₂ := f.toContinuousLinearMap.comp (L.comp e.symm.toContinuousLinearMap)
  let B : H₁ →L[ℝ] H₂ := f.toContinuousLinearMap.comp
    ((L.comp Q.toContinuousLinearMap).comp e.symm.toContinuousLinearMap)
  have ha : Injective A := f.injective.comp (hL.comp e.symm.injective)
  have hb : Injective B := f.injective.comp (hL.comp (Q.injective.comp e.symm.injective))
  have hr : B.range = A.range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨e (Q (e.symm y)), by
        change f (L (e.symm (e (Q (e.symm y))))) = f (L (Q (e.symm y)))
        rw [e.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e (Q.symm (e.symm y)), by
        change f (L (Q (e.symm (e (Q.symm (e.symm y)))))) = f (L (e.symm y))
        rw [e.symm_apply_apply, Q.apply_symm_apply]⟩
  have hpA := ContinuousLinearMap.starProjection_range_eq
    ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff A).2 ha)
  have hpB := ContinuousLinearMap.starProjection_range_eq
    ((ContinuousLinearMap.isUnit_adjoint_comp_self_iff B).2 hb)
  have hproj : B.range.starProjection = A.range.starProjection := by
    apply ContinuousLinearMap.ext
    intro z
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact hr ▸ Submodule.starProjection_apply_mem B.range z
    · intro w hw
      exact Submodule.starProjection_inner_eq_zero z w (hr.symm ▸ hw)
  have hp : B.comp (ContinuousLinearMap.gramLeftInverse B) =
      A.comp (ContinuousLinearMap.gramLeftInverse A) :=
    hpB.symm.trans (hproj.trans hpA)
  apply ContinuousLinearMap.ext
  intro w
  apply Q.injective
  apply hL
  apply f.injective
  change B (ContinuousLinearMap.gramLeftInverse B (f w)) =
    f (L (Q (Q.symm (e.symm (ContinuousLinearMap.gramLeftInverse A (f w))))))
  rw [Q.apply_symm_apply]
  exact DFunLike.congr_fun hp (f w)

end Gram

section Original

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jet" => RoundGraphSpatialJetFeatures E
local notation "Q" => (Features × Fibre)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "Θ" R:max => cornerTwist (T R)
local notation "T₀" R:max => mixedStageCompatibleCoreSpatialAmbient G φ W.axes (neckCore W R)
local notation "CoeffDomain" R:max => mixedStageCompatibleCoreSpatialCoefficientDomain G φ W.axes
  (neckCore W R)

/-- For each retained neck, whether a feature is admissible is tested in
the single fixed-reference open finite-dimensional domain. -/
theorem mem_coefficientDomain_iff_fixedReference (a R : NeckRay W) (q : Q) :
    q ∈ CoeffDomain R ↔ fixedReferenceInput W a R q ∈ CoeffDomain a := by
  have hA := congrFun (ambient_eq_fixedReference φ W a R) q
  change (Injective (fiberDerivative (T₀ R) q) ∧ (T₀ R) q ∈ sphereProductAmbientOpen D) ↔
    (Injective (fiberDerivative (T₀ a) (fixedReferenceInput W a R q)) ∧
      (T₀ a) (fixedReferenceInput W a R q) ∈ sphereProductAmbientOpen D)
  rw [show (T₀ R) q = (T₀ a) (fixedReferenceInput W a R q) from hA]
  rw [ambientVertical_eq_fixedReference φ W a R q]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro x y he
    let C := (fixedReferenceEquiv W a R).toContinuousLinearEquiv
    let V := fiberDerivative (T₀ a) (fixedReferenceInput W a R q)
    have hs : C.symm x = C.symm y := h.1 (by
      change V (C (C.symm x)) = V (C (C.symm y))
      simpa only [C.apply_symm_apply] using he)
    exact C.symm.injective hs
  · intro h
    exact ⟨h.1.comp (fixedReferenceEquiv W a R).injective, h.2⟩

theorem ambientRead_eq_fixedReference (a R : NeckRay W) (q : Q)
    (h : fixedReferenceInput W a R q ∈ CoeffDomain a) :
    mixedStageCompatibleCoreSpatialRead G φ W.axes (neckCore W R) q =
      (fixedReferenceEquiv W a R).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mixedStageCompatibleCoreSpatialRead G φ W.axes (neckCore W a)
          (fixedReferenceInput W a R q)) := by
  rw [mixedStageCompatibleCoreSpatialRead, mixedStageCompatibleCoreSpatialRead,
    ambientVertical_eq_fixedReference φ W a R q]
  exact spatialGramLeftInverse_comp_equiv _ _ _ h.1 _

theorem ambientComplex_eq_fixedReference (a R : NeckRay W) (q : Q) :
    mixedStageCompatibleCoreSpatialComplex G φ W.axes (neckCore W R) (P.data stage).complexStructure q =
      mixedStageCompatibleCoreSpatialComplex G φ W.axes (neckCore W a) (P.data stage).complexStructure
        (fixedReferenceInput W a R q) := by
  change roundSpatialAmbientStructure D (P.data stage).complexStructure (q.1.1, (T₀ R) q) =
    roundSpatialAmbientStructure D (P.data stage).complexStructure (q.1.1, (T₀ a) (fixedReferenceInput W a R q))
  rw [ambient_eq_fixedReference φ W a R]
  rfl

/-- Raw input moves into the fixed frame while the reference's native
fibre is obtained from the same reference twist on the fixed model. -/
def fixedReferenceJet (a R : NeckRay W) (p : Jet) : Jet :=
  rightMultiplyFrameJets (fixedReferenceMatrices W a R) p

/-- At every neck both finite coefficients are evaluated through this
single smooth chart formula. A positive uniform admissible ball near
the reference is established separately from its open domain. -/
def fixedReferencePrincipal (a : NeckRay W) (q : Jet × Fibre) : Fibre →L[ℝ] Fibre :=
  (Θ a).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((mixedStageCompatibleCoreSpatialPrincipal G φ W.axes (neckCore W a) (P.data stage).complexStructure
      (q.1, (Θ a) q.2)).comp (Θ a).toContinuousLinearEquiv.toContinuousLinearMap)

def fixedReferenceResidual (a : NeckRay W) (q : Jet × Fibre) : Fibre :=
  (Θ a).symm (mixedStageCompatibleCoreSpatialZerothResidual G φ W.axes (neckCore W a) (P.data stage).complexStructure
    (q.1, (Θ a) q.2))

def fixedReferenceCoefficientDomain (a : NeckRay W) : Set (Jet × Fibre) :=
  (fun q : Jet × Fibre ↦ (q.1.1, (Θ a) q.2)) ⁻¹' CoeffDomain a

theorem isOpen_fixedReferenceCoefficientDomain (a : NeckRay W) :
    IsOpen (fixedReferenceCoefficientDomain φ W a) :=
  (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ W.axes (neckCore W a)).preimage
    ((continuous_fst.comp continuous_fst).prodMk ((Θ a).continuous.comp continuous_snd))

theorem contDiffOn_fixedReferencePrincipal (a : NeckRay W) :
    ContDiffOn ℝ ∞ (fixedReferencePrincipal φ W a) (fixedReferenceCoefficientDomain φ W a) := by
  have hq : ContDiff ℝ ∞ (fun q : Jet × Fibre ↦
      (q.1, (Θ a).toContinuousLinearEquiv q.2)) :=
    contDiff_fst.prodMk ((Θ a).toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  have hm : MapsTo (fun q : Jet × Fibre ↦ (q.1, (Θ a).toContinuousLinearEquiv q.2))
      (fixedReferenceCoefficientDomain φ W a) (roundGraphSpatialPrimary ⁻¹' CoeffDomain a) :=
    fun _ h ↦ h
  have hG := (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ W.axes (neckCore W a) (P.data stage).complexStructure).comp
    hq.contDiffOn hm
  exact contDiffOn_const.clm_comp (hG.clm_comp contDiffOn_const)

theorem contDiffOn_fixedReferenceResidual (a : NeckRay W) :
    ContDiffOn ℝ ∞ (fixedReferenceResidual φ W a) (fixedReferenceCoefficientDomain φ W a) := by
  have hq : ContDiff ℝ ∞ (fun q : Jet × Fibre ↦
      (q.1, (Θ a).toContinuousLinearEquiv q.2)) :=
    contDiff_fst.prodMk ((Θ a).toContinuousLinearEquiv.contDiff.comp contDiff_snd)
  exact (Θ a).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    ((contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ W.axes (neckCore W a) (P.data stage).complexStructure).comp
      hq.contDiffOn (fun _ h ↦ h))

theorem primary_fixedReferenceInput_twist (a R : NeckRay W) (p : Jet) (x : Fibre) :
    fixedReferenceInput W a R (roundGraphSpatialPrimary (p, (Θ R) x)) =
      roundGraphSpatialPrimary (fixedReferenceJet φ W a R p, (Θ a) x) := by
  change (rightMultiplyFrameFeatures (fixedReferenceMatrices W a R) p.1,
    fixedReferenceEquiv W a R ((Θ R) x)) =
    (rightMultiplyFrameFeatures (fixedReferenceMatrices W a R) p.1, (Θ a) x)
  rw [fixedReferenceEquiv_twist]

theorem fixedReferenceEquiv_symm_twist (a R : NeckRay W) (y : Fibre) :
    (Θ R).symm ((fixedReferenceEquiv W a R).symm y) = (Θ a).symm y := by
  simp [fixedReferenceEquiv, LinearIsometryEquiv.symm_trans]

theorem fixedReferencePrincipal_exact (a R : NeckRay W) (p : Jet) (x η : Fibre)
    (h : (fixedReferenceJet φ W a R p, x) ∈ fixedReferenceCoefficientDomain φ W a) :
    (Θ R).symm (mixedStageCompatibleCoreSpatialPrincipal G φ W.axes (neckCore W R) (P.data stage).complexStructure
      (p, (Θ R) x) ((Θ R) η)) =
    fixedReferencePrincipal φ W a (fixedReferenceJet φ W a R p, x) η := by
  let q := roundGraphSpatialPrimary (p, (Θ R) x)
  have hq := primary_fixedReferenceInput_twist φ W a R p x
  have hd : fixedReferenceInput W a R q ∈ CoeffDomain a := by
    rw [hq]
    exact h
  change (Θ R).symm (mixedStageCompatibleCoreSpatialRead G φ W.axes (neckCore W R) q
    (mixedStageCompatibleCoreSpatialComplex G φ W.axes (neckCore W R) (P.data stage).complexStructure q
      (fiberDerivative (T₀ R) q ((Θ R) η)))) = _
  rw [ambientRead_eq_fixedReference φ W a R q hd, ambientComplex_eq_fixedReference φ W a R q,
    ambientVertical_eq_fixedReference φ W a R q]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [fixedReferenceEquiv_twist, fixedReferenceEquiv_symm_twist]
  rw [show fixedReferenceInput W a R q = _ from hq]
  rfl

theorem fixedReferenceResidual_exact (a R : NeckRay W) (p : Jet) (x : Fibre)
    (h : (fixedReferenceJet φ W a R p, x) ∈ fixedReferenceCoefficientDomain φ W a) :
    (Θ R).symm (mixedStageCompatibleCoreSpatialZerothResidual G φ W.axes (neckCore W R) (P.data stage).complexStructure
      (p, (Θ R) x)) =
    fixedReferenceResidual φ W a (fixedReferenceJet φ W a R p, x) := by
  let q := roundGraphSpatialPrimary (p, (Θ R) x)
  have hq := primary_fixedReferenceInput_twist φ W a R p x
  have hd : fixedReferenceInput W a R q ∈ CoeffDomain a := by
    rw [hq]
    exact h
  change (Θ R).symm (mixedStageCompatibleCoreSpatialRead G φ W.axes (neckCore W R) q
    (mixedStageCompatibleCoreSpatialHorizontal G φ W.axes (neckCore W R) q p.2.1 +
      mixedStageCompatibleCoreSpatialComplex G φ W.axes (neckCore W R) (P.data stage).complexStructure q
        (mixedStageCompatibleCoreSpatialHorizontal G φ W.axes (neckCore W R) q p.2.2 -
          spatialAmbientHeightField D W.axes ((T₀ R) q)))) = _
  have ht := congrFun (ambient_eq_fixedReference φ W a R) q
  have ht' : (T₀ R) q = (T₀ a) (fixedReferenceInput W a R q) := ht
  rw [ambientRead_eq_fixedReference φ W a R q hd, ambientComplex_eq_fixedReference φ W a R q,
    ambientHorizontal_eq_fixedReference φ W a R q,
    ht']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [fixedReferenceEquiv_symm_twist, show fixedReferenceInput W a R q = _ from hq]
  rfl

end Original

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.fixedReferenceResidual_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.fixedReferenceResidual_exact
