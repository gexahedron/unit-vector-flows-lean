module

public import JainFirst.Unconditional.RelativeHomotopyChartCover.Charts

/-!
# Literal reassociation of the original relative section source

The original relative section is defined on `State × (ℝ × Parameter)`.
The parametric transversality convention groups the geometric parameter
with the state and uses `(State × ℝ) × Parameter`.

The local input below is indexed by the original section, physical
readout and source domain. Reassociation takes their literal composites
and preimage under the canonical product homeomorphism. It neither
selects a second section nor assumes an identification between sections.
The original native zero correspondence and all three readouts are
transported by this same homeomorphism.
-/

@[expose] public noncomputable section

open Function Set

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

set_option autoImplicit false

section SourceReassociation

variable {State Parameter Target : Type*}
  [TopologicalSpace State] [TopologicalSpace Parameter] [Zero Target]

/-- The canonical regrouping of the unchanged state, geometric line and
relative parameter. -/
def jointSourceReassociation :
    ((State × ℝ) × Parameter) ≃ₜ State × (ℝ × Parameter) where
  toFun q := (q.1.1, (q.1.2, q.2))
  invFun q := ((q.1, q.2.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fst.fst.prodMk
    (continuous_fst.snd.prodMk continuous_snd)
  continuous_invFun := (continuous_fst.prodMk continuous_snd.fst).prodMk
    continuous_snd.snd

@[simp] theorem jointSourceReassociation_apply (q : (State × ℝ) × Parameter) :
    jointSourceReassociation q = (q.1.1, (q.1.2, q.2)) := rfl

@[simp] theorem jointSourceReassociation_symm_apply (q : State × (ℝ × Parameter)) :
    jointSourceReassociation.symm q = ((q.1, q.2.1), q.2.2) := rfl

/-- Literal zeros of the reassociated section are homeomorphic to zeros
of the original section, on precisely the preimage of its original domain. -/
def sourceZeroReassociation
    (originalSection : State × (ℝ × Parameter) → Target)
    (originalSourceDomain : Set (State × (ℝ × Parameter))) :
    {q : (State × ℝ) × Parameter //
      jointSourceReassociation q ∈ originalSourceDomain ∧
        originalSection (jointSourceReassociation q) = 0} ≃ₜ
    {q : State × (ℝ × Parameter) //
      q ∈ originalSourceDomain ∧ originalSection q = 0} := by
  let R : ((State × ℝ) × Parameter) ≃ₜ State × (ℝ × Parameter) :=
    jointSourceReassociation
  let f :
      {q : (State × ℝ) × Parameter //
        R q ∈ originalSourceDomain ∧ originalSection (R q) = 0} →
      {q : State × (ℝ × Parameter) //
        q ∈ originalSourceDomain ∧ originalSection q = 0} :=
    fun q ↦ ⟨R q.val, q.property⟩
  let g :
      {q : State × (ℝ × Parameter) //
        q ∈ originalSourceDomain ∧ originalSection q = 0} →
      {q : (State × ℝ) × Parameter //
        R q ∈ originalSourceDomain ∧ originalSection (R q) = 0} :=
    fun q ↦ ⟨R.symm q.val, by rw [R.apply_symm_apply]; exact q.property⟩
  have hf : Continuous f := (R.continuous.comp continuous_subtype_val).subtype_mk _
  have hg : Continuous g := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨f, g, ?_, ?_⟩, hf, hg⟩
  · intro q
    apply Subtype.ext
    exact R.symm_apply_apply q.val
  · intro q
    apply Subtype.ext
    exact R.apply_symm_apply q.val

end SourceReassociation

section OriginalChart

variable {Native Parameter Maps State Target : Type*}
  [TopologicalSpace Native] [TopologicalSpace Parameter]
  [TopologicalSpace State] [Zero Target]

/-- The local native zero correspondence for the externally fixed
original residual, physical readout and source domain. Those inputs
are the original section producer's objects, not choices of this record. -/
structure OriginalZeroChart (nativeTime : Native → ℝ)
    (nativeParameter : Native → Parameter) (nativeMap : Native → Maps)
    (originalSection : State × (ℝ × Parameter) → Target)
    (originalReadout : State × (ℝ × Parameter) → Maps)
    (originalSourceDomain : Set (State × (ℝ × Parameter))) where
  sourceDomain_open : IsOpen originalSourceDomain
  nativeDomain : Set Native
  nativeDomain_open : IsOpen nativeDomain
  zeroHomeomorph :
    {q : State × (ℝ × Parameter) //
      q ∈ originalSourceDomain ∧ originalSection q = 0} ≃ₜ
      {z : Native // z ∈ nativeDomain}
  time_readout : ∀ q, nativeTime (zeroHomeomorph q).val = q.val.2.1
  parameter_readout : ∀ q, nativeParameter (zeroHomeomorph q).val = q.val.2.2
  map_readout : ∀ q, nativeMap (zeroHomeomorph q).val = originalReadout q.val

namespace OriginalZeroChart

variable {nativeTime : Native → ℝ} {nativeParameter : Native → Parameter}
  {nativeMap : Native → Maps}
  {originalSection : State × (ℝ × Parameter) → Target}
  {originalReadout : State × (ℝ × Parameter) → Maps}
  {originalSourceDomain : Set (State × (ℝ × Parameter))}
  (C : OriginalZeroChart nativeTime nativeParameter nativeMap
    originalSection originalReadout originalSourceDomain)

/-- The original joint zero chart with its product factors regrouped.
The section and physical readout are the literal original composites;
the source domain is their original domain's exact preimage. -/
def toJointZeroChart :
    JointZeroChart (State := State) (Target := Target)
      nativeTime nativeParameter nativeMap where
  sectionMap := originalSection ∘ jointSourceReassociation
  physicalMap := originalReadout ∘ jointSourceReassociation
  sourceDomain := jointSourceReassociation ⁻¹' originalSourceDomain
  nativeDomain := C.nativeDomain
  sourceDomain_open := C.sourceDomain_open.preimage jointSourceReassociation.continuous
  nativeDomain_open := C.nativeDomain_open
  zeroHomeomorph := (sourceZeroReassociation originalSection originalSourceDomain).trans
    C.zeroHomeomorph
  time_readout q := C.time_readout
    (sourceZeroReassociation originalSection originalSourceDomain q)
  parameter_readout q := C.parameter_readout
    (sourceZeroReassociation originalSection originalSourceDomain q)
  map_readout q := C.map_readout
    (sourceZeroReassociation originalSection originalSourceDomain q)

@[simp] theorem toJointZeroChart_section (q : (State × ℝ) × Parameter) :
    C.toJointZeroChart.sectionMap q =
      originalSection (q.1.1, (q.1.2, q.2)) := rfl

@[simp] theorem toJointZeroChart_physicalMap (q : (State × ℝ) × Parameter) :
    C.toJointZeroChart.physicalMap q =
      originalReadout (q.1.1, (q.1.2, q.2)) := rfl

theorem toJointZeroChart_sourceDomain :
    C.toJointZeroChart.sourceDomain =
      jointSourceReassociation ⁻¹' originalSourceDomain := rfl

@[simp] theorem toJointZeroChart_nativeDomain :
    C.toJointZeroChart.nativeDomain = C.nativeDomain := rfl

/-- The transported chart sends a reassociated zero to the very same
native point as the original chart. -/
theorem toJointZeroChart_zeroHomeomorph_readout
    (q : {q : (State × ℝ) × Parameter //
      q ∈ C.toJointZeroChart.sourceDomain ∧ C.toJointZeroChart.sectionMap q = 0}) :
    (C.toJointZeroChart.zeroHomeomorph q).val =
      (C.zeroHomeomorph
        (sourceZeroReassociation originalSection originalSourceDomain q)).val := rfl

/-- The inverse chart changes only the grouping of the original source
coordinates; the state and both original parameter coordinates are retained. -/
theorem toJointZeroChart_zeroHomeomorph_inverse
    (z : {z : Native // z ∈ C.nativeDomain}) :
    (C.toJointZeroChart.zeroHomeomorph.symm z).val =
      jointSourceReassociation.symm (C.zeroHomeomorph.symm z).val := rfl

end OriginalZeroChart

end OriginalChart

end JainFirst.Unconditional.RelativeHomotopyChartCover
