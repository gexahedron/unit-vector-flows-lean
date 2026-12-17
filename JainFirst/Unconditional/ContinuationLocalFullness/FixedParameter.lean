module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Fixed-parameter native continuation zero coordinates

The retained joint zero homeomorphism preserves its parameter and the whole
physical map. Restricting that same homeomorphism to a fixed parameter gives
coordinates for the full native solution carrier for that parameter. Neither
the continuation datum nor the physical tube is reselected, and there is no
translation quotient.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- All native solution maps for one fixed original continuation parameter,
with the topology induced by their full compactified physical maps. -/
abbrev NativeFibre
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a : Λ)
    (lower upper : ChordInterval → Set M) (input output : C(ChordInterval, M)) :=
  {m : C(Square, M) //
    ∃ v : ContinuationStrip (family.data a) lower upper input output, v.map = m}

variable {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
  (a : Λ)

/-- The literal fixed-parameter zero set of the retained section. -/
abbrev FixedStateZeros :=
  {x : StripW1p δ C.planes 4 // C.sectionMap (x, a) = 0}

/-- The open part of the fixed zero set occurring in the same joint chart. -/
abbrev FixedRegionalZeros :=
  {x : FixedStateZeros C a // (x.val, a) ∈ C.stateDomain}

/-- The open part of the full native carrier occurring in the same joint chart. -/
abbrev FixedRegionalNative :=
  {m : NativeFibre family a lower upper input output // (a, m.val) ∈ C.nativeDomain}

/-- The retained joint homeomorphism restricts to the exact fixed-parameter
zero set. Its forward map is the original physical tube map. -/
def fixedParameterZeroHomeomorph :
    FixedRegionalZeros C a ≃ₜ FixedRegionalNative C a := by
  let forward (x : FixedRegionalZeros C a) : FixedRegionalNative C a := by
    let q := C.zeroHomeomorph ⟨(x.val.val, a), x.property, x.val.property⟩
    have hq : q.val = (a, C.tube.map x.val.val) :=
      C.zeroHomeomorph_readout ⟨(x.val.val, a), x.property, x.val.property⟩
    have hp := q.property
    rw [hq] at hp
    exact ⟨⟨C.tube.map x.val.val, hp.2⟩, hp.1⟩
  let backward (m : FixedRegionalNative C a) : FixedRegionalZeros C a := by
    let q := C.zeroHomeomorph.symm ⟨(a, m.val.val), m.property, m.val.property⟩
    have hq : (q.val.2, C.tube.map q.val.1) = (a, m.val.val) :=
      (C.zeroHomeomorph_readout q).symm.trans
        (congrArg Subtype.val (C.zeroHomeomorph.apply_symm_apply
          ⟨(a, m.val.val), m.property, m.val.property⟩))
    have ha : q.val.2 = a := congrArg Prod.fst hq
    have hp := q.property
    have hpair : q.val = (q.val.1, a) := Prod.ext rfl ha
    rw [hpair] at hp
    exact ⟨⟨q.val.1, hp.2⟩, hp.1⟩
  have hForward : Continuous forward := by
    have hInput : Continuous (fun x : FixedRegionalZeros C a ↦
        (⟨(x.val.val, a), x.property, x.val.property⟩ :
          {q : StripW1p δ C.planes 4 × Λ //
            q ∈ C.stateDomain ∧ C.sectionMap q = 0})) :=
      ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        continuous_const).subtype_mk _
    have hMap : Continuous (fun x : FixedRegionalZeros C a ↦ C.tube.map x.val.val) :=
      (continuous_snd.comp (continuous_subtype_val.comp
        (C.zeroHomeomorph.continuous.comp hInput))).congr
          (fun x ↦ congrArg Prod.snd
            (C.zeroHomeomorph_readout ⟨(x.val.val, a), x.property, x.val.property⟩))
    exact (hMap.subtype_mk _).subtype_mk _
  have hBackward : Continuous backward := by
    have hInput : Continuous (fun m : FixedRegionalNative C a ↦
        (⟨(a, m.val.val), m.property, m.val.property⟩ :
          {q : Λ × C(Square, M) // q ∈ C.nativeDomain ∧
            ∃ v : ContinuationStrip (family.data q.1) lower upper input output,
              v.map = q.2})) :=
      (continuous_const.prodMk
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    exact ((continuous_fst.comp (continuous_subtype_val.comp
      (C.zeroHomeomorph.symm.continuous.comp hInput))).subtype_mk _).subtype_mk _
  refine {
    toFun := forward
    invFun := backward
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hForward
    continuous_invFun := hBackward }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    change (C.zeroHomeomorph.symm
      ⟨(a, C.tube.map x.val.val), (forward x).property,
        (forward x).val.property⟩).val.1 = x.val.val
    have hq : (⟨(a, C.tube.map x.val.val), (forward x).property,
        (forward x).val.property⟩ :
        {q : Λ × C(Square, M) // q ∈ C.nativeDomain ∧
          ∃ v : ContinuationStrip (family.data q.1) lower upper input output,
            v.map = q.2}) =
        C.zeroHomeomorph ⟨(x.val.val, a), x.property, x.val.property⟩ :=
      Subtype.ext (C.zeroHomeomorph_readout
        ⟨(x.val.val, a), x.property, x.val.property⟩).symm
    rw [hq, C.zeroHomeomorph.symm_apply_apply]
  · intro m
    apply Subtype.ext
    apply Subtype.ext
    change C.tube.map (C.zeroHomeomorph.symm
      ⟨(a, m.val.val), m.property, m.val.property⟩).val.1 = m.val.val
    exact congrArg Prod.snd
      ((C.zeroHomeomorph_readout (C.zeroHomeomorph.symm
        ⟨(a, m.val.val), m.property, m.val.property⟩)).symm.trans
          (congrArg Subtype.val (C.zeroHomeomorph.apply_symm_apply
            ⟨(a, m.val.val), m.property, m.val.property⟩)))

/-- Fixed-parameter restriction preserves the literal physical map. -/
theorem fixedParameterZeroHomeomorph_readout (x : FixedRegionalZeros C a) :
    (fixedParameterZeroHomeomorph C a x).val.val = C.tube.map x.val.val := rfl

/-- The fixed-parameter source remains open in the original zero topology. -/
theorem fixedRegionalZeros_isOpen :
    IsOpen {x : FixedStateZeros C a | (x.val, a) ∈ C.stateDomain} :=
  C.stateDomain_open.preimage (continuous_subtype_val.prodMk continuous_const)

/-- The fixed-parameter target remains open in the full native topology. -/
theorem fixedRegionalNative_isOpen :
    IsOpen {m : NativeFibre family a lower upper input output |
      (a, m.val) ∈ C.nativeDomain} :=
  C.nativeDomain_open.preimage (continuous_const.prodMk continuous_subtype_val)

end JainFirst.Unconditional.ContinuationLocalFullness
