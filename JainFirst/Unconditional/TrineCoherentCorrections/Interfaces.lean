module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSlices
public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily

/-!
# The coherent local-S correction family: statements

Blueprint action `strip-gluing--trine-coherent-corrections`.

All objects are those of the proved actions, read through abbreviations that unfold to them:

* `Source I ℓ`, `Packet I ℓ`: the original weight-`δ` source of the splice at neck `ℓ` and the type of its
  original physical tube packets (`TrineGluingNonlinearTubeData`);
* `offsetSection I Z e`, `centreDerivative I Z`: the original completed offset section read through `Z`
  with offset `e`, and its derivative at the centre `0`;
* `IsOriginalOffset I ℓ e`: `e` is a.e. the weighted physical preglue residual; this pins `e` down as an
  element of `L⁴` (`isOriginalOffset_unique`);
* `twoPhaseSlice I C ℓ`: the common kernel of the two physical phase functionals of
  `gluing-uniqueness--trine-phase-slices` (`TrinePhysicalTwoPhaseSlices`);
* `originalPacket A b ℓ h`, `originalOffset A b ℓ h`: the packet and the offset of the original finite
  family `A` (`A.corrections`), the only packets and offsets the family below uses.

The one unproved input, `uniform-right-inverse--trine-phase-slice`, appears as a premise in three equivalent
forms of its recorded statement: `UniformSliceIsomorphism` (literal: an isomorphism of the slice onto `L⁴`
with inverse norm at most `M`), `UniformSliceInverse` (a right inverse into the slice of norm at most `M`,
injective on the slice) and the weakest `UniformSliceInverseAtOriginalPackets` (the same clauses only at the
original packets). Each implies the next.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,TrineArcFibre) TrineProduct TrineArcFibre ∞
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Y" => StripLp (E := TrineArcFibre) 4
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Objects of one member (one original inverse family `I`) -/

section Branch

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

/-- The original weight-`δ` source of the splice at neck `ℓ`. -/
abbrev Source (ℓ : ℝ) : Type :=
  ↥(StripW1p δ (chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
    I.left_alignment I.right_alignment B ℓ) 4)

/-- An original physical tube packet of the splice at `ℓ`. -/
abbrev Packet (ℓ : ℝ) : Type :=
  TrineGluingNonlinearTubeData L.component R.component ψ B I.left_alignment I.right_alignment
    I.middle_data I.whole_data I.radius I.neighbourhood I.chart_radius ℓ

/-- The original completed offset section of the splice at `ℓ`, read through `Z`, offset `e`. -/
abbrev offsetSection {ℓ : ℝ} (Z : Packet I ℓ) (e : Y) : Source I ℓ → Y :=
  Z.tube.spatialOffsetSection
    (trineSpatialGluingWholeBackground L.representative R.representative L.transport R.transport
      L.component.background R.component.background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen
    (trineSpatialGluingWholePrincipal L.representative.map R.representative.map D ψ
      I.left_alignment I.right_alignment)
    (trineSpatialGluingWholeResidual L.representative.map R.representative.map D ψ
      I.left_alignment I.right_alignment)
    Z.principal_smooth Z.residual_smooth e

/-- Its derivative at the centre `0` (`spatialOffsetSection_hasFDerivAt_zero`). -/
abbrev centreDerivative {ℓ : ℝ} (Z : Packet I ℓ) : Source I ℓ →L[ℝ] Y :=
  Z.tube.spatialLinearization
    (trineSpatialGluingWholeBackground L.representative R.representative L.transport R.transport
      L.component.background R.component.background ℓ)
    I.whole_data.domain I.whole_data.domain_isOpen
    (trineSpatialGluingWholePrincipal L.representative.map R.representative.map D ψ
      I.left_alignment I.right_alignment)
    (trineSpatialGluingWholeResidual L.representative.map R.representative.map D ψ
      I.left_alignment I.right_alignment)
    Z.principal_smooth Z.residual_smooth

/-- `e` is the original offset at `ℓ`: a.e. the weighted physical preglue residual. -/
abbrev IsOriginalOffset (ℓ : ℝ) (e : Y) : Prop :=
  (e : Point → Fibre) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
    trineSpatialGluingWholeResidual L.representative.map R.representative.map D ψ
      I.left_alignment I.right_alignment
      (trineSpatialGluingWholeBackground L.representative R.representative L.transport
        R.transport L.component.background R.component.background ℓ z, 0)

/-- The two-phase slice at `ℓ`: the common kernel of the two functionals of the field
`independent` of `TrinePhysicalTwoPhaseSlices`. -/
abbrev twoPhaseSlice {S : TrineHeightGluingSplicedSourceData I} {hδ : 0 ≤ δ}
    (C : TrinePhysicalTwoPhaseSlices I S hδ) (ℓ : ℝ) : Submodule ℝ (Source I ℓ) :=
  (C.left.test.sourceFunctional hδ ℓ I.left_alignment : Source I ℓ →L[ℝ] ℝ).ker ⊓
    (C.right.test.sourceFunctional hδ (-ℓ) I.right_alignment : Source I ℓ →L[ℝ] ℝ).ker

/-- The original offset is unique as an element of `L⁴`. -/
theorem isOriginalOffset_unique {ℓ : ℝ} {e e' : Y} (he : IsOriginalOffset I ℓ e)
    (he' : IsOriginalOffset I ℓ e') : e = e' :=
  Lp.ext (he.trans he'.symm)

end Branch

/-! ## The original packets and offsets of the finite family -/

variable {D : StripData trineProductForm} {δ rate : ℝ}

/-- The original packet of member `b` at `ℓ`: that of the original finite family `A`. -/
abbrev originalPacket (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : A.neck ≤ ℓ) :
    Packet (A.branches b).inverse ℓ :=
  (A.corrections b ℓ h).tube_data

/-- The original offset of member `b` at `ℓ`: that of the original finite family `A`. -/
abbrev originalOffset (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : A.neck ≤ ℓ) : Y :=
  (A.corrections b ℓ h).offset

theorem originalOffset_isOriginal (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : A.neck ≤ ℓ) :
    IsOriginalOffset (A.branches b).inverse ℓ (originalOffset A b ℓ h) :=
  (A.corrections b ℓ h).offset_eq

/-- The original offset estimate `‖section(0)‖ ≤ K e^{-rate ℓ}` with `K = A.error_constant`. -/
theorem norm_originalOffset_le (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : A.neck ≤ ℓ) :
    ‖originalOffset A b ℓ h‖ ≤ A.error_constant * Real.exp (-(rate * ℓ)) :=
  (A.corrections b ℓ h).offset_norm

/-! ## The premise: the recorded statement of `uniform-right-inverse--trine-phase-slice` -/

/-- Literal form: for one bound `M > 0` and one neck `N'` common to the complete finite carrier, for every
member `b`, every `ℓ ≥ N'` and every original packet `Z` at `ℓ`, the centre derivative restricted to the
two-phase slice is an isomorphism of the slice onto the `L⁴` target whose inverse has norm at most `M`. -/
def UniformSliceIsomorphism (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ) :
    Prop :=
  ∃ M > (0 : ℝ), ∃ N' : ℝ, ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), N' ≤ ℓ →
    ∀ Z : Packet (A.branches b).inverse ℓ,
      ∃ e : ↥(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ≃L[ℝ] Y,
        (∀ x, e x = centreDerivative (A.branches b).inverse Z
          (x : Source (A.branches b).inverse ℓ)) ∧
        ∀ y : Y, ‖((e.symm y : ↥(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ)) :
          Source (A.branches b).inverse ℓ)‖ ≤ M * ‖y‖

/-- Right-inverse form: a right inverse with range in the slice and norm at most `M`, and injectivity of
the derivative on the slice (equivalently: exactly one right inverse with range in the slice). -/
def UniformSliceInverse (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ) :
    Prop :=
  ∃ M > (0 : ℝ), ∃ N' : ℝ, ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), N' ≤ ℓ →
    ∀ Z : Packet (A.branches b).inverse ℓ,
      ∃ Q : Y →L[ℝ] Source (A.branches b).inverse ℓ,
        (centreDerivative (A.branches b).inverse Z).comp Q = ContinuousLinearMap.id ℝ Y ∧
        ‖Q‖ ≤ M ∧
        (∀ y : Y, Q y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ∧
        ∀ x ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ,
          centreDerivative (A.branches b).inverse Z x = 0 → x = 0

/-- Weakest form: the same clauses only at the original packets of `A` (for `ℓ ≥ A.neck`). -/
def UniformSliceInverseAtOriginalPackets (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ) :
    Prop :=
  ∃ M > (0 : ℝ), ∃ N' : ℝ, ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : A.neck ≤ ℓ), N' ≤ ℓ →
      ∃ Q : Y →L[ℝ] Source (A.branches b).inverse ℓ,
        (centreDerivative (A.branches b).inverse (originalPacket A b ℓ h)).comp Q =
          ContinuousLinearMap.id ℝ Y ∧
        ‖Q‖ ≤ M ∧
        (∀ y : Y, Q y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ∧
        ∀ x ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ,
          centreDerivative (A.branches b).inverse (originalPacket A b ℓ h) x = 0 → x = 0

/-- One member and one neck: the isomorphism gives the right inverse into the slice. -/
theorem sliceInverse_of_sliceIsomorphism
    {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (Z : Packet (A.branches b).inverse ℓ) {M : ℝ}
    (hM : 0 < M)
    (hIso : ∃ e : ↥(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ≃L[ℝ] Y,
      (∀ x, e x = centreDerivative (A.branches b).inverse Z
        (x : Source (A.branches b).inverse ℓ)) ∧
      ∀ y : Y, ‖((e.symm y : ↥(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ)) :
        Source (A.branches b).inverse ℓ)‖ ≤ M * ‖y‖) :
    ∃ Q : Y →L[ℝ] Source (A.branches b).inverse ℓ,
      (centreDerivative (A.branches b).inverse Z).comp Q = ContinuousLinearMap.id ℝ Y ∧
      ‖Q‖ ≤ M ∧
      (∀ y : Y, Q y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ) ∧
      ∀ x ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ,
        centreDerivative (A.branches b).inverse Z x = 0 → x = 0 := by
  refine hIso.elim fun e hee ↦ ?_
  refine ⟨(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ).subtypeL.comp
        (e.symm : Y →L[ℝ] ↥(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ)),
    ContinuousLinearMap.ext fun y ↦ (hee.1 _).symm.trans (e.apply_symm_apply y),
    ContinuousLinearMap.opNorm_le_bound _ hM.le fun y ↦ hee.2 y,
    fun y ↦ (e.symm y).2, ?_⟩
  intro x hx hDx
  have h0 : e ⟨x, hx⟩ = 0 := (hee.1 ⟨x, hx⟩).trans hDx
  have h1 : (⟨x, hx⟩ : ↥(twoPhaseSlice (A.branches b).inverse (Csl b) ℓ)) = 0 :=
    e.injective (h0.trans (map_zero e).symm)
  exact congrArg Subtype.val h1

theorem UniformSliceIsomorphism.uniformSliceInverse
    {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (h : UniformSliceIsomorphism A hδ Csl) : UniformSliceInverse A hδ Csl := by
  obtain ⟨M, hM, N', hIso⟩ := h
  exact ⟨M, hM, N', fun b ℓ hℓ Z ↦
    sliceInverse_of_sliceIsomorphism (A := A) (hδ := hδ) (Csl := Csl) b ℓ Z hM (hIso b ℓ hℓ Z)⟩

theorem UniformSliceInverse.atOriginalPackets
    {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (h : UniformSliceInverse A hδ Csl) : UniformSliceInverseAtOriginalPackets A hδ Csl := by
  obtain ⟨M, hM, N', hInv⟩ := h
  exact ⟨M, hM, N', fun b ℓ hA hN ↦ hInv b ℓ hN (originalPacket A b ℓ hA)⟩

/-- A right inverse with range in the slice, injective derivative on the slice: range = slice. -/
theorem range_eq_twoPhaseSlice_of_injOn
    {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
    {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
    {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
    {I : TrineHeightGluingInverseFamily L R ψ B} {S : TrineHeightGluingSplicedSourceData I}
    {hδ : 0 ≤ δ} (C : TrinePhysicalTwoPhaseSlices I S hδ) {ℓ : ℝ} (Z : Packet I ℓ)
    (Q : Y →L[ℝ] Source I ℓ)
    (hDQ : (centreDerivative I Z).comp Q = ContinuousLinearMap.id ℝ Y)
    (hQS : ∀ y : Y, Q y ∈ twoPhaseSlice I C ℓ)
    (hInj : ∀ x ∈ twoPhaseSlice I C ℓ, centreDerivative I Z x = 0 → x = 0) :
    Q.range = twoPhaseSlice I C ℓ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    exact hQS y
  · intro s hs
    have hD : centreDerivative I Z (Q (centreDerivative I Z s)) = centreDerivative I Z s :=
      DFunLike.congr_fun hDQ _
    have hk : Q (centreDerivative I Z s) - s = 0 :=
      hInj _ (Submodule.sub_mem _ (hQS _) hs)
        (((centreDerivative I Z).map_sub _ _).trans (sub_eq_zero.mpr hD))
    exact ⟨centreDerivative I Z s, sub_eq_zero.mp hk⟩

/-! ## The coherent family -/

/-- The coherent local-S correction family `C`, chosen once over the complete finite carrier of `A`.
Its packets and offsets are by definition those of the original finite family (`originalPacket`,
`originalOffset`); the offset is moreover pinned down by `IsOriginalOffset` (`isOriginalOffset_unique`). -/
structure TrineCoherentCorrectionFamily (A : TrineHeightSourceGluingFiniteFamilyData D δ rate)
    (hδ : 0 ≤ δ)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ) where
  radius : ℝ
  radius_pos : 0 < radius
  bound : ℝ
  bound_pos : 0 < bound
  neck : ℝ
  original_neck_le : A.neck ≤ neck
  parameter_neck_le : A.parameter_neck ≤ neck
  slice_neck_le : ∀ b, (Csl b).neck ≤ neck
  right_inverse : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), neck ≤ ℓ →
    Y →L[ℝ] Source (A.branches b).inverse ℓ
  inverse_eq : ∀ b ℓ (h : neck ≤ ℓ),
    (centreDerivative (A.branches b).inverse
      (originalPacket A b ℓ (original_neck_le.trans h))).comp (right_inverse b ℓ h) =
      ContinuousLinearMap.id ℝ Y
  inverse_norm : ∀ b ℓ (h : neck ≤ ℓ), ‖right_inverse b ℓ h‖ ≤ bound
  inverse_range : ∀ b ℓ (h : neck ≤ ℓ),
    (right_inverse b ℓ h).range = twoPhaseSlice (A.branches b).inverse (Csl b) ℓ
  correction : ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), neck ≤ ℓ →
    Source (A.branches b).inverse ℓ
  correction_mem : ∀ b ℓ (h : neck ≤ ℓ),
    correction b ℓ h ∈ closedBall (0 : Source (A.branches b).inverse ℓ) radius
  correction_region : ∀ b ℓ (h : neck ≤ ℓ),
    correction b ℓ h ∈ (originalPacket A b ℓ (original_neck_le.trans h)).tube.region
  correction_range : ∀ b ℓ (h : neck ≤ ℓ), correction b ℓ h ∈ (right_inverse b ℓ h).range
  equation_zero : ∀ b ℓ (h : neck ≤ ℓ),
    offsetSection (A.branches b).inverse (originalPacket A b ℓ (original_neck_le.trans h))
      (originalOffset A b ℓ (original_neck_le.trans h)) (correction b ℓ h) = 0
  correction_norm : ∀ b ℓ (h : neck ≤ ℓ),
    ‖correction b ℓ h‖ ≤ (2 * bound * A.error_constant) * Real.exp (-(rate * ℓ))
  unique_in_range : ∀ b ℓ (h : neck ≤ ℓ),
    ∀ y ∈ closedBall (0 : Source (A.branches b).inverse ℓ) radius,
      y ∈ (right_inverse b ℓ h).range →
      offsetSection (A.branches b).inverse (originalPacket A b ℓ (original_neck_le.trans h))
        (originalOffset A b ℓ (original_neck_le.trans h)) y = 0 →
      y = correction b ℓ h
  continuous_carried : ∀ (b : TrineHeightBrokenConfigurations D)
    (a : Ici (A.source_data b).neck), neck ≤ (a : ℝ) →
    Continuous (fun ℓ : {ℓ : ((A.source_data b).gauges a).neighborhood //
        neck ≤ ((ℓ.1 : Ici (A.source_data b).neck) : ℝ)} ↦
      ((A.source_data b).sourceEquiv hδ a ℓ.1).symm
        (correction b ((ℓ.1 : Ici (A.source_data b).neck) : ℝ) ℓ.2))

namespace TrineCoherentCorrectionFamily

variable {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- The literal clause "range in the two-phase slice". -/
theorem right_inverse_mem_slice (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (h : C.neck ≤ ℓ) (y : Y) :
    C.right_inverse b ℓ h y ∈ twoPhaseSlice (A.branches b).inverse (Csl b) ℓ :=
  (C.inverse_range b ℓ h).le ⟨y, rfl⟩

/-- The source identifications start before the family threshold, for every member. -/
theorem source_neck_le (b : TrineHeightBrokenConfigurations D) :
    (A.source_data b).neck ≤ C.neck :=
  (A.source_neck_le b).trans C.parameter_neck_le

/-- The family's offset is the original offset of the selected packet. -/
theorem offset_isOriginal (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    IsOriginalOffset (A.branches b).inverse ℓ (originalOffset A b ℓ (C.original_neck_le.trans h)) :=
  originalOffset_isOriginal A b ℓ _

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
