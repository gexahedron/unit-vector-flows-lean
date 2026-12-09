module

public import JainFirst.Unconditional.Polygon.Torus.DartDecayingFrame
public import JainFirst.Unconditional.Polygon.Torus.RegularityReduction
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# The torus frame input from the constant darts and the zero sets (gate2-torus2, assembly)

`torusFrameInput_of_constantDarts_of_zeroSets`: for a torus pair, `TorusFrameInput G φ X Y`
(hence `TorusStripRegularity G φ` through `torusStripRegularity_of_frameInput`) follows from two
remaining geometric inputs, both stated as exact Lean propositions:

* `TorusDartZeroSets G φ X Y` (package G7): for every strip and dart, either the `s`-derivative of
  the dart factor vanishes on the whole open strip (constant dart), or its zero set in the open
  strip is Lebesgue null;
* `TorusConstantDartFrames G φ X Y` (packages G5 for constant darts and G8): every constant dart of
  every strip carries an angled frame of the literal linearization whose two vectors span the
  `d`-th factor of the native frame almost everywhere (`DartSpans`).

Everything else is proved: the decaying frames of the nonconstant darts (G1–G6:
`exists_dartDecayingFrame`, with the decay rate in `(δ⋆, gap)` from the chord decay clause of
`HeightWeightFacts` at `δ⋆`), their dartwise spanning wherever `∂ₛu_d ≠ 0`
(`dartSpans_dartFrame`, from `Jᵃ² = −1` on the sphere factor), and the passage from dartwise to
total spanning through the native frame `S.frame 0 z`.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Jets" => RoundGraphSpatialJetFeatures E

/-- Two vectors span the `d`-th factor of the native frame at `z`: every covector killing them
kills the frame image of every vector supported on dart `d`. -/
@[expose] def DartSpans {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := P) δ planes) (z : Point) (d : D) (v w : Fibre) : Prop :=
  ∀ ℓ : Fibre →L[ℝ] ℝ, ℓ v = 0 → ℓ w = 0 → ∀ a : EuclideanSpace ℝ (Fin 2),
    ℓ (S.frame 0 z (by classical exact (Pi.single d a : Fibre))) = 0

/-- Two vectors spanning a real plane with a complex structure. -/
theorem eq_zero_of_complexPair (j : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hj : ∀ x, j (j x) = -x) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0)
    (ℓ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) (h1 : ℓ a = 0) (h2 : ℓ (j a) = 0) (b) : ℓ b = 0 := by
  have hli : LinearIndependent ℝ ![a, j a] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hj' : s • j a - t • a = 0 := by
      have := congrArg j hst
      rw [map_add, map_smul, map_smul, hj, map_zero] at this
      rw [sub_eq_add_neg, ← smul_neg, add_comm]
      exact (by rw [add_comm] at this; exact this)
    have hsq : (s ^ 2 + t ^ 2) • a = 0 := by
      have e1 : s • (s • a + t • j a) - t • (s • j a - t • a) = (s ^ 2 + t ^ 2) • a := by
        simp only [smul_add, smul_sub, smul_smul]
        module
      rw [← e1, hst, hj', smul_zero, smul_zero, sub_zero]
    have hs2 : s ^ 2 + t ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right ha
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg t]
  have hspan : Submodule.span ℝ (range ![a, j a]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hb : b ∈ Submodule.span ℝ (range ![a, j a]) := hspan ▸ Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ ↦ ℓ x = 0) ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact h1
    · exact h2
  · exact map_zero ℓ
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)
  (T : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

private theorem closedStrip_mem_nhds₈ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

/-- A tube read of an inclusion tangent is its native frame image. -/
theorem tubeRead_inclusion_strip (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {z : Point} (hz : z ∈ closedStrip) (x : Fibre) :
    tubeRead G φ u T z (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map z) x) =
      S.frame 0 z x := by
  have hpt : stripMap (S.map 0) z = stripMap u.map z := by rw [hMap]
  have key : ∀ (p p' : P) (_ : p = p') (y : Fibre),
      mfderiv Iₛ Iₐ (sphereProductInclusion D) p y = mfderiv Iₛ Iₐ (sphereProductInclusion D) p' y := by
    intro p p' h y
    subst h
    rfl
  rw [← key _ _ hpt]
  exact tubeRead_inclusion G φ u T S hTube hz x

/-- **Dartwise spanning of the dart frame** wherever `∂ₛu_d ≠ 0`. -/
theorem dartSpans_dartFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {z : Point} (hz : z ∈ openStrip) (d : D)
    (hd : fderiv ℝ (stripAmbient u.map) z (1, 0) d ≠ 0) :
    DartSpans S z d (sFrame G φ u T d z) (tFrame G φ u T d z) := by
  classical
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hN := closedStrip_mem_nhds₈ hz
  have hmw : mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip z =
      mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z := mfderivWithin_of_mem_nhds hN
  let v : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0)
  let w : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (0, 1) -
    (sphereProductForm D).hamiltonianVectorField
      (sphereProductHeight (roundGraphHeightAxes G φ X Y)) (stripMap u.map z)
  have hs : sFrame G φ u T d z = S.frame 0 z (Pi.single d (v d) : Fibre) := by
    unfold sFrame
    rw [sField_eq_inclusion G φ u d hzC, hmw]
    exact tubeRead_inclusion_strip G φ u T S hTube hMap hzC _
  have ht : tFrame G φ u T d z = S.frame 0 z (Pi.single d (w d) : Fibre) := by
    unfold tFrame
    rw [tField_eq_inclusion G φ u d hzC, hmw]
    exact tubeRead_inclusion_strip G φ u T S hTube hMap hzC _
  have hJw : w d = TiltedTorus.sphereStructure (stripMap u.map z d) (v d) := by
    have heq := u.equation z hz
    have hVF : (sphereProductForm D).hamiltonianVectorField
        (fun q ↦ (roundGraphHeightPairData G φ X Y).hamiltonian (z.2, q)) (stripMap u.map z) =
        (sphereProductForm D).hamiltonianVectorField
          (sphereProductHeight (roundGraphHeightAxes G φ X Y)) (stripMap u.map z) :=
      congrFun (congrFun (roundGraphHeightPairData_vectorField G φ X Y) z.2) (stripMap u.map z)
    unfold stripTimeDerivative at heq
    rw [hVF, roundGraphHeightPairData_complexStructure] at heq
    have hv : v = -(potentialProductStructure D).toEndomorphism (stripMap u.map z) w :=
      eq_neg_of_add_eq_zero_left heq
    have hJ : (potentialProductStructure D).toEndomorphism (stripMap u.map z) v = w := by
      rw [hv, map_neg]
      change -(potentialProductStructure D (stripMap u.map z)
        (potentialProductStructure D (stripMap u.map z) w)) = w
      rw [(potentialProductStructure D).apply_apply, neg_neg]
    rw [← hJ]
    exact JainFirst.Native.Slice.Block.productStructure_apply _ v d
  have ha : v d ≠ 0 := by
    intro h0
    apply hd
    rw [fderiv_stripAmbient u.smooth hz, sphereProductInclusion_mfderiv_apply]
    change mvfderiv (𝓡 2) ((↑) : UnitSphere → Vec3) (stripMap u.map z d) (v d) = 0
    rw [h0, map_zero]
  intro ℓ hℓ1 hℓ2 b
  rw [hs] at hℓ1
  rw [ht, hJw] at hℓ2
  let ℓ' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ ℓ (S.frame 0 z (Pi.single d a : Fibre))
      map_add' := fun a a' ↦ by
        rw [Pi.single_add, map_add, map_add]
      map_smul' := fun c a ↦ by
        rw [Pi.single_smul, map_smul, map_smul]
        rfl }
  let j : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ TiltedTorus.sphereStructure (stripMap u.map z d) x
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ map_smul _ c x }
  have hj : ∀ x, j (j x) = -x := fun x ↦ TiltedTorus.sphereStructure.apply_apply _ x
  exact eq_zero_of_complexPair j hj ha ℓ' hℓ1 hℓ2 b

/-! ### The two remaining inputs and the reduction -/

local notation "pair₀" => roundGraphHeightPairData G φ
local notation "Label" => Option V2.Label
local notation "L" X:max => V2.decoratedLabels G X
local notation "B" X:max => NativeInterface.V2.graphBranes G φ (V2.decoration X)

/-- **Remaining input G7 (zero sets).** For every strip of `pair₀ X Y` and every dart, either the
`s`-derivative of the dart factor vanishes on the open strip, or its zero set is null. -/
@[expose] def TorusDartZeroSets (X Y : Label) : Prop :=
  ∀ (input output : HamiltonianChord (pair₀ X Y) (L X) (L Y))
    (u : Strip (pair₀ X Y) input output) (d : D),
    (∀ z ∈ openStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0) ∨
      volume {z : Point | z ∈ openStrip ∧ fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0} = 0

/-- **Remaining input G5c/G8 (constant darts).** For every nonstationary strip of `pair₀ X Y`,
every spatial chart datum and every constant dart, an angled frame of the literal linearization
spans the dart factor of the native frame almost everywhere. -/
@[expose] def TorusConstantDartFrames (X Y : Label) : Prop :=
  ∀ (input output : HamiltonianChord (pair₀ X Y) (L X) (L Y))
    (u : Strip (pair₀ X Y) input output), u.Nonstationary →
  ∀ (T : StripProductTransport
      (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))),
    (∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate
        (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d)
      (T.coords d).matrix) →
  ∀ (b : Point →ᵇ Jets),
    (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z) →
  ∀ (S : SpatialStripTube Iₛ (M := P) (selectedWeight G φ)
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (pair₀ X Y).complexStructure) (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ
      (HeightGraphStripMap.ofStrip G X Y u) (pair₀ X Y).complexStructure)
      (U ×ˢ Metric.ball (0 : Fibre) S.radius)),
    b ∈ boundedCompositionDomain U →
    S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T →
    S.map 0 = u.map →
    (S.spatialSectionChart b U hU _ _ hG hF (pair₀ X Y) input output).SectionRealized
      (pair₀ X Y) input output (B X) (B Y) →
    ∀ d : D, (∀ z ∈ openStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0) →
      ∃ A : AngledFrame (S.spatialLinearization b U hU _ _ hG hF),
        ∀ᵐ z ∂μStrip, DartSpans S z d (A.σ z) (A.τ z)

private theorem openStrip_measurable₈ : MeasurableSet (openStrip : Set Point) :=
  (isOpen_Ioo.preimage continuous_snd).measurableSet

/-- **The torus frame input from the two remaining inputs.** -/
theorem torusFrameInput_of_constantDarts_of_zeroSets {X Y : Label}
    (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus)
    (hA : TorusConstantDartFrames G φ X Y) (hZ : TorusDartZeroSets G φ X Y) :
    TorusFrameInput G φ X Y := by
  classical
  intro input output u hu T hCert b hJet S U hU hG hF hBg hTube hMap hReal
  have hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈
          roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T side s ↔
        (B (if side then Y else X)).TangentAt (stripMap (S.map 0) (s, if side then 1 else 0)) x := by
    rcases hReal with ⟨_, _, _, _, _, _, _, _, _, _, hLower, hUpper, _, _, _⟩
    intro side s x
    cases side
    · exact hLower 0 S.zero_mem_core s x
    · exact hUpper 0 S.zero_mem_core s x
  obtain ⟨gap, hgap, hdec⟩ := (selectedWeight_heightWeightFacts G φ).2.2.2.2.2.2.2.1
  obtain ⟨rate, hδr, -, hasym⟩ := (hdec X Y input output).exists_rate
  have hδ := selectedWeight_pos G φ
  obtain ⟨C, hC⟩ := exists_stripAmbient_s_decay G φ u (hδ.trans hδr) (hasym u)
    (hgap X Y input).2.1 (hgap X Y output).2.1
  let Cst : D → Prop := fun d ↦ ∀ z ∈ openStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) d = 0
  have hFr : ∀ i : {d : D // ¬ Cst d}, ∃ F : DecayingFrame (S.spatialLinearization b U hU _ _ hG hF),
      F.σ = sFrame G φ u T i.1 ∧ F.τ = tFrame G φ u T i.1 := fun i ↦
    exists_dartDecayingFrame G φ u T hX hY b hJet S U hU hG hF hBg hTube hMap hTrace i.1 hδr hC
  choose Fr hFrσ using hFr
  have hAg : ∀ j : {d : D // Cst d}, ∃ A : AngledFrame (S.spatialLinearization b U hU _ _ hG hF),
      ∀ᵐ z ∂μStrip, DartSpans S z j.1 (A.σ z) (A.τ z) := fun j ↦
    hA input output u hu T hCert b hJet S U hU hG hF hBg hTube hMap hReal j.1 j.2
  choose Ag hAgs using hAg
  refine ⟨{d : D // ¬ Cst d}, {d : D // Cst d}, inferInstance, inferInstance, Fr, Ag, ?_⟩
  have hnull : ∀ i : {d : D // ¬ Cst d},
      ∀ᵐ z ∂μStrip, fderiv ℝ (stripAmbient u.map) z (1, 0) i.1 ≠ 0 := by
    intro i
    rcases hZ input output u i.1 with h | h
    · exact absurd h i.2
    · rw [ae_iff, Measure.restrict_apply' openStrip_measurable₈]
      refine measure_mono_null (fun z hz ↦ ?_) h
      exact ⟨hz.2, not_not.mp hz.1⟩
  filter_upwards [ae_all_iff.2 hnull, ae_all_iff.2 hAgs, ae_restrict_mem openStrip_measurable₈]
    with z hzN hzA hz
  intro ℓ hF' hA'
  have hsingle : ∀ (d : D) (a : EuclideanSpace ℝ (Fin 2)),
      ℓ (S.frame 0 z (Pi.single d a : Fibre)) = 0 := by
    intro d a
    by_cases hd : Cst d
    · exact hzA ⟨d, hd⟩ ℓ (hA' ⟨d, hd⟩).1 (hA' ⟨d, hd⟩).2 a
    · have hsp := dartSpans_dartFrame G φ u T S hTube hMap hz d (hzN ⟨d, hd⟩)
      have h1 := (hF' ⟨d, hd⟩).1
      have h2 := (hF' ⟨d, hd⟩).2
      rw [(hFrσ ⟨d, hd⟩).1] at h1
      rw [(hFrσ ⟨d, hd⟩).2] at h2
      exact hsp ℓ h1 h2 a
  ext y
  have hy : y = S.frame 0 z ((S.frame 0 z).symm y) := ((S.frame 0 z).apply_symm_apply y).symm
  rw [hy, zero_apply]
  let x : Fibre := (S.frame 0 z).symm y
  have hx : (x : Fibre) = ∑ d, (Pi.single d (x d) : Fibre) := (Finset.univ_sum_single x).symm
  change ℓ (S.frame 0 z x) = 0
  rw [hx, map_sum, map_sum]
  exact Finset.sum_eq_zero fun d _ ↦ hsingle d (x d)

/-- **`TorusStripRegularity` from the two remaining inputs** on the four torus pairs
(intermediate: `TorusConstantDartFrames` and `TorusDartZeroSets` are OPEN). -/
theorem torusStripRegularity_of_constantDarts_of_zeroSets
    (hA : ∀ X Y : Label, V2.decoration X = .torus → V2.decoration Y = .torus →
      TorusConstantDartFrames G φ X Y)
    (hZ : ∀ X Y : Label, V2.decoration X = .torus → V2.decoration Y = .torus →
      TorusDartZeroSets G φ X Y) :
    TorusStripRegularity G φ :=
  torusStripRegularity_of_frameInput G φ fun X Y hX hY ↦
    torusFrameInput_of_constantDarts_of_zeroSets G φ hX hY (hA X Y hX hY) (hZ X Y hX hY)

end JainFirst.Unconditional.Polygon.Torus
