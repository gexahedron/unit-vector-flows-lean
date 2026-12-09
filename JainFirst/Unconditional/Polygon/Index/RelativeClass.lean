module

public import JainFirst.Unconditional.Final.Native.NativeAnalysis
import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
import JainFirst.Floer.CompactStripShift
import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.CurvedAInfinity
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Unconditional.Final.Native.NativeAnalysis

/-!
# Index arithmetic on integral polygon classes

An integral Maslov evaluation and a single integer for each chord define an index
on the signed polygon classes. The intermediate chord cancels under insertion.
The cap formula still has to identify this expression with the native derivatives.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)

variable (maslov : PolygonClass (TopCat.of M) L →+ ℤ)
  (chordIndex : ∀ a b, D.Generators a b → ℤ)

/-- The fixed-domain index expression with one normalization for every chord. -/
def relativeClassIndex : RelativeIndexFunction D :=
  fun _ X x z B ↦ maslov B +
    ((∑ i, chordIndex (X i.castSucc) (X i.succ) (x i)) -
      chordIndex (X 0) (X (Fin.last _)) z)

private theorem sum_inputs_insert {A : Type*} [AddCommGroup A] {n : ℕ}
    (b : AInfinityBlock n) (w : Fin n → A) (y : A) :
    (∑ i, b.innerInputs w i) + (∑ i, b.replaceInputs w y i) =
      (∑ i, w i) + y := by
  have hinner : (∑ i, b.innerInputs w i) =
      ∑ i : Fin b.length, w (b.inputIndex (.inr (.inl i))) := by
    exact Finset.sum_congr rfl fun i _ ↦ b.innerInputs_eq w i
  have houter : (∑ i, b.replaceInputs w y i) =
      (∑ i : Fin b.start, w (b.inputIndex (.inl i))) + y +
        ∑ i : Fin b.tail, w (b.inputIndex (.inr (.inr i))) := by
    rw [← (Fin.oneSlotEquiv b.start b.tail).sum_comp]
    simp only [AInfinityBlock.replaceInputs_eq,
      Equiv.symm_apply_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.sum_unique]
    abel
  rw [hinner, houter, ← b.inputIndex.sum_comp]
  simp only [Fintype.sum_sum_type]
  abel

variable {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The fixed-domain index of a sum of classes at a breaking is the sum of the two indices.
The same integer for the intermediate chord occurs once with each sign. -/
theorem relativeClassIndex_insert (b : AInfinityBlock n)
    (y : D.Generators (b.innerPath X 0) (b.innerPath X (Fin.last b.length)))
    (innerClass outerClass : PolygonClass (TopCat.of M) L) :
    relativeClassIndex D maslov chordIndex n X x z (innerClass + outerClass) =
      relativeClassIndex D maslov chordIndex _ (b.innerPath X) (b.innerTuple X x) y innerClass +
      relativeClassIndex D maslov chordIndex _ (b.outerPath X) (b.replaceTuple X x y)
        (b.outerOutput X z) outerClass := by
  let w (i : Fin n) := chordIndex (X i.castSucc) (X i.succ) (x i)
  let mid := chordIndex (b.innerPath X 0) (b.innerPath X (Fin.last b.length)) y
  let out := chordIndex (X 0) (X (Fin.last n)) z
  have hinner := b.map_innerTuple X chordIndex x
  have houter := b.map_replaceTuple X chordIndex x y
  unfold relativeClassIndex
  rw [map_add, hinner, houter, b.map_outerOutput X chordIndex z]
  change maslov innerClass + maslov outerClass + ((∑ i, w i) - out) =
    maslov innerClass + ((∑ i, b.innerInputs w i) - mid) +
      (maslov outerClass + ((∑ i, b.replaceInputs w mid i) - out))
  have h := sum_inputs_insert b w mid
  omega

/-- Attaching a disc changes the index by the evaluation on that disc alone. -/
theorem relativeClassIndex_attachDisc (B : PolygonClass (TopCat.of M) L)
    (a : O) (β : DiscClass (L a)) :
    relativeClassIndex D maslov chordIndex n X x z (B + PolygonClass.disc (X := TopCat.of M) L a β) =
      relativeClassIndex D maslov chordIndex n X x z B +
        maslov (PolygonClass.disc (X := TopCat.of M) L a β) := by
  unfold relativeClassIndex
  rw [map_add]
  abel

/-- The expected fixed-domain parity from the prescribed generator degrees. -/
abbrev endDegreeParity : ZMod 2 :=
  (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) -
    D.degree (X 0) (X (Fin.last n)) z

/-- Extend an integral formula with the required parity on arbitrary signed classes.
The correction vanishes wherever the formula already has the geometric parity. -/
def parityNormalizedClassIndex : RelativeIndexFunction D :=
  fun _ X x z B ↦
    let j := relativeClassIndex D maslov chordIndex _ X x z B
    j + ((endDegreeParity D X x z - (j : ZMod 2)).val : ℤ)

theorem parityNormalizedClassIndex_mod_two (B : PolygonClass (TopCat.of M) L) :
    (parityNormalizedClassIndex D maslov chordIndex n X x z B : ZMod 2) =
      endDegreeParity D X x z := by
  rw [parityNormalizedClassIndex, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  abel

theorem parityNormalizedClassIndex_eq (B : PolygonClass (TopCat.of M) L)
    (h : (relativeClassIndex D maslov chordIndex n X x z B : ZMod 2) = endDegreeParity D X x z) :
    parityNormalizedClassIndex D maslov chordIndex n X x z B =
      relativeClassIndex D maslov chordIndex n X x z B := by
  simp [parityNormalizedClassIndex, h]

/-- Attaching an even-Maslov disc preserves the correction for every signed class. -/
theorem parityNormalizedClassIndex_attachDisc (B : PolygonClass (TopCat.of M) L)
    (a : O) (β : DiscClass (L a))
    (hμ : (maslov (PolygonClass.disc (X := TopCat.of M) L a β) : ZMod 2) = 0) :
    parityNormalizedClassIndex D maslov chordIndex n X x z
      (B + PolygonClass.disc (X := TopCat.of M) L a β) =
      parityNormalizedClassIndex D maslov chordIndex n X x z B +
        maslov (PolygonClass.disc (X := TopCat.of M) L a β) := by
  let β' : PolygonClass (TopCat.of M) L := PolygonClass.disc (X := TopCat.of M) L a β
  let i := relativeClassIndex D maslov chordIndex n X x z
  let p := endDegreeParity D X x z
  have h : i (B + β') = i B + maslov β' :=
    relativeClassIndex_attachDisc D maslov chordIndex X x z B a β
  change i (B + β') + ((p - (i (B + β') : ZMod 2)).val : ℤ) =
    i B + ((p - (i B : ZMod 2)).val : ℤ) + maslov β'
  rw [h, Int.cast_add, show (maslov β' : ZMod 2) = 0 from hμ, add_zero]
  abel

/-- The prescribed parities add under insertion with literally matching chord labels. -/
private theorem endDegreeParity_insert (b : AInfinityBlock n)
    (y : D.Generators (b.innerPath X 0) (b.innerPath X (Fin.last b.length))) :
    endDegreeParity D X x z =
      endDegreeParity D (b.innerPath X) (b.innerTuple X x) y +
      endDegreeParity D (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z) := by
  let w (i : Fin n) := D.degree (X i.castSucc) (X i.succ) (x i)
  let mid := D.degree (b.innerPath X 0) (b.innerPath X (Fin.last b.length)) y
  let out := D.degree (X 0) (X (Fin.last n)) z
  simp only [endDegreeParity, b.map_innerTuple X (fun a b g ↦ D.degree a b g) x,
    b.map_replaceTuple X (fun a b g ↦ D.degree a b g) x y,
    b.map_outerOutput X (fun a b g ↦ D.degree a b g) z]
  change (∑ i, w i) - out =
    (∑ i, b.innerInputs w i) - mid + ((∑ i, b.replaceInputs w mid i) - out)
  rw [sub_add_sub_comm, sum_inputs_insert]
  abel

/-- The correction vanishes on the two levels and on their glued class
when the levels have their geometric parities. -/
theorem parityNormalizedClassIndex_insert (b : AInfinityBlock n)
    (y : D.Generators (b.innerPath X 0) (b.innerPath X (Fin.last b.length)))
    (innerClass outerClass : PolygonClass (TopCat.of M) L)
    (hinner : (relativeClassIndex D maslov chordIndex _ (b.innerPath X) (b.innerTuple X x) y
      innerClass : ZMod 2) = endDegreeParity D (b.innerPath X) (b.innerTuple X x) y)
    (houter : (relativeClassIndex D maslov chordIndex _ (b.outerPath X) (b.replaceTuple X x y)
      (b.outerOutput X z) outerClass : ZMod 2) =
        endDegreeParity D (b.outerPath X) (b.replaceTuple X x y) (b.outerOutput X z)) :
    parityNormalizedClassIndex D maslov chordIndex n X x z (innerClass + outerClass) =
      parityNormalizedClassIndex D maslov chordIndex _ (b.innerPath X) (b.innerTuple X x) y innerClass +
      parityNormalizedClassIndex D maslov chordIndex _ (b.outerPath X) (b.replaceTuple X x y)
        (b.outerOutput X z) outerClass := by
  have hadd := relativeClassIndex_insert D maslov chordIndex X x z b y innerClass outerClass
  have hp : (relativeClassIndex D maslov chordIndex n X x z (innerClass + outerClass) : ZMod 2) =
      endDegreeParity D X x z := by
    rw [hadd, Int.cast_add, hinner, houter, ← endDegreeParity_insert D X x z b y]
  rw [parityNormalizedClassIndex_eq D maslov chordIndex X x z _ hp,
    parityNormalizedClassIndex_eq D maslov chordIndex _ _ _ _ hinner,
    parityNormalizedClassIndex_eq D maslov chordIndex _ _ _ _ houter]
  exact hadd

/-- An even integral Maslov evaluation leaves the degree prescribed by the chord ends. -/
theorem relativeClassIndex_mod_two (hmaslov : ∀ B, (maslov B : ZMod 2) = 0)
    (hchord : ∀ a b c, (chordIndex a b c : ZMod 2) = D.degree a b c)
    (B : PolygonClass (TopCat.of M) L) :
    (relativeClassIndex D maslov chordIndex n X x z B : ZMod 2) =
      (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) - D.degree (X 0) (X (Fin.last n)) z := by
  simp only [relativeClassIndex, Int.cast_add, Int.cast_sub, Int.cast_sum, hmaslov, hchord, zero_add]

private theorem stationary_end_data (a b : O)
    (input output : D.Generators a b) (u : Strip input output) (hu : ¬ u.Nonstationary) :
    input = output ∧ stripClassWithLabels D a b u = 0 := by
  have hm : u.map = output.val.comp ContinuousMap.snd := by
    apply compactStripMap_ext
    intro s t
    have h := u.stripMap_eq_chord_of_not_nonstationary hu true (s, (t : ℝ))
    simpa only [stripMap, ite_true, chordParameter, Set.projIcc_val, ContinuousMap.comp_apply,
      ContinuousMap.snd_apply] using h
  have hend : input = output := Subtype.ext (ContinuousMap.ext fun t ↦ by
    simpa only [hm, ContinuousMap.comp_apply, ContinuousMap.snd_apply] using (u.atInput t).symm)
  have hclass : stripClassWithLabels D a b u = 0 := by
    rw [← signedSquareClass_eq_stripClassWithLabels]
    exact signedSquareClass_eq_zero_of_stationary L a b u.map u.atLower u.atUpper output.val
      (fun s t ↦ DFunLike.congr_fun hm (s, t))
  exact ⟨hend, hclass⟩

/-- The stationary case of the comparison with the full-state strip derivative.
Its signed square is zero and its input and output are the same chord. -/
theorem relativeClassIndex_realized_of_stationary
    (branes : O → BraneData I M) {δ : ℝ} (a b : O)
    {hform : form.IsNondegenerate} {flow : ℝ → M → M} {gap : D.Generators a b → ℝ}
    (hpair : PairRegularityAcceptance (D.pairData a b) hform (branes a) (branes b) 4 δ flow gap)
    (input output : D.Generators a b) (u : Strip input output) (hu : ¬ u.Nonstationary) :
    ∃ c : StripSectionChart (D.pairData a b) input output 4 δ,
      c.SectionRealized (D.pairData a b) input output (branes a) (branes b) ∧
      ∃ w ∈ c.core, c.map w = u.map ∧ c.sectionMap w = 0 ∧
        (fderiv ℝ c.sectionMap w).IsFredholm ∧ (fderiv ℝ c.sectionMap w).index =
          relativeClassIndex D maslov chordIndex 1 ![a, b] (unaryInputs D a b input) output
            (stripClassWithLabels D a b u) := by
  obtain ⟨hend, hclass⟩ := stationary_end_data D a b input output u hu
  have hindex : relativeClassIndex D maslov chordIndex 1 ![a, b] (unaryInputs D a b input) output
      (stripClassWithLabels D a b u) = 0 := by
    rw [hclass, hend]
    simp only [relativeClassIndex, map_zero, Fin.sum_univ_one, zero_add]
    exact sub_self _
  unfold PairRegularityAcceptance at hpair
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hstationary⟩ := hpair
  obtain ⟨c, hc, w, hw, hmap, hzero, -, hFred, -, hidx⟩ := hstationary input output u hu
  exact ⟨c, hc, w, hw, hmap, hzero, hFred, hidx.trans hindex.symm⟩

/-- The polygon and nonstationary strip comparisons complete the relative index contract.
Pair regularity supplies the stationary derivative. -/
theorem relativeIndexContract_of_classIndex
    (μ : ∀ a, DiscClass (L a) → ℤ) (branes : O → BraneData I M) {δ : ℝ}
    {hform : form.IsNondegenerate} {flow : O → O → ℝ → M → M}
    {gap : ∀ a b, D.Generators a b → ℝ}
    (charts : PolygonChartFamily D)
    (hpair : ∀ a b, PairRegularityAcceptance (D.pairData a b) hform (branes a) (branes b)
      4 δ (flow a b) (gap a b))
    (hmaslov : ∀ B, (maslov B : ZMod 2) = 0)
    (hchord : ∀ a b c, (chordIndex a b c : ZMod 2) = D.degree a b c)
    (hdisc : ∀ a β, maslov (PolygonClass.disc (X := TopCat.of M) L a β) = μ a β)
    (hpolygon : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      ∀ c ∈ charts n hn X x z, ∀ b (hb : b ∈ c.region) (hz : c.sectionMap b = 0),
        ((fderiv ℝ c.sectionMap b).comp (ContinuousLinearMap.inl ℝ
          (PolygonW1p c.normData c.reference c.planes 4) (Fin (n - 2) → ℝ))).index =
          relativeClassIndex D maslov chordIndex n X x z
            (D.configurationClass X x z (c.represent ⟨b, hb, hz⟩)))
    (hstrip : ∀ (a b : O) (input output : D.Generators a b) (u : Strip input output), u.Nonstationary →
      ∃ c : StripSectionChart (D.pairData a b) input output 4 δ,
        c.SectionRealized (D.pairData a b) input output (branes a) (branes b) ∧
        ∃ w ∈ c.core, c.map w = u.map ∧ c.sectionMap w = 0 ∧
          (fderiv ℝ c.sectionMap w).IsFredholm ∧ (fderiv ℝ c.sectionMap w).index =
            relativeClassIndex D maslov chordIndex 1 ![a, b] (unaryInputs D a b input) output
              (stripClassWithLabels D a b u)) :
    RelativeIndexContract D μ branes δ charts (relativeClassIndex D maslov chordIndex) := by
  unfold RelativeIndexContract
  refine ⟨hpolygon, ?_, ?_, ?_, ?_⟩
  · intro a b input output u
    by_cases hu : u.Nonstationary
    · exact hstrip a b input output u hu
    · exact relativeClassIndex_realized_of_stationary D maslov chordIndex branes a b
        (hpair a b) input output u hu
  · intro n _ X x z B
    exact relativeClassIndex_mod_two D maslov chordIndex X x z hmaslov hchord B
  · intro n X x z p
    rw [Floer.V2.positiveBrokenClass]
    exact relativeClassIndex_insert D maslov chordIndex X x z p.1 p.2.1 _ _
  · intro n _ X x z B a β
    rw [relativeClassIndex_attachDisc, hdisc]

/-- The exact comparisons on native zeros, together with parity on realized
moduli classes, give the contract on all signed classes. In particular the
required breaking law holds on the actual positive broken buildings. -/
theorem relativeIndexContract_of_parityNormalizedClassIndex
    (μ : ∀ a, DiscClass (L a) → ℤ) (branes : O → BraneData I M) {δ : ℝ}
    {hform : form.IsNondegenerate} {flow : O → O → ℝ → M → M}
    {gap : ∀ a b, D.Generators a b → ℝ}
    (charts : PolygonChartFamily D)
    (hpair : ∀ a b, PairRegularityAcceptance (D.pairData a b) hform (branes a) (branes b)
      4 δ (flow a b) (gap a b))
    (hdisc : ∀ a β, maslov (PolygonClass.disc (X := TopCat.of M) L a β) = μ a β)
    (heven : ∀ a β, (μ a β : ZMod 2) = 0)
    (hpolygon : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      ∀ c ∈ charts n hn X x z, ∀ b (hb : b ∈ c.region) (hz : c.sectionMap b = 0),
        let B := D.configurationClass X x z (c.represent ⟨b, hb, hz⟩)
        ((fderiv ℝ c.sectionMap b).comp (ContinuousLinearMap.inl ℝ
          (PolygonW1p c.normData c.reference c.planes 4) (Fin (n - 2) → ℝ))).index =
          relativeClassIndex D maslov chordIndex n X x z B)
    (hstrip : ∀ (a b : O) (input output : D.Generators a b) (u : Strip input output), u.Nonstationary →
      let B := stripClassWithLabels D a b u
      (∃ c : StripSectionChart (D.pairData a b) input output 4 δ,
        c.SectionRealized (D.pairData a b) input output (branes a) (branes b) ∧
        ∃ w ∈ c.core, c.map w = u.map ∧ c.sectionMap w = 0 ∧
          (fderiv ℝ c.sectionMap w).IsFredholm ∧ (fderiv ℝ c.sectionMap w).index =
            relativeClassIndex D maslov chordIndex 1 ![a, b] (unaryInputs D a b input) output B) ∧
        (relativeClassIndex D maslov chordIndex 1 ![a, b] (unaryInputs D a b input) output B : ZMod 2) =
          endDegreeParity D ![a, b] (unaryInputs D a b input) output)
    (hmod : ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (q : D.Moduli X x z),
      (relativeClassIndex D maslov chordIndex n X x z (D.moduliClass X x z q) : ZMod 2) =
        endDegreeParity D X x z) :
    RelativeIndexContract D μ branes δ charts (parityNormalizedClassIndex D maslov chordIndex) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn X x z c hc b hb hz
    let v := c.represent ⟨b, hb, hz⟩
    have hp : (relativeClassIndex D maslov chordIndex n X x z (D.configurationClass X x z v) : ZMod 2) =
        endDegreeParity D X x z :=
      hmod n (by omega) X x z (moduliPoint D X x z v)
    rw [parityNormalizedClassIndex_eq D maslov chordIndex X x z _ hp]
    exact hpolygon n hn X x z c hc b hb hz
  · intro a b input output u
    by_cases hu : u.Nonstationary
    · obtain ⟨⟨c, hc, w, hw, hmap, hzero, hF, hi⟩, hp⟩ := hstrip a b input output u hu
      exact ⟨c, hc, w, hw, hmap, hzero, hF, hi.trans
        (parityNormalizedClassIndex_eq D maslov chordIndex _ _ _ _ hp).symm⟩
    · obtain ⟨c, hc, w, hw, hmap, hzero, hF, hi⟩ :=
        relativeClassIndex_realized_of_stationary D maslov chordIndex branes a b
          (hpair a b) input output u hu
      obtain ⟨hio, hB⟩ := stationary_end_data D a b input output u hu
      have hp : (relativeClassIndex D maslov chordIndex 1 ![a,b] (unaryInputs D a b input) output
          (stripClassWithLabels D a b u) : ZMod 2) =
          endDegreeParity D ![a,b] (unaryInputs D a b input) output := by
        rw [hB, hio]
        simp [relativeClassIndex, endDegreeParity, unaryInputs]
      exact ⟨c, hc, w, hw, hmap, hzero, hF, hi.trans
        (parityNormalizedClassIndex_eq D maslov chordIndex _ _ _ _ hp).symm⟩
  · intro n _ X x z B
    exact parityNormalizedClassIndex_mod_two D maslov chordIndex X x z B
  · intro n X x z p
    rw [Floer.V2.positiveBrokenClass]
    exact parityNormalizedClassIndex_insert D maslov chordIndex X x z p.1 p.2.1 _ _
      (hmod _ (Nat.pos_of_ne_zero p.2.2.1.property) _ _ _ _)
      (hmod _ (Nat.pos_of_ne_zero p.2.2.2.property) _ _ _ _)
  · intro n _ X x z B a β
    rw [parityNormalizedClassIndex_attachDisc D maslov chordIndex X x z B a β (by rw [hdisc, heven]),
      hdisc]

end JainFirst.Unconditional.Final.Native
