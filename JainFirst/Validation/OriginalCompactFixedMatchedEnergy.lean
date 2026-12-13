module

public import JainFirst.Unconditional.FixedContinuationChain.CompactChain
public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationFiniteness.Cancellation
public import JainFirst.Unconditional.ContinuationChordMatching.Compact
public import JainFirst.Floer.FixedTransitionLimit
public import JainFirst.Unconditional.ContinuationNearbyCoordinates.JetEndpointContract
import all JainFirst.Floer.FixedHamiltonianContinuation
import all JainFirst.Unconditional.ContinuationChordEnds.Families
import all JainFirst.Floer.StripClassCore
import all JainFirst.SquareThomWinding
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Unconditional.FixedContinuationEnergy.SignedClass
import all JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection

/-!
# Signed energy limit at a fixed compact comparison

Use the original ordered extraction. Only the curvature integral goes to
the central one by dominated convergence. The missing class is not set to
zero: the same endpoint derivative keys give its signed index debit.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open Bundle
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.StripCompactness
open JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationCollaredClass
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.ContinuationRemovable

open scoped TauCeti.ComplexManifold

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 128000
set_option maxRecDepth 4096

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

section Prism

variable {M : Type} [TopologicalSpace M] (L : Bool → Set M)

/-- A total function on paths, used only at the complete labelled ends.
The same full path uses the same homotopy at every occurrence. -/
private def prism (x : C(ChordInterval,M)) : PolygonClass (TopCat.of M) L := by
  classical
  exact if h : x 0 ∈ L false ∧ x 1 ∈ L true then
    signedSquareClass L false true (x.comp widthHomotopy)
      (fun s ↦ by simpa only [ContinuousMap.comp_apply,widthHomotopy_lower] using h.1)
      (fun s ↦ by simpa only [ContinuousMap.comp_apply,widthHomotopy_upper] using h.2)
    else 0

private theorem prism_at (F : C(Square,M)) (t : ChordInterval)
    (hl : ∀ s, F (s,0) ∈ L false) (hh : ∀ s, F (s,1) ∈ L true)
    (x : C(ChordInterval,M)) (he : ∀ r, F (t,r) = x r)
    (hf : ∀ s, (F.comp (squareEndParameterHomotopy widthHomotopy t)) (s,0) ∈ L false)
    (hg : ∀ s, (F.comp (squareEndParameterHomotopy widthHomotopy t)) (s,1) ∈ L true) :
    signedSquareClass L false true (F.comp (squareEndParameterHomotopy widthHomotopy t))
      hf hg = prism L x := by
  have hx : x 0 ∈ L false ∧ x 1 ∈ L true := by
    rw [← he 0,← he 1]
    exact ⟨hl t,hh t⟩
  have hp : F.comp (squareEndParameterHomotopy widthHomotopy t) = x.comp widthHomotopy :=
    ContinuousMap.ext fun z ↦ he (widthHomotopy z)
  unfold prism
  rw [dite_eq_left hx]
  exact signedClass_congr L false true hp hf hg
    (fun s ↦ by simpa only [ContinuousMap.comp_apply, widthHomotopy_lower] using hx.1)
    (fun s ↦ by simpa only [ContinuousMap.comp_apply, widthHomotopy_upper] using hx.2)

private theorem reparam_class (F : C(Square,M))
    (hl : ∀ s, F (s,0) ∈ L false) (hh : ∀ s, F (s,1) ∈ L true)
    {i o : C(ChordInterval,M)} (hi : ∀ t, F (1,t) = i t) (ho : ∀ t, F (0,t) = o t) :
    signedSquareClass L false true (reparam F)
        (fun s ↦ reparam_lower F s ▸ hl (lengthMap s))
        (fun s ↦ reparam_upper F s ▸ hh (lengthMap s)) =
      signedSquareClass L false true F hl hh + prism L i - prism L o := by
  let G := F.comp (squareLengthReparam lengthMap)
  have gl : ∀ s, G (s,0) ∈ L false := fun s ↦ hl (lengthMap s)
  have gh : ∀ s, G (s,1) ∈ L true := fun s ↦ hh (lengthMap s)
  have gi (t) : G (1,t) = i t := by change F (lengthMap 1,t) = _; rw [lengthMap_one,hi]
  have go (t) : G (0,t) = o t := by change F (lengthMap 0,t) = _; rw [lengthMap_zero,ho]
  refine (signedSquareClass_transverse_reparam_correction L false true G gl gh
    widthMap widthMap_zero widthMap_one widthHomotopy widthHomotopy_start widthHomotopy_finish
    widthHomotopy_lower widthHomotopy_upper).trans ?_
  rw [prism_at L G 1 gl gh i gi, prism_at L G 0 gl gh o go]
  exact congrArg (fun q ↦ q + prism L i - prism L o)
    (signedSquareClass_length_reparam L false true F hl hh lengthMap lengthMap_zero lengthMap_one)

end Prism

variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)
local notation "Form" => sphereProductForm (Dart E)
local notation "hForm" => sphereProductForm_isSymplectic (Dart E)
local notation "Model" => sphereProductModel (Dart E)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)

private def cost {L : Bool → Set Target} (A : PolygonClass (TopCat.of Target) L →ₗ[ℤ] ℝ)
    (P : StripData Form) (x : C(ChordInterval,Target)) : ℝ :=
  continuationEndIntegral (fun t y ↦ P.hamiltonian (t,y)) x + A (prism L x)

private theorem balance {L : Bool → Set Target} {A : PolygonClass (TopCat.of Target) L →ₗ[ℤ] ℝ}
    (ha : ReadsArea L Form A) {D : ContinuationData Form} {Pm Pp : StripData Form}
    {δ R : ℝ} (he : D.CylindricalEnds R (fun t y ↦ Pm.hamiltonian (t,y))
      (fun t y ↦ Pp.hamiltonian (t,y)))
    {i : HamiltonianChord Pp (L false) (L true)} {o : HamiltonianChord Pm (L false) (L true)}
    (u : ContinuationStrip D (fun _ ↦ L false) (fun _ ↦ L true) i.val o.val)
    (hj : ContinuationStripFullEndJets u δ) :
    u.energy = A (signedSquareClass L false true u.map u.atLower u.atUpper) +
      cost A Pp i.val - cost A Pm o.val + -curvatureTerm D u.map := by
  have heq := reparam_energy (a := false) (b := true) incl (hForm).isNondegenerate
    ha u i.property.2.2.1 o.property.2.2.1 hj he
    Pm.hamiltonian.contMDiff.continuous Pp.hamiltonian.contMDiff.continuous
  rw [reparam_class L u.map u.atLower u.atUpper (i := i.val) (o := o.val) u.atInput u.atOutput,
    map_sub,map_add] at heq
  unfold cost
  linarith only [heq]

private theorem autonomous_balance {L : Bool → Set Target}
    {A : PolygonClass (TopCat.of Target) L →ₗ[ℤ] ℝ} (ha : ReadsArea L Form A)
    {δ : ℝ} {P : StripData Form} (hjet : EndpointEndJets P (L false) (L true) δ)
    {i o : HamiltonianChord P (L false) (L true)} (w : Strip P i o) :
    w.energy = A (signedSquareClass L false true w.map w.atLower w.atUpper) +
      cost A P i.val - cost A P o.val := by
  have heq : ∀ z x, (ContinuationData.ofStripData P).hamiltonian (z,x) =
      P.hamiltonian (z.2,x) := fun _ _ ↦ rfl
  have he := Floer.ContinuationData.cylindricalEnds_of_fixed_hamiltonian
    (D := ContinuationData.ofStripData P) (K := fun t y ↦ P.hamiltonian (t,y)) heq 1
  have hj := fullEndJets_of_endpointSuppliers (sm := 0) (sp := 1) (input := i) (output := o)
    hjet hjet (ofStripData_exactOnStripData P _) (ofStripData_exactOnStripData P _)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) w.toContinuation
  have hc : curvatureTerm (ContinuationData.ofStripData P) w.toContinuation.map = 0 :=
    Floer.ContinuationData.integral_curvature_eq_zero_of_fixed_hamiltonian
      (K := fun t y ↦ P.hamiltonian (t,y)) (D := ContinuationData.ofStripData P)
      heq (stripMap w.toContinuation.map)
  have hw := balance ha (Pm := P) (Pp := P) (i := i) (o := o) he w.toContinuation hj
  rw [hc, neg_zero, add_zero] at hw
  exact hw

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  (F : CompactContinuationFamily (E := E) Pm Pp) (p : HilbertParameters) (δ : ℝ)

local notation "Labels" => stripLabels low.support high.support
local notation "EndData" => (fun d : Bool ↦ if d then Pp else Pm)

/-- At an index-zero source the signed difference of physical classes
has index minus the sum of the retained indices. The energy limit keeps
this entire debit. No exclusion of charges or bubbles, and no sign assumption on indices. -/
theorem compact_fixed_matched_energy [Nonempty (Dart E)] [SimplyConnectedSpace Target]
    (hl : low.Valid (hForm).isNondegenerate) (hh : high.Valid (hForm).isNondegenerate)
    (hL : Calibrated low) (hH : Calibrated high)
    {L₀ L₁ : Set Target} (h₀ : low.support = L₀) (h₁ : high.support = L₁)
    (hjN : EndpointEndJets Pm L₀ L₁ δ)
    (hjP : EndpointEndJets Pp L₀ L₁ δ)
    {input : HamiltonianChord Pp L₀ L₁}
    {output : HamiltonianChord Pm L₀ L₁}
    (u : ℕ → ContinuationStrip (F.family.data p) (fun _ ↦ L₀)
      (fun _ ↦ L₁) input.val output.val)
    {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ} {Fam : ContinuationCentreFamily Pred N}
    {S : OrderedCentreRefinement Fam} {δc δe B χ : ℝ} {Zc : Finset ℂ} {vc : Point → Target}
    (C : MatchedLevelChain EndData (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ (univ : Set Target)) u S δc δe B χ Zc vc)
    (hm : C.Matched)
    (hsrc : ∀ n, AtIndex (Z := Z) (family := F.family) (a := p) low high δ (u n) 0)
    (k : Fin (N+1) → ℤ)
    (hcentral : AtIndex (Z := Z) (family := F.family) (a := p)
      low high δ C.central.strip (k S.zeroIndex))
    (hauto : ∀ i (hi : i ≠ S.zeroIndex), AutonomousAt low high δ (C.level ⟨i,hi⟩).strip (k i)) :
    Tendsto (fun n ↦ (u (S.subsequence n)).energy) atTop
      (𝓝 ((∑ i, levelEnergy C i) - Real.pi * ((∑ i, k i) : ℤ))) := by
  subst L₀
  subst L₁
  obtain ⟨A,hA,hCal⟩ := pair_calibration low high (input.val chordStart) hl hh hL hH
  let edgeKey := fun d : Bool ↦ endKey (EndData d)
  let price := fun x : Bool × C(ChordInterval,Target) ↦ cost A (EndData x.1) x.2
  let tag := fun (d : Bool) (x : C(ChordInterval,Target)) ↦ (d,x)
  let src := fun n : ℕ ↦ signedSquareClass Labels false true (u (S.subsequence n)).map
    (u (S.subsequence n)).atLower (u (S.subsequence n)).atUpper
  let blocks := fun i : Fin (N+1) ↦ if hi : i = S.zeroIndex then
      signedSquareClass Labels false true C.central.strip.map C.central.strip.atLower
        C.central.strip.atUpper
    else
      signedSquareClass Labels false true (C.level ⟨i,hi⟩).strip.map
        (C.level ⟨i,hi⟩).strip.atLower (C.level ⟨i,hi⟩).strip.atUpper
  let pen := fun f : C(Square,Target) ↦ -curvatureTerm (F.family.data p) f
  have fixed {i : HamiltonianChord Pp low.support high.support}
      {o : HamiltonianChord Pm low.support high.support}
      (w : ContinuationStrip (F.family.data p) (fun _ ↦ low.support) (fun _ ↦ high.support)
        i.val o.val) :
      w.energy = A (signedSquareClass Labels false true w.map w.atLower w.atUpper) +
        cost A Pp i.val - cost A Pm o.val + pen w.map :=
    balance hA (Pm := Pm) (Pp := Pp) (i := i) (o := o) (F.family.cylindricalEnds p) w
      (fullEndJets_of_endpointSuppliers (sm := 0) (sp := 1) (input := i) (output := o)
        hjN hjP (F.family.exact_negative p) (F.family.exact_positive p)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) w)
  refine limit_by_cancellation S.zeroIndex A price (left_out C tag hm) (right_in C tag hm)
    (adjacent C tag hm) src blocks k _ (levelEnergy C)
    (f := fun n ↦ pen (u (S.subsequence n)).map) (g := pen C.central.strip.map) ?_ ?_ ?_ ?_
  · let π₀ : C^∞⟮Model, Target; 𝓘(ℝ, Point), Point⟯ := ⟨fun _ ↦ (0,0), contMDiff_const⟩
    have h0 : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
    have ht := transition_along C π₀ h0 h0 h0 (l := 0) (r := 0)
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ (F.family.cylindricalEnds p)
      (K := univ) isCompact_univ (fun _ _ _ ↦ mem_univ _)
    simpa [Floer.FixedTransition.transition, pen, curvatureTerm] using ht
  · exact fun m ↦ fixed (i := input) (o := output) (u (S.subsequence m))
  · intro i
    by_cases hi : i = S.zeroIndex
    · subst i
      rw [left_center, right_center, levelEnergy, dite_eq_left rfl, ite_eq_left (show S.zeroIndex = S.zeroIndex from rfl)]
      simp only [blocks, dite_eq_left rfl]
      exact fixed (i := C.central.inChord) (o := C.central.outChord) C.central.strip
    · rw [left_end C tag i hi, right_end C tag i hi, levelEnergy, dite_eq_right hi,
        ite_eq_right hi, add_zero]
      simp only [blocks, dite_eq_right hi]
      have jet : EndpointEndJets (EndData (C.level ⟨i,hi⟩).sign) low.support high.support δ := by
        cases (C.level ⟨i,hi⟩).sign
        · exact hjN
        · exact hjP
      exact autonomous_balance hA jet (C.level ⟨i,hi⟩).strip
  · intro m
    have hu : FixedLevel (Z := Z) low high F.family p δ (L₀ := low.support)
        (L₁ := high.support) rfl rfl (edgeKey false output.val) (edgeKey true input.val)
        (src m) 0 :=
      ⟨input,output,u (S.subsequence m),hsrc _,rfl,rfl,rfl⟩
    have hw : FixedLevel (Z := Z) low high F.family p δ (L₀ := low.support)
        (L₁ := high.support) rfl rfl (left C edgeKey S.zeroIndex) (right C edgeKey S.zeroIndex)
        (blocks S.zeroIndex) (k S.zeroIndex) := by
      rw [left_center, right_center]
      simp only [blocks, dite_eq_left rfl]
      exact ⟨C.central.inChord,C.central.outChord,C.central.strip,hcentral,rfl,rfl,rfl⟩
    have hv (i : Fin (N+1)) (hi : i ≠ S.zeroIndex) :
        AutonomousLevel low high δ (L₀ := low.support) (L₁ := high.support) rfl rfl
          (if i < S.zeroIndex then Pm else Pp) (left C edgeKey i) (right C edgeKey i)
          (blocks i) (k i) := by
      rw [left_end C edgeKey i hi, right_end C edgeKey i hi]
      simp only [blocks, dite_eq_right hi]
      have hp : (if i < S.zeroIndex then Pm else Pp) = EndData (C.level ⟨i,hi⟩).sign := by
        rw [C.level_sign]
        change _ = (if decide (S.zeroIndex < i) then Pp else Pm)
        rcases lt_or_gt_of_ne hi with ht | ht
        · simp [ht, not_lt.mpr ht.le]
        · simp [ht, not_lt.mpr ht.le]
      rw [hp]
      exact ⟨(C.level ⟨i,hi⟩).inChord,(C.level ⟨i,hi⟩).outChord,
        (C.level ⟨i,hi⟩).strip,hauto i hi,rfl,rfl,rfl⟩
    obtain ⟨z,hz,_,hidx⟩ := compact_fixed_chain (Z := Z) low high hl hh F.family p δ
      (L₀ := low.support) (L₁ := high.support) rfl rfl S.zeroIndex
      (left_out C edgeKey hm) (right_in C edgeKey hm) (adjacent C edgeKey hm) hu hw hv
    rw [← hz]
    change A z.val = _
    rw [hCal z, ← hidx, zero_sub, Int.cast_neg, mul_neg, ← neg_mul]

end JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit

/-- info: 'JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit.compact_fixed_matched_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.FixedContinuationFiniteness.CompactDebit.compact_fixed_matched_energy
