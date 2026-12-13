module

public import JainFirst.Unconditional.FixedContinuationChain.CompactSummation
public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
public import JainFirst.Unconditional.MovingEndInverse.Numeric
public import JainFirst.Validation.OriginalCompactTwoClockZeroDebit
import all JainFirst.Unconditional.MovingHomotopyLevels.Region
import all JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary
import all JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Unconditional.MovingHomotopyLevels.Centres
import all JainFirst.Unconditional.MovingHomotopyLevels.Profile
import all JainFirst.Unconditional.FixedContinuationEnergy.SignedClass
import all JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.Tactic.Ring

/-!
# One ranked compact comparison for the two source grades

Both branches use the original two clocks and every occupied auxiliary.
The caps, state marks, joins of full paths, signed corrections and disjoint
observations are shared. Only after computing the actual class debit do
we distinguish index minus one from index zero.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Unconditional.CompactRelativeEnergy

open JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.ContinuationCollaredClass
  JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.MovingEndInverse
open JainFirst.Unconditional.CompactCompositionInverse (Weights)
open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Pairwise.NativeRelativeContinuationCurvature
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationNearbyCoordinates Unconditional.RelativeIdentityRegularity
  JainFirst.Native.StripAnalysis
  Pairwise.NativeSelectedContinuationSection Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy
open RetainedCompactSectionConstruction
open JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096

attribute [local instance] compactRelativeEnergyLpFour compactRelativeEnergyStateNormedSpace

variable {Edge : Type} [Fintype Edge]
local notation "Target" => (Dart Edge → UnitSphere)
local notation "Ω" => sphereProductForm (Dart Edge)
local notation "hΩ" => sphereProductForm_isSymplectic (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "Pt" => (ℝ × ℝ)

variable (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart Edge))
    (Dart Edge → UnitSphere))
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br c : HilbertParameters) (δ : ℝ)
  {L₀ L₁ : Set (Dart Edge → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)
  {T : ℕ → ℝ} {N m : ℕ}

open JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.StageRegularity JainFirst.Unconditional.ContinuationChordEnds

local notation "DataAt" => (fun n : ℕ ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
local notation "Labels" => stripLabels (BraneData.support low) (BraneData.support high)
local notation "ClassSpace" => PolygonClass (TopCat.of Target) Labels
local notation "Tag" => (Bool ⊕ Fin N)
local notation "PathSpace" => {p : C(ChordInterval,Target) //
    p chordStart ∈ BraneData.support low ∧ p chordFinish ∈ BraneData.support high}

set_option maxHeartbeats 45000000 in
include hl hh in
/-- On a supplied complete matched list, a source marked minus one or
zero must have mark zero, every row has mark zero, and the physical
energies converge to their full sum. No charge is assumed to vanish. -/
theorem infinite_measured_source_grades
    [Nonempty (Dart Edge)] [SimplyConnectedSpace Target]
    [low.model.Boundaryless] [high.model.Boundaryless]
    (h₀ : low.Valid (hΩ).isNondegenerate) (h₁ : high.Valid (hΩ).isNondegenerate)
    (hL : Calibrated low) (hH : Calibrated high)
    (hwA : Weights A low high L₀ L₁ δ)
    (hwB : Weights B low high L₀ L₁ δ)
    (hIdA : ∀ (x y : HamiltonianChord A L₀ L₁)
      (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
        (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val),
      CompactIdentityRegularAt low high Qf Qr bf br (0,c) δ L₀ L₁ w.map x.val y.val)
    (hInner :
      (∀ (x y : HamiltonianChord B L₀ L₁)
        (w : ContinuationStrip (selectedCompactRelativeData Qr Qf br bf 0 c)
          (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val),
        CompactIdentityRegularAt low high Qr Qf br bf (0,c) δ L₀ L₁ w.map x.val y.val) ∨
      (∀ (x y : HamiltonianChord B L₀ L₁) (v : Strip B x y) (k : ℤ),
        AutonomousAt low high δ v k → 0 ≤ k))
    {i o : HamiltonianChord A L₀ L₁}
    (u : ∀ n, ContinuationStrip (DataAt n) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val)
    (q : ℤ) (hq : q = -1 ∨ q = 0)
    (hu : ∀ n, Measured low high Qf Qr bf br c δ i o (T n) (u n) q)
    {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}
    (F : Extra (transition T) P N)
    (e : Fin (m+1) ≃ Tag)
    (horder : e.symm (.inl false) < e.symm (.inl true))
    (hn : ∀ n, 0 ≤ T n) (ht : Tendsto (T ∘ F.seq) atTop atTop)
    (Z : Tag → Finset Pt) {η K : ℝ} {vf vr : Pt → Target}
    (hf : MovingHomotopyLevels.Profile (D := DataAt) (low := fun _ _ ↦ L₀)
      (U := L₁) (x := fun _ ↦ i.val) (y := fun _ ↦ o.val)
      u univ η K F.seq (F.all (.inl false)) (Qf.family.data bf) (fun _ ↦ L₀) (Z (.inl false)) vf)
    (hr : MovingHomotopyLevels.Profile (D := DataAt) (low := fun _ _ ↦ L₀)
      (U := L₁) (x := fun _ ↦ i.val) (y := fun _ ↦ o.val)
      u univ η K F.seq (F.all (.inl true)) (Qr.family.data br) (fun _ ↦ L₀) (Z (.inl true)) vr)
    (inp : ∀ j, HamiltonianChord (inputDatum A B e j) L₀ L₁)
    (out : ∀ j, HamiltonianChord (outputDatum A B e j) L₀ L₁)
    (W : ∀ j, ContinuationStrip (longDatum Qf Qr bf br e j)
      (fun _ ↦ L₀) (fun _ ↦ L₁) (inp j).val (out j).val)
    (offF : ∀ z ∈ Floer.closedStrip \ (Z (.inl false) : Set Pt),
      stripMap (W (.inl false)).map z = vf z)
    (offR : ∀ z ∈ Floer.closedStrip \ (Z (.inl true) : Set Pt),
      stripMap (W (.inl true)).map z = vr z)
    (hseen : ∀ j, Seen (D := DataAt) (low := fun _ _ ↦ L₀) (U := L₁)
      (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) u F.seq (F.all j) (Z j) (W j))
    (ho : (out (e 0)).val = o.val) (hi : (inp (e (Fin.last m))).val = i.val)
    (hm : ∀ j : Fin m, (inp (e j.castSucc)).val = (out (e j.succ)).val)
    (k : Tag → ℤ)
    {Zf Zr : Type}
    [NormedAddCommGroup Zf] [NormedSpace ℝ Zf] [ProperSpace Zf]
    [NormedAddCommGroup Zr] [NormedSpace ℝ Zr] [ProperSpace Zr]
    (hkf : AtIndex (Z := Zf) (family := Qf.family) (a := bf) low high δ
      (W (.inl false)) (k (.inl false)))
    (hkr : AtIndex (Z := Zr) (family := Qr.family) (a := br) low high δ
      (W (.inl true)) (k (.inl true)))
    (hka : ∀ j : Fin N,
      ∃ v : Strip (auxiliary A B e j) (inp (.inr j)) (out (.inr j)),
        v.map = (W (.inr j)).map ∧ AutonomousAt low high δ v (k (.inr j))) :
    q = 0 ∧ (∀ j, k j = 0) ∧ Tendsto (fun n ↦ (u (F.seq n)).energy) atTop
      (𝓝 (∑ j, (W j).energy)) := by
  classical
  subst L₀
  subst L₁
  have hCorr := infinite_limit_on_matched_levels Qf Qr bf br c (T := T)
    (low := low.support) (high := high.support) (x := fun _ ↦ i.val) (y := fun _ ↦ o.val)
    u F e horder ht hf hr inp out W offF offR hm
    (Eventually.of_forall fun _ ↦ ⟨hi.symm,ho.symm⟩)
  -- Fixed clocks are marked by the state derivative, not by a joint
  -- parameter derivative. In particular their indices are nonnegative.
  have fixedSign {Z' : Type} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [ProperSpace Z']
      {L R : StripData Ω} (Q : CompactContinuationFamily (E := Edge) L R)
      (a : HilbertParameters) {x y : C(ChordInterval,Target)}
      (w : ContinuationStrip (Q.family.data a) (fun _ ↦ low.support)
        (fun _ ↦ high.support) x y) {b : ℤ}
      (h : AtIndex (Z := Z') (family := Q.family) (a := a) low high δ w b) :
      0 ≤ b := by
    obtain ⟨C,z,_,_,_,_,_,_,hs,he,_⟩ := h
    rw [← he,(fderiv ℝ (fun v ↦ C.sectionMap (v,a)) z).index_of_surjective hs]
    exact Int.natCast_nonneg _
  -- Compare an actual autonomous mark with its regular identity reading
  -- via the identical signed square. No common chart is required.
  have fromId {L R : StripData Ω}
      (Q : CompactContinuationFamily (E := Edge) L R)
      (Q' : CompactContinuationFamily (E := Edge) R L)
      (a b : HilbertParameters) (hw : Weights L low high low.support high.support δ)
      (hId : ∀ (x y : HamiltonianChord L low.support high.support)
        (w : ContinuationStrip (selectedCompactRelativeData Q Q' a b 0 c)
          (fun _ ↦ low.support) (fun _ ↦ high.support) x.val y.val),
        CompactIdentityRegularAt low high Q Q' a b (0,c) δ low.support high.support
          w.map x.val y.val)
      (x y : HamiltonianChord L low.support high.support)
      (v : Strip L x y) (d : ℤ) (hv : AutonomousAt low high δ v d) :
      0 ≤ d := by
    obtain ⟨w,hmv⟩ : ∃ w : ContinuationStrip (selectedCompactRelativeData Q Q' a b 0 c)
        (fun _ ↦ low.support) (fun _ ↦ high.support) x.val y.val, w.map = v.map := by
      rw [selectedCompactRelativeData_identity]
      exact ⟨v.toContinuation,rfl⟩
    obtain ⟨j₀,j₁,u',C,hj₀,hj₁,heq,_,hFred,_,_,_,hOnto⟩ := hId x y w
    let f := fun z : StripW1p δ C.reference.planes 4 ↦ C.sectionMap (z,(0,c))
    have hc : Measured low high Q Q' a b c δ x y 0 w (fderiv ℝ f 0).index :=
      ⟨(0,c),j₀,j₁,u',C,hj₀,hj₁,Or.inl ⟨rfl,heq,hFred,rfl⟩⟩
    let S := signedSquareClass Labels false true v.map v.atLower v.atUpper
    have hi' : Represents low high (endKey L y.val) (endKey L x.val)
        (signedSquareClass Labels false true w.map w.atLower w.atUpper) (fderiv ℝ f 0).index :=
      represents_based_finite low high Q Q' a b c δ rfl rfl h₀ h₁ hw
        (measured_level low high Q Q' a b c δ rfl rfl x y 0 w _ hc)
    rw [signedClass_congr Labels false true hmv w.atLower w.atUpper v.atLower v.atUpper] at hi'
    obtain ⟨z,hclass,hdebit⟩ := matched_indices low high h₀ h₁ (N := 0)
      (left := fun _ ↦ endKey L y.val) (right := fun _ ↦ endKey L x.val)
      (A := S) (B := fun _ ↦ S) (l := fun _ ↦ (fderiv ℝ f 0).index)
      rfl rfl (fun j ↦ Fin.elim0 j)
      (autonomous_member low high v rfl rfl hv) (fun _ ↦ hi')
    rw [Fin.sum_univ_one,sub_self] at hclass
    have hz : z = 0 := Subtype.ext hclass
    rw [Fin.sum_univ_one,hz,map_zero] at hdebit
    rw [sub_eq_zero.mp hdebit,(fderiv ℝ f 0).index_of_surjective hOnto]
    exact Int.natCast_nonneg _
  have innerSign : ∀ (x y : HamiltonianChord B low.support high.support)
      (v : Strip B x y) (d : ℤ), AutonomousAt low high δ v d → 0 ≤ d := by
    rcases hInner with h | h
    · exact fromId Qr Qf br bf hwB h
    exact h
  have auxCases (j : Fin N) : auxiliary A B e j = B ∨ auxiliary A B e j = A := by
    unfold auxiliary
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have nonneg (j : Tag) : 0 ≤ k j := by
    rcases j with b | a
    · cases b
      · exact fixedSign (Z' := Zf) Qf bf (W (.inl false)) hkf
      · exact fixedSign (Z' := Zr) Qr br (W (.inl true)) hkr
    obtain ⟨v,_,hv⟩ := hka a
    have sign : ∀ (x y : HamiltonianChord (auxiliary A B e a) low.support high.support)
        (w : Strip (auxiliary A B e a) x y) (d : ℤ),
        AutonomousAt low high δ w d → 0 ≤ d := by
      rcases auxCases a with h | h
      · rw [h]
        exact innerSign
      · rw [h]
        exact fromId Qf Qr bf br hwA hIdA
    exact sign _ _ v _ hv
  -- One transverse prism is assigned to each full path with the two
  -- original rail proofs. It is not indexed by the A-chord subtype.
  obtain ⟨area,ha,hcal⟩ := pair_calibration low high (i.val chordStart) h₀ h₁ hL hH
  let rail := fun (D : StripData Ω) (x : HamiltonianChord D low.support high.support) ↦
    (⟨x.val,x.property.1,x.property.2.1⟩ : PathSpace)
  have capLo (x : PathSpace) (s : ChordInterval) :
      (x.val.comp widthHomotopy) (s,0) ∈ Labels false := by
    simpa only [ContinuousMap.comp_apply,widthHomotopy_lower] using
      (show x.val 0 ∈ Labels false from x.property.1)
  have capHi (x : PathSpace) (s : ChordInterval) :
      (x.val.comp widthHomotopy) (s,1) ∈ Labels true := by
    simpa only [ContinuousMap.comp_apply,widthHomotopy_upper] using
      (show x.val 1 ∈ Labels true from x.property.2)
  let cap : PathSpace → ClassSpace := fun x ↦
    signedSquareClass Labels false true (x.val.comp widthHomotopy) (capLo x) (capHi x)
  let sq {D : Floer.ContinuationData Ω} {x y : C(ChordInterval,Target)}
      (w : ContinuationStrip D (fun _ ↦ low.support) (fun _ ↦ high.support) x y) : ClassSpace :=
    signedSquareClass Labels false true w.map w.atLower w.atUpper
  have areaAt (L R : StripData Ω) (D : Floer.ContinuationData Ω)
      (x : HamiltonianChord R low.support high.support)
      (y : HamiltonianChord L low.support high.support)
      (w : ContinuationStrip D (fun _ ↦ low.support) (fun _ ↦ high.support) x.val y.val)
      (hJet : ContinuationStripFullEndJets w δ) {r : ℝ}
      (hEnds : D.CylindricalEnds r (fun t z ↦ L.hamiltonian (t,z))
        (fun t z ↦ R.hamiltonian (t,z))) :
      w.energy - correction w = area (sq w) + area (cap (rail R x)) - area (cap (rail L y)) := by
    have he := reparam_energy (a := false) (b := true) incl (hΩ).isNondegenerate ha w
      x.property.2.2.1 y.property.2.2.1 hJet hEnds
      L.hamiltonian.contMDiff.continuous R.hamiltonian.contMDiff.continuous
    have hsq : signedSquareClass Labels false true (reparam w.map)
        (fun s ↦ reparam_lower w.map s ▸ w.atLower (lengthMap s))
        (fun s ↦ reparam_upper w.map s ▸ w.atUpper (lengthMap s)) =
        sq w + cap (rail R x) - cap (rail L y) := by
      let g := w.map.comp (squareLengthReparam lengthMap)
      have gLo (r s : ChordInterval) :
          (g.comp (squareEndParameterHomotopy widthHomotopy r)) (s,0) ∈ Labels false := by
        change w.map (lengthMap r,widthHomotopy (s,0)) ∈ low.support
        rw [widthHomotopy_lower]
        exact w.atLower _
      have gHi (r s : ChordInterval) :
          (g.comp (squareEndParameterHomotopy widthHomotopy r)) (s,1) ∈ Labels true := by
        change w.map (lengthMap r,widthHomotopy (s,1)) ∈ high.support
        rw [widthHomotopy_upper]
        exact w.atUpper _
      have hIn : g.comp (squareEndParameterHomotopy widthHomotopy 1) =
          x.val.comp widthHomotopy := by
        apply ContinuousMap.ext
        intro z
        change w.map (lengthMap 1,widthHomotopy z) = x.val (widthHomotopy z)
        rw [lengthMap_one]
        exact w.atInput _
      have hOut : g.comp (squareEndParameterHomotopy widthHomotopy 0) =
          y.val.comp widthHomotopy := by
        apply ContinuousMap.ext
        intro z
        change w.map (lengthMap 0,widthHomotopy z) = y.val (widthHomotopy z)
        rw [lengthMap_zero]
        exact w.atOutput _
      refine (signedSquareClass_transverse_reparam_correction Labels false true g
        (fun s ↦ w.atLower (lengthMap s)) (fun s ↦ w.atUpper (lengthMap s))
        widthMap widthMap_zero widthMap_one widthHomotopy widthHomotopy_start
        widthHomotopy_finish widthHomotopy_lower widthHomotopy_upper).trans ?_
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact signedSquareClass_length_reparam Labels false true w.map w.atLower w.atUpper
          lengthMap lengthMap_zero lengthMap_one
      · exact signedClass_congr Labels false true hIn (gLo 1) (gHi 1) (capLo (rail R x)) (capHi (rail R x))
      · exact signedClass_congr Labels false true hOut (gLo 0) (gHi 0) (capLo (rail L y)) (capHi (rail L y))
    rw [hsq,map_sub,map_add] at he
    rw [CompactHomotopyEquationPassage.CompactCorrection.balance w L R hEnds, he]
    unfold CompactHomotopyEquationPassage.CompactCorrection.face
      CompactHomotopyEquationPassage.CompactCorrection.curvature curvatureTerm
    ring
  have hJA : EndpointEndJets A low.support high.support δ := by
    intro D l h input output isOut s₀ he hlow hhigh w g hg
    exact hwA.2 isOut (s₀ := s₀) he hlow hhigh w g hg
  have hJB : EndpointEndJets B low.support high.support δ := by
    intro D l h input output isOut s₀ he hlow hhigh w g hg
    exact hwB.2 isOut (s₀ := s₀) he hlow hhigh w g hg
  have blockArea (j : Tag) :
      (W j).energy - correction (W j) = area (sq (W j)) +
        area (cap (rail _ (inp j))) - area (cap (rail _ (out j))) := by
    rcases j with b | a
    · cases b
      · exact areaAt A B (Qf.family.data bf) (inp (.inl false)) (out (.inl false))
          (W (.inl false))
          (fullEndJets_of_endpointSuppliers hJA hJB (Qf.family.exact_negative bf)
            (Qf.family.exact_positive bf) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (input := inp (.inl false)) (output := out (.inl false)) (W (.inl false)))
          (Qf.family.cylindricalEnds bf)
      · exact areaAt B A (Qr.family.data br) (inp (.inl true)) (out (.inl true))
          (W (.inl true))
          (fullEndJets_of_endpointSuppliers hJB hJA (Qr.family.exact_negative br)
            (Qr.family.exact_positive br) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
            (input := inp (.inl true)) (output := out (.inl true)) (W (.inl true)))
          (Qr.family.cylindricalEnds br)
    let D := auxiliary A B e a
    have hJ : EndpointEndJets D low.support high.support δ := by
      unfold D
      rcases auxCases a with h | h
      · rw [h]
        exact hJB
      · rw [h]
        exact hJA
    exact areaAt D D (Floer.ContinuationData.ofStripData D)
      (inp (.inr a)) (out (.inr a)) (W (.inr a))
      (fullEndJets_of_endpointSuppliers hJ hJ (sm := 0) (sp := 0)
        (ofStripData_exactOnStripData D _) (ofStripData_exactOnStripData D _)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (input := inp (.inr a)) (output := out (.inr a)) (W (.inr a)))
      (r := 1) ⟨fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩
  -- The keys, unlike the prisms, also use the actual datum and its flow.
  obtain ⟨hOut,hIn,hJoin⟩ := datum_joins A B e horder
  let left := fun j : Tag ↦ endKey (outputDatum A B e j) (out j).val
  let right := fun j : Tag ↦ endKey (inputDatum A B e j) (inp j).val
  have row (j : Tag) : Represents low high (left j) (right j) (sq (W j)) (k j) := by
    rcases j with b | a
    · cases b
      · exact fixed_member (Z := Zf) (family := Qf.family) (a := bf) low high
          (W (.inl false)) (W (.inl false)).atLower (W (.inl false)).atUpper hkf
      · exact fixed_member (Z := Zr) (family := Qr.family) (a := br) low high
          (W (.inl true)) (W (.inl true)).atLower (W (.inl true)).atUpper hkr
    obtain ⟨v,hv,hmark⟩ := hka a
    have h : Represents low high (left (.inr a)) (right (.inr a))
        (signedSquareClass Labels false true v.map v.atLower v.atUpper) (k (.inr a)) :=
      autonomous_member low high v rfl rfl hmark
    rw [signedClass_congr Labels false true hv v.atLower v.atUpper
      (W (.inr a)).atLower (W (.inr a)).atUpper] at h
    exact h
  let src := fun n ↦ sq (u (F.seq n))
  let blocks := fun j ↦ sq (W (e j))
  let grades := fun j ↦ k (e j)
  have hdebit (n : ℕ) : area (src n - ∑ j, blocks j) =
      Real.pi * ((q - ∑ j, grades j : ℤ) : ℝ) := by
    have hs := represents_based_finite low high Qf Qr bf br c δ rfl rfl h₀ h₁ hwA
      (measured_level low high Qf Qr bf br c δ rfl rfl i o
        (T (F.seq n)) (u (F.seq n)) q (hu (F.seq n)))
    obtain ⟨z,hz,hi'⟩ := matched_indices low high h₀ h₁ (N := m)
      (o := endKey A o.val) (i := endKey A i.val)
      (left := fun j ↦ left (e j)) (right := fun j ↦ right (e j))
      (A := src n) (B := blocks) (k := q) (l := grades)
      (congrArg₂ endKey hOut ho) (congrArg₂ endKey hIn hi)
      (fun j ↦ congrArg₂ endKey (hJoin j) (hm j)) hs (fun j ↦ row (e j))
    rw [← hz,hcal,← hi']
  have hsrc (n : ℕ) : (u (F.seq n)).energy - correction (u (F.seq n)) =
      area (src n) + area (cap (rail A i)) - area (cap (rail A o)) :=
    areaAt A A (DataAt (F.seq n)) i o (u (F.seq n))
      (compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br (T (F.seq n),c)
        hJA (input := i) (output := o) (u (F.seq n)))
      (selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c (hn (F.seq n)))
  -- Separation is needed only along F.seq; no second extraction or
  -- extension of the length hypothesis to the full sequence is used.
  have hSep : ∀ j l : Tag, j ≠ l →
      Tendsto (fun n ↦ |F.all j n - F.all l n|) atTop atTop := by
    rintro (b | a) (b' | a') hne
    · have hbb : b ≠ b' := fun h ↦ hne (congrArg Sum.inl h)
      have h := transitions_separated ht b b' hbb
      cases b <;> cases b' <;> exact h
    · change Tendsto (fun n ↦ |transition T b (F.seq n) - F.c a' n|) atTop atTop
      simp_rw [abs_sub_comm (transition T b _)]
      exact F.far a' b
    · exact F.far a b'
    · exact F.sep a a' (fun h ↦ hne (congrArg Sum.inr h))
  have hLower {r : ℝ} (hE : Tendsto (fun n ↦ (u (F.seq n)).energy) atTop (𝓝 r)) :
      (∑ j, (W j).energy) ≤ r :=
    seen_energy_le (D := DataAt) (low := fun _ _ ↦ low.support) (U := high.support)
      (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) (u := u) (σ := F.seq)
      F.all hSep (A := longDatum Qf Qr bf br e)
      (l := fun _ _ ↦ low.support) (h := fun _ _ ↦ high.support)
      (i := fun j ↦ (inp j).val) (o := fun j ↦ (out j).val) W
      (fun j ↦ ⟨Z j,hseen j⟩) (L := r) hE
  rcases hq with hNeg | hZero
  · exfalso
    rw [hNeg] at hdebit
    let en := fun j ↦ (W (e j)).energy
    have hE : Tendsto (fun n ↦ (u (F.seq n)).energy) atTop
        (𝓝 ((∑ j, en j) + Real.pi * ((-1 - ∑ j, grades j : ℤ) : ℝ))) := by
      refine limit_energy area cap (o := rail A o) (i := rail A i)
        (a := fun j ↦ rail _ (out (e j))) (b := fun j ↦ rail _ (inp (e j)))
        (Subtype.ext ho) (Subtype.ext hi) (fun j ↦ Subtype.ext (hm j))
        src blocks grades (fun n ↦ (u (F.seq n)).energy)
        (fun n ↦ (u (F.seq n)).energy - correction (u (F.seq n))) en
        (fun j ↦ en j - correction (W (e j))) ?_ hsrc (fun j ↦ blockArea (e j)) hdebit
      simp only [sub_sub_cancel]
      have horder' : (∑ j, correction (W (e j))) = ∑ j, correction (W j) :=
        e.sum_comp (fun j ↦ correction (W j))
      rw [horder']
      exact hCorr
    have hle := hLower hE
    have hen : (∑ j, en j) = ∑ j, (W j).energy := e.sum_comp (fun j ↦ (W j).energy)
    rw [← hen] at hle
    have htotal : (0 : ℤ) ≤ ∑ j, grades j :=
      Finset.sum_nonneg (fun j _ ↦ nonneg (e j))
    have hneg : ((-1 - ∑ j, grades j : ℤ) : ℝ) < 0 := by
      exact_mod_cast sub_neg.mpr (lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) htotal)
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg Real.pi_pos hneg)).not_ge hle
  rw [hZero] at hdebit
  refine ⟨hZero, ?_⟩
  exact two_clock_zero_debit e area cap (o := rail A o) (i := rail A i)
    (fun j ↦ rail _ (out j)) (fun j ↦ rail _ (inp j))
    (Subtype.ext ho) (Subtype.ext hi) (fun j ↦ Subtype.ext (hm j))
    src (fun j ↦ sq (W j)) k
    (fun n ↦ (u (F.seq n)).energy) (fun n ↦ correction (u (F.seq n)))
    (fun j ↦ (W j).energy) (fun j ↦ correction (W j))
    hCorr hsrc blockArea hdebit nonneg (fun {_} h ↦ hLower h)

end JainFirst.Unconditional.CompactRelativeEnergy

/-- info: 'JainFirst.Unconditional.CompactRelativeEnergy.infinite_measured_source_grades' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactRelativeEnergy.infinite_measured_source_grades
