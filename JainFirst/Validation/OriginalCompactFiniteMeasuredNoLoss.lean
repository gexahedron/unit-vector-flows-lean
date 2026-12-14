module

public import JainFirst.Validation.OriginalCompactMatchedCorrectionLimits
public import JainFirst.Validation.OriginalCompactIdentityFaceConverse
public import JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound
public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
public import JainFirst.Unconditional.MovingEndInverse.Numeric
public import JainFirst.Unconditional.MovingEndInverse.Clear
public import JainFirst.Floer.ContinuationStationaryChord
import all JainFirst.Unconditional.MovingHomotopyLevels.Centres
import all JainFirst.Unconditional.MovingHomotopyLevels.Profile
import all JainFirst.Unconditional.FixedContinuationEnergy.SignedClass
import all JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import Mathlib.Tactic.Ring

/-!
# No loss on one finite, completed based comparison of state index minus one

The original family is used at the source lengths and at the limiting
length. Each exterior strip is written at zero length of that very family.
The identity of data is used explicitly when reading the physical correction.
All marks, observations and full paths belong to the same supplied levels.
There is no hypothesis of energy equality, vanishing charge or homology
convergence, and no construction of a completed escaping level here.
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
  {T : ℕ → ℝ} {τ : ℝ} {N : ℕ}

local notation "HAt" => (fun t : ℝ ↦ selectedCompactRelativeData Qf Qr bf br t c)
local notation "DataAt" => (fun n : ℕ ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
local notation "AtTag" => (Sum.elim (fun _ : Unit ↦ τ) (fun _ : Fin N ↦ (0 : ℝ)))
local notation "MainTag" => (Sum.inl () : Unit ⊕ Fin N)
local notation "Labels" => stripLabels low.support high.support
local notation "ClassSpace" => PolygonClass (TopCat.of Target) Labels

set_option maxHeartbeats 32000000 in
include hl hh in
/-- All off-mark observations are on the prescribed subsequence. The
conclusion accounts for the full central energy, including on shrinking
sets or escaping windows, before any use of local isolation. -/
theorem finite_measured_neg_one_no_loss
    [Nonempty (Dart Edge)] [SimplyConnectedSpace Target]
    [low.model.Boundaryless] [high.model.Boundaryless]
    (h₀ : low.Valid (hΩ).isNondegenerate) (h₁ : high.Valid (hΩ).isNondegenerate)
    (hL : Calibrated low) (hH : Calibrated high)
    (hw : Weights A low high L₀ L₁ δ)
    (hReg : CompactFibreRegular low high Qf Qr bf br δ L₀ L₁ c)
    (hId : ∀ (x y : HamiltonianChord A L₀ L₁)
      (w : ContinuationStrip (HAt 0) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val),
      CompactIdentityRegularAt low high Qf Qr bf br (0,c) δ L₀ L₁ w.map x.val y.val)
    {i o : HamiltonianChord A L₀ L₁}
    (u : ∀ n, ContinuationStrip (DataAt n) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val)
    (hu : ∀ n, Measured low high Qf Qr bf br c δ i o (T n) (u n) (-1))
    {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ)) P N)
    (e : Fin (N+1) ≃ (Unit ⊕ Fin N))
    (hn : ∀ n, 0 ≤ T n) (ht : Tendsto (T ∘ F.seq) atTop (𝓝 τ))
    (Z : Unit ⊕ Fin N → Finset Pt) {η K : ℝ} (hη : 0 < η) {v : Pt → Target}
    (hp : MovingHomotopyLevels.Profile (D := DataAt) (low := fun _ _ ↦ L₀)
      (U := L₁) (x := fun _ ↦ i.val) (y := fun _ ↦ o.val)
      u univ η K F.seq (F.all MainTag) (HAt τ) (fun _ ↦ L₀) (Z MainTag) v)
    (inp out : Unit ⊕ Fin N → HamiltonianChord A L₀ L₁)
    (W : ∀ j, ContinuationStrip (HAt (AtTag j))
      (fun _ ↦ L₀) (fun _ ↦ L₁) (inp j).val (out j).val)
    (hoff : ∀ z ∈ Floer.closedStrip \ (Z MainTag : Set Pt), stripMap (W MainTag).map z = v z)
    (hseen : ∀ j, Seen (D := DataAt) (low := fun _ _ ↦ L₀) (U := L₁)
      (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) u F.seq (F.all j) (Z j) (W j))
    (ho : out (e 0) = o) (hi : inp (e (Fin.last N)) = i)
    (hm : ∀ j : Fin N, inp (e j.castSucc) = out (e j.succ))
    (k : Unit ⊕ Fin N → ℤ)
    (hk : ∀ j, Measured low high Qf Qr bf br c δ (inp j) (out j) (AtTag j) (W j) (k j)) :
    0 < τ ∧ k MainTag = -1 ∧
    (∀ j : Fin N, k (.inr j) = 0 ∧ (W (.inr j)).energy = 0) ∧
    Tendsto (fun n ↦ (u (F.seq n)).energy) atTop (𝓝 (W MainTag).energy) ∧
    Seen (D := DataAt) (low := fun _ _ ↦ L₀) (U := L₁)
      (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) u F.seq (F.all MainTag) ∅ (W MainTag) ∧
    (∀ j : Fin N, ∀ χ : ℝ, 0 < χ → ¬ Pays (D := DataAt)
      (low := fun _ _ ↦ L₀) (high := fun _ _ ↦ L₁)
      (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) u χ F.seq (F.c j)) ∧
    ∀ V : ℕ → Set Pt, (∀ n, MeasurableSet (V n)) → (∀ n, V n ⊆ Floer.closedStrip) →
      (∀ᵐ z ∂volume, ∀ᶠ n in atTop, z ∉ V n) →
      Tendsto (fun n ↦ ∫ z in V n, continuationDensity (DataAt (F.seq n))
        (u (F.seq n)).map z) atTop (𝓝 0) := by
  classical
  subst L₀
  subst L₁
  have hτ : 0 ≤ τ := ge_of_tendsto ht (Eventually.of_forall fun n ↦ hn (F.seq n))
  have htj : ∀ j, 0 ≤ AtTag j := by
    rintro (_ | _)
    · exact hτ
    · exact le_rfl
  -- All operators here are measured on the actual map, not merely on
  -- their common endpoints. The one-entry index law identifies the marks.
  have unique (x y : HamiltonianChord A low.support high.support) (t : ℝ)
      (w : ContinuationStrip (HAt t) (fun _ ↦ low.support) (fun _ ↦ high.support)
        x.val y.val) (a b : ℤ)
      (ha : Measured low high Qf Qr bf br c δ x y t w a)
      (hb : Measured low high Qf Qr bf br c δ x y t w b) : a = b := by
    let S := signedSquareClass Labels false true w.map w.atLower w.atUpper
    have hx := measured_level low high Qf Qr bf br c δ rfl rfl x y t w a ha
    have hy := measured_level low high Qf Qr bf br c δ rfl rfl x y t w b hb
    obtain ⟨z,hclass,_,hdebit⟩ := compact_relative_matched_index low high Qf Qr bf br c δ
      rfl rfl h₀ h₁ hw (Zf := ℝ) (Zr := ℝ) (N := 0)
      (left := fun _ ↦ endKey A y.val) (right := fun _ ↦ endKey A x.val)
      (S := S) (T := fun _ ↦ S) (l := fun _ ↦ b)
      rfl rfl (fun j ↦ Fin.elim0 j) hx (fun _ ↦ Or.inl hy)
    rw [Fin.sum_univ_one,sub_self] at hclass
    have hz0 : z = 0 := Subtype.ext hclass
    rw [Fin.sum_univ_one,hz0,map_zero] at hdebit
    exact sub_eq_zero.mp hdebit
  have lower : -1 ≤ k MainTag := by
    obtain ⟨r,_,_,_,j₀,j₁,u',C,hj₀,hj₁,_,_,_,_,_,M,_,hM,D,hz⟩ :=
      hReg (inp MainTag) (out MainTag) τ hτ (W MainTag)
    obtain ⟨q,hq,_,_,_,_,_,_,_,hindex,hbound⟩ :=
      compact_finite_neck_state_index_lower_bound low high Qf Qr bf br δ
        low.support high.support (inp MainTag) (out MainTag) τ c (W MainTag)
        r j₀ j₁ u' C M hM D hz
    have hc : Measured low high Qf Qr bf br c δ (inp MainTag) (out MainTag)
        τ (W MainTag) C.linearization.index :=
      ⟨r,j₀,j₁,u',C,hj₀,hj₁,Or.inr ⟨M,hM,D,hz,q,hq,hindex.symm⟩⟩
    have hmark := unique (inp MainTag) (out MainTag) τ (W MainTag)
      C.linearization.index (k MainTag) hc (hk MainTag)
    rw [← hmark,← hindex]
    exact hbound
  have identityGrade (x y : HamiltonianChord A low.support high.support) (t : ℝ) (h0 : t = 0)
      (w : ContinuationStrip (HAt t) (fun _ ↦ low.support) (fun _ ↦ high.support)
        x.val y.val) (b : ℤ) (hb : Measured low high Qf Qr bf br c δ x y t w b) :
      0 ≤ b ∧ (b = 0 → w.energy = 0) := by
    subst t
    have hR := hId x y w
    constructor
    · obtain ⟨j₀,j₁,u',C,hj₀,hj₁,heq,_,hFred,_,_,_,hOnto⟩ := hR
      let f := fun z : StripW1p δ C.reference.planes 4 ↦ C.sectionMap (z,(0,c))
      have hc : Measured low high Qf Qr bf br c δ x y 0 w (fderiv ℝ f 0).index :=
        ⟨(0,c),j₀,j₁,u',C,hj₀,hj₁,Or.inl ⟨rfl,heq,hFred,rfl⟩⟩
      rw [unique x y 0 w b _ hb hc, (fderiv ℝ f 0).index_of_surjective hOnto]
      exact Int.natCast_nonneg _
    intro hb0
    subst b
    have hLevel := measured_level low high Qf Qr bf br c δ rfl rfl x y 0 w 0 hb
    obtain ⟨_,hs⟩ := compact_identity_stationary_of_measured_zero
      (i := x) (o := y) low high Qf Qr bf br c δ rfl rfl h₀ h₁ hw w hR hLevel
    have hHam : ∀ z a, (selectedCompactRelativeData Qf Qr bf br 0 c).hamiltonian (z,a) =
        A.hamiltonian (z.2,a) := by
      rw [selectedCompactRelativeData_identity]
      exact fun _ _ ↦ rfl
    have hMap : w.map = (stationaryContinuationStrip A (HAt 0) hHam x).map :=
      ContinuousMap.ext fun z ↦ (hs z).trans (stationaryContinuationStrip_map A (HAt 0) hHam x z).symm
    rw [ContinuationStrip.energy,hMap]
    exact stationaryContinuationStrip_energy A (HAt 0) hHam x
  have hext (j : Unit ⊕ Fin N) (hj : j ≠ MainTag) :
      0 ≤ k j ∧ (k j = 0 → (W j).energy = 0) := by
    refine identityGrade (inp j) (out j) (AtTag j) ?_ (W j) _ (hk j)
    rcases j with a|a
    · cases a
      exact (hj rfl).elim
    · rfl
  -- Only the equation family is rewritten at the exterior slots.
  -- Neither the completed maps nor the extraction are chosen again.
  have hc : Tendsto (fun n ↦ correction (u (F.seq n))) atTop
      (𝓝 (∑ j, correction (W j))) := by
    have read (G : Unit ⊕ Fin N → Floer.ContinuationData Ω)
        (hg : G = Sum.elim (fun _ ↦ HAt τ) (fun _ ↦ Floer.ContinuationData.ofStripData A))
        (w : ∀ j, ContinuationStrip (G j) (fun _ ↦ low.support) (fun _ ↦ high.support)
          (inp j).val (out j).val)
        (hw' : ∀ z ∈ Floer.closedStrip \ (Z MainTag : Set Pt), stripMap (w MainTag).map z = v z) :
        Tendsto (fun n ↦ correction (u (F.seq n))) atTop (𝓝 (∑ j, correction (w j))) := by
      subst G
      refine finite_limit_on_matched_levels Qf Qr bf br c (T := T)
        (low := low.support) (high := high.support) (x := fun _ ↦ i.val) (y := fun _ ↦ o.val)
        u F e hn ht hp inp out w hw' (fun j ↦ congrArg Subtype.val (hm j)) ?_
      exact Eventually.of_forall fun _ ↦
        ⟨congrArg Subtype.val hi.symm,congrArg Subtype.val ho.symm⟩
    refine read (fun j ↦ HAt (AtTag j)) ?_ W hoff
    funext j
    rcases j with a|a
    · rfl
    · exact selectedCompactRelativeData_identity Qf Qr bf br c
  -- The correction is energy minus physical area, not energy minus
  -- the area functional applied to the unmodified relative square.
  obtain ⟨area,ha,hcal⟩ := pair_calibration low high (i.val chordStart) h₀ h₁ hL hH
  have hj : EndpointEndJets A low.support high.support δ := by
    intro K' lower' upper' input output isOut s₀ he hlow hhigh u' g hg
    exact hw.2 isOut (s₀ := s₀) he hlow hhigh u' g hg
  have capLo (x : HamiltonianChord A low.support high.support) (s : ChordInterval) :
      (x.val.comp widthHomotopy) (s,0) ∈ Labels false := by
    simpa only [ContinuousMap.comp_apply,widthHomotopy_lower] using
      (show x.val 0 ∈ Labels false from x.property.1)
  have capHi (x : HamiltonianChord A low.support high.support) (s : ChordInterval) :
      (x.val.comp widthHomotopy) (s,1) ∈ Labels true := by
    simpa only [ContinuousMap.comp_apply,widthHomotopy_upper] using
      (show x.val 1 ∈ Labels true from x.property.2.1)
  let cap : HamiltonianChord A low.support high.support → ClassSpace := fun x ↦
    signedSquareClass Labels false true (x.val.comp widthHomotopy) (capLo x) (capHi x)
  let sq := fun (t : ℝ) (x y : HamiltonianChord A low.support high.support)
      (w : ContinuationStrip (HAt t) (fun _ ↦ low.support) (fun _ ↦ high.support)
        x.val y.val) ↦ signedSquareClass Labels false true w.map w.atLower w.atUpper
  have areaAt (t : ℝ) (ht' : 0 ≤ t) (x y : HamiltonianChord A low.support high.support)
      (w : ContinuationStrip (HAt t) (fun _ ↦ low.support) (fun _ ↦ high.support)
        x.val y.val) :
      w.energy - correction w = area (sq t x y w) + area (cap x) - area (cap y) := by
    have hEnds := selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c ht'
    have hJet := compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br (t,c) hj
      (input := x) (output := y) w
    have he := reparam_energy (a := false) (b := true) incl (hΩ).isNondegenerate ha w
      x.property.2.2.1 y.property.2.2.1 hJet hEnds
      A.hamiltonian.contMDiff.continuous A.hamiltonian.contMDiff.continuous
    have hsq : signedSquareClass Labels false true (reparam w.map)
        (fun s ↦ reparam_lower w.map s ▸ w.atLower (lengthMap s))
        (fun s ↦ reparam_upper w.map s ▸ w.atUpper (lengthMap s)) =
        sq t x y w + cap x - cap y := by
      let G := w.map.comp (squareLengthReparam lengthMap)
      have gLo (r s : ChordInterval) :
          (G.comp (squareEndParameterHomotopy widthHomotopy r)) (s,0) ∈ Labels false := by
        change w.map (lengthMap r,widthHomotopy (s,0)) ∈ low.support
        rw [widthHomotopy_lower]
        exact w.atLower _
      have gHi (r s : ChordInterval) :
          (G.comp (squareEndParameterHomotopy widthHomotopy r)) (s,1) ∈ Labels true := by
        change w.map (lengthMap r,widthHomotopy (s,1)) ∈ high.support
        rw [widthHomotopy_upper]
        exact w.atUpper _
      have hIn : G.comp (squareEndParameterHomotopy widthHomotopy 1) =
          x.val.comp widthHomotopy := by
        apply ContinuousMap.ext
        intro z
        change w.map (lengthMap 1,widthHomotopy z) = x.val (widthHomotopy z)
        rw [lengthMap_one]
        exact w.atInput _
      have hOut : G.comp (squareEndParameterHomotopy widthHomotopy 0) =
          y.val.comp widthHomotopy := by
        apply ContinuousMap.ext
        intro z
        change w.map (lengthMap 0,widthHomotopy z) = y.val (widthHomotopy z)
        rw [lengthMap_zero]
        exact w.atOutput _
      refine (signedSquareClass_transverse_reparam_correction Labels false true G
        (fun s ↦ w.atLower (lengthMap s)) (fun s ↦ w.atUpper (lengthMap s))
        widthMap widthMap_zero widthMap_one widthHomotopy widthHomotopy_start
        widthHomotopy_finish widthHomotopy_lower widthHomotopy_upper).trans ?_
      refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact signedSquareClass_length_reparam Labels false true w.map w.atLower w.atUpper
          lengthMap lengthMap_zero lengthMap_one
      · exact signedClass_congr Labels false true hIn (gLo 1) (gHi 1) (capLo x) (capHi x)
      · exact signedClass_congr Labels false true hOut (gLo 0) (gHi 0) (capLo y) (capHi y)
    rw [hsq,map_sub,map_add] at he
    rw [CompactHomotopyEquationPassage.CompactCorrection.balance w A A hEnds, he]
    unfold CompactHomotopyEquationPassage.CompactCorrection.face
      CompactHomotopyEquationPassage.CompactCorrection.curvature curvatureTerm
    ring
  -- Move to rank order exactly once. Chord subtypes carry both genuine
  -- endpoint memberships; there is no choice of a prism off the chord set.
  let src := fun n ↦ sq (T (F.seq n)) i o (u (F.seq n))
  let blocks := fun j ↦ sq (AtTag (e j)) (inp (e j)) (out (e j)) (W (e j))
  let grades := fun j ↦ k (e j)
  let en := fun j ↦ (W (e j)).energy
  have hdebit (n : ℕ) : area (src n - ∑ j, blocks j) =
      Real.pi * ((-1 - ∑ j, grades j : ℤ) : ℝ) := by
    have hs := measured_level low high Qf Qr bf br c δ rfl rfl i o
      (T (F.seq n)) (u (F.seq n)) (-1) (hu _)
    let key := fun x : HamiltonianChord A low.support high.support ↦ endKey A x.val
    obtain ⟨z,hz,_,hi'⟩ := compact_relative_matched_index low high Qf Qr bf br c δ
      rfl rfl h₀ h₁ hw (Zf := ℝ) (Zr := ℝ) (N := N)
      (o := key o) (i := key i) (left := fun j ↦ key (out (e j)))
      (right := fun j ↦ key (inp (e j))) (S := src n) (T := blocks) (k := -1) (l := grades)
      (congrArg key ho) (congrArg key hi) (fun j ↦ congrArg key (hm j)) hs
      (fun j ↦ Or.inl (measured_level low high Qf Qr bf br c δ rfl rfl
        (inp (e j)) (out (e j)) (AtTag (e j)) (W (e j)) (grades j) (hk (e j))))
    rw [← hz,hcal,← hi']
  have hE : Tendsto (fun n ↦ (u (F.seq n)).energy) atTop
      (𝓝 ((∑ j, en j) + Real.pi * ((-1 - ∑ j, grades j : ℤ) : ℝ))) := by
    refine limit_energy area cap (o := o) (i := i)
      (a := fun j ↦ out (e j)) (b := fun j ↦ inp (e j)) ho hi hm
      src blocks grades (fun n ↦ (u (F.seq n)).energy)
      (fun n ↦ (u (F.seq n)).energy - correction (u (F.seq n))) en
      (fun j ↦ en j - correction (W (e j))) ?_
      (fun n ↦ areaAt _ (hn (F.seq n)) i o (u (F.seq n)))
      (fun j ↦ areaAt _ (htj (e j)) (inp (e j)) (out (e j)) (W (e j))) hdebit
    simp only [sub_sub_cancel]
    have horder : (∑ j, correction (W (e j))) = ∑ j, correction (W j) :=
      e.sum_comp (fun j ↦ correction (W j))
    rw [horder]
    exact hc
  have hSep := F.separated (fun a b hne ↦ (hne (Subsingleton.elim a b)).elim)
  have hle : (∑ j, (W j).energy) ≤
      (∑ j, en j) + Real.pi * ((-1 - ∑ j, grades j : ℤ) : ℝ) :=
    seen_energy_le (D := DataAt) (low := fun _ _ ↦ low.support) (U := high.support)
      (x := fun _ ↦ i.val) (y := fun _ ↦ o.val) (u := u) (σ := F.seq)
      F.all hSep (A := fun j ↦ HAt (AtTag j))
      (l := fun _ _ ↦ low.support) (h := fun _ _ ↦ high.support)
      (i := fun j ↦ (inp j).val) (o := fun j ↦ (out j).val) W
      (fun j ↦ ⟨Z j,hseen j⟩) hE
  have hs : (∑ j, grades j) ≤ -1 := by
    have hen : (∑ j, en j) = ∑ j, (W j).energy := e.sum_comp (fun j ↦ (W j).energy)
    rw [← hen] at hle
    by_contra! h'
    have hneg : ((-1 - ∑ j, grades j : ℤ) : ℝ) < 0 := by
      exact_mod_cast sub_neg.mpr h'
    exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg Real.pi_pos hneg)).not_ge hle
  let b := e.symm MainTag
  have hmain : e b = MainTag := e.apply_symm_apply _
  have hne (j) (hj : j ≠ b) : e j ≠ MainTag :=
    fun he ↦ hj (e.injective (he.trans hmain.symm))
  have hlow : -1 ≤ grades b := by
    change -1 ≤ k (e b)
    rw [hmain]
    exact lower
  obtain ⟨hmn,hz⟩ := index_single grades b hlow
    (fun j hj ↦ (hext (e j) (hne j hj)).1) hs
  have hkm : k MainTag = -1 := by rw [← hmain]; exact hmn
  have hpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ with h|h
    · exact h
    have hnn := (identityGrade (inp MainTag) (out MainTag) τ h.symm
      (W MainTag) _ (hk MainTag)).1
    rw [hkm] at hnn
    exact False.elim ((show ¬ (0 : ℤ) ≤ -1 by norm_num) hnn)
  have haux (j : Fin N) : k (.inr j) = 0 ∧ (W (.inr j)).energy = 0 := by
    have hdiff : e.symm (.inr j) ≠ b := by
      intro h
      have heq : (Sum.inr j : Unit ⊕ Fin N) = MainTag :=
        (e.apply_symm_apply _).symm.trans ((congrArg e h).trans hmain)
      cases heq
    have hk0 := hz _ hdiff
    change k (e (e.symm (.inr j))) = 0 at hk0
    rw [e.apply_symm_apply] at hk0
    exact ⟨hk0,(hext (.inr j) (by simp)).2 hk0⟩
  have hsum : (∑ j, grades j) = -1 := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun j _ hj ↦ hz j hj),hmn]
  have hen : (∑ j, en j) = (W MainTag).energy := by
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)
      (fun j _ hj ↦ (hext (e j) (hne j hj)).2 (hz j hj))]
    change (W (e b)).energy = _
    rw [hmain]
  have htotal : Tendsto (fun n ↦ (u (F.seq n)).energy) atTop (𝓝 (W MainTag).energy) := by
    simpa only [hsum,hen,sub_self,Int.cast_zero,mul_zero,add_zero] using hE
  -- The boundary clock is constant. The actual datum of the layer
  -- remains H at the limiting length, including both transitions.
  let X := bundle (W MainTag) (fun _ ↦ 0) 0 0
  have hzero : ∀ n, F.all MainTag n = 0 := fun _ ↦ rfl
  have hr : Recorded (D := DataAt) (low := fun _ _ ↦ low.support) (U := high.support)
      (i := i.val) (o := o.val) u η F.seq (F.all MainTag) X :=
    ⟨Z MainTag,hseen MainTag,hp.1.2.2.1⟩
  have hclear := clear_principal (D := DataAt) (low := fun _ _ ↦ low.support)
    (U := high.support) (i := i.val) (o := o.val) u (X := X) hzero hη hr htotal
  refine ⟨hpos,hkm,haux,htotal,hclear,?_,
    principal_vanishing (D := DataAt) (low := fun _ _ ↦ low.support)
      (U := high.support) (i := i.val) (o := o.val) u (X := X) hzero hclear htotal⟩
  intro j χ hχ hpays
  have hfar : Tendsto (fun n ↦ |F.c j n|) atTop atTop := by
    simpa only [sub_zero] using F.far j ()
  exact no_far_payment (D := DataAt) (low := fun _ _ ↦ low.support)
    (U := high.support) (i := i.val) (o := o.val) u (X := X)
    hzero hclear htotal hfar hχ hpays

end JainFirst.Unconditional.CompactRelativeEnergy

/-- info: 'JainFirst.Unconditional.CompactRelativeEnergy.finite_measured_neg_one_no_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactRelativeEnergy.finite_measured_neg_one_no_loss
