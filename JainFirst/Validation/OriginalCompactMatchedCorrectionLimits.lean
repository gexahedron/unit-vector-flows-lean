module

public import JainFirst.Validation.OriginalCompactFiniteHeldSignedTransition
public import JainFirst.Validation.OriginalCompactInfiniteHeldSignedTransition
public import JainFirst.Pairwise.HamiltonianImageContinuationClassArea
public import JainFirst.Floer.FixedHamiltonianContinuation
public import JainFirst.StripEnergyClass
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationCurvature
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.Floer.StripDomain
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Unconditional.MovingHomotopyLevels.Centres
import all JainFirst.Unconditional.MovingHomotopyLevels.Region
import all JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# The physical correction on one matched compact extraction

We take the limit of actual full-width symplectic windows, not an area
assigned from the desired balance. Multiplicities are the occupied tags
of the given extraction. Their rank order is used for the endpoint sum;
no convergence of the escaping autonomous maps is needed for this step.
The clock at negative length enters the intermediate datum; the positive
clock leaves it. Between the clocks the Hamiltonian is that of B, not A.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection

open JainFirst.Analysis Floer JainFirst.Unconditional.ContinuationData
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationCurvature
  MovingHomotopyLevels JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

variable {E : Type} [Fintype E]
local notation "Target" => (Dart E → UnitSphere)
local notation "Ω" => sphereProductForm (Dart E)
local notation "R2" => (ℝ × ℝ)
local notation "EndPath" => C(ChordInterval,Target)

variable {D : Floer.ContinuationData (sphereProductForm (Dart E))}
  {low high : Set (Dart E → UnitSphere)} {i o : C(ChordInterval,Dart E → UnitSphere)}

/-- Actual energy minus ordinary area. The two rails are fixed along every level. -/
def correction (w : ContinuationStrip D (fun _ ↦ low) (fun _ ↦ high) i o) : ℝ :=
  w.energy - limUnder atTop (fun n : ℕ ↦
    ∫ z in Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (0 : ℝ) 1,
      stripSymplecticAreaDensity Ω (stripMap w.map) z)

def curvature (w : ContinuationStrip D (fun _ ↦ low) (fun _ ↦ high) i o) : ℝ :=
  ∫ z in Floer.openStrip, D.curvature z (stripMap w.map z)

def face (L : StripData Ω) (p : EndPath) : ℝ :=
  continuationEndIntegral (fun t x ↦ L.hamiltonian (t,x)) p

theorem balance (w : ContinuationStrip D (fun _ ↦ low) (fun _ ↦ high) i o)
    (L R : StripData Ω) {r : ℝ}
    (he : D.CylindricalEnds r (fun t x ↦ L.hamiltonian (t,x))
      (fun t x ↦ R.hamiltonian (t,x))) :
    correction w = face R i - face L o - curvature w := by
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hb
  have hw := w.tendsto_integral_symplecticArea_full_windows_with_curvature
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate he
    L.hamiltonian.contMDiff.continuous R.hamiltonian.contMDiff.continuous ha hb
  rw [correction, hw.limUnder_eq]
  unfold face curvature
  ring

variable {A B : StripData (sphereProductForm (Dart E))} {T : ℕ → ℝ}
  {x y : ℕ → C(ChordInterval,Dart E → UnitSphere)}
  {N m : ℕ} {P : (ℕ → ℕ) → (ℕ → ℝ) → Prop}

/-- Take the ends of each row from its own datum and actual full paths.
The ordering is an equivalence onto the entire occupied index type. -/
private theorem sum_on_order
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (σ : ℕ → ℕ) (hnn : ∀ᶠ n in atTop, 0 ≤ T (σ n))
    {J : Type} [Fintype J] (e : Fin (m+1) ≃ J)
    (L R : J → StripData Ω) (data : J → Floer.ContinuationData Ω)
    (inp out : J → EndPath)
    (W : ∀ j, ContinuationStrip (data j) (fun _ ↦ low) (fun _ ↦ high) (inp j) (out j))
    (hCyl : ∀ j, ∃ r : ℝ, (data j).CylindricalEnds r
      (fun t z ↦ (L j).hamiltonian (t,z)) (fun t z ↦ (R j).hamiltonian (t,z)))
    (hL : L (e 0) = A) (hR : R (e (Fin.last m)) = A)
    (hJoin : ∀ j : Fin m, R (e j.castSucc) = L (e j.succ))
    (hm : ∀ j : Fin m, inp (e j.castSucc) = out (e j.succ))
    (hx : ∀ᶠ n in atTop, x (σ n) = inp (e (Fin.last m)) ∧ y (σ n) = out (e 0))
    (hκ : Tendsto (fun n ↦ -curvature (u (σ n))) atTop
      (𝓝 (-(∑ j, curvature (W j))))) :
    Tendsto (fun n ↦ correction (u (σ n))) atTop (𝓝 (∑ j, correction (W j))) := by
  let p (j : J) := face (R j) (inp j)
  let q (j : J) := face (L j) (out j)
  have hm' : (∑ j : Fin m, p (e j.castSucc)) = ∑ j : Fin m, q (e j.succ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold p q
    rw [hJoin j, hm j]
  have hs : (∑ j, (p j - q j)) = p (e (Fin.last m)) - q (e 0) := by
    rw [Finset.sum_sub_distrib, ← e.sum_comp p, ← e.sum_comp q,
      Fin.sum_univ_castSucc (fun j ↦ p (e j)), Fin.sum_univ_succ (fun j ↦ q (e j)), hm']
    ring
  have he : (∑ j, correction (W j)) =
      (p (e (Fin.last m)) - q (e 0)) + (-(∑ j, curvature (W j))) := by
    calc
      _ = ∑ j, (p j - q j - curvature (W j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨_, hj⟩ := hCyl j
        exact balance (W j) (L j) (R j) hj
      _ = _ := by rw [Finset.sum_sub_distrib, hs, sub_eq_add_neg]
  rw [he]
  refine (hκ.const_add (p (e (Fin.last m)) - q (e 0))).congr' ?_
  filter_upwards [hnn, hx] with n hn hx'
  rw [balance (u (σ n)) A A (selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c hn)]
  have hp : p (e (Fin.last m)) = face A (x (σ n)) := by
    unfold p
    rw [hR, hx'.1]
  have hq : q (e 0) = face A (y (σ n)) := by
    unfold q
    rw [hL, hx'.2]
  rw [hp,hq]
  ring

/-- The prescribed H at τ (also at zero) and all original A levels,
in the supplied order. Only the two outer paths must eventually equal
those of the source; neither is forced onto the central strip. -/
theorem finite_limit_on_matched_levels
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (F : Extra (fun (_ : Unit) (_ : ℕ) ↦ (0 : ℝ)) P N)
    (e : Fin (m+1) ≃ (Unit ⊕ Fin N))
    {τ ε K : ℝ} {Z : Finset R2} {v : R2 → Target}
    (hTnn : ∀ n, 0 ≤ T n) (hT : Tendsto (T ∘ F.seq) atTop (𝓝 τ))
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ ε K F.seq (F.all (.inl ())) (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) Z v)
    (inp out : Unit ⊕ Fin N → HamiltonianChord A low high)
    (W : ∀ j : Unit ⊕ Fin N, ContinuationStrip
      (Sum.elim (fun _ ↦ selectedCompactRelativeData Qf Qr bf br τ c)
        (fun _ ↦ Floer.ContinuationData.ofStripData A) j)
      (fun _ ↦ low) (fun _ ↦ high) (inp j).val (out j).val)
    (off : ∀ z ∈ Floer.closedStrip \ (Z : Set R2), stripMap (W (.inl ())).map z = v z)
    (hm : ∀ j : Fin m, (inp (e j.castSucc)).val = (out (e j.succ)).val)
    (hx : ∀ᶠ n in atTop, x (F.seq n) = (inp (e (Fin.last m))).val ∧
      y (F.seq n) = (out (e 0)).val) :
    Tendsto (fun n ↦ correction (u (F.seq n))) atTop (𝓝 (∑ j, correction (W j))) := by
  refine sum_on_order Qf Qr bf br c u F.seq (Eventually.of_forall fun n ↦ hTnn (F.seq n))
    e (fun _ ↦ A) (fun _ ↦ A)
    (Sum.elim (fun _ ↦ selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ Floer.ContinuationData.ofStripData A))
    (fun j ↦ (inp j).val) (fun j ↦ (out j).val) W ?_ rfl rfl (fun _ ↦ rfl) hm hx ?_
  · rintro (_|_)
    · have ht : 0 ≤ τ := ge_of_tendsto hT (Eventually.of_forall fun n ↦ hTnn (F.seq n))
      exact ⟨τ+1,selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c ht⟩
    · exact ⟨1,fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩
  · have hs : (∑ j, curvature (W j)) = curvature (W (.inl ())) := by
      refine Finset.sum_eq_single_of_mem (Sum.inl () : Unit ⊕ Fin N) (Finset.mem_univ _) ?_
      rintro (a|j) _ hne
      · cases a
        exact (hne rfl).elim
      · exact (Floer.ContinuationData.ofStripData A).integral_curvature_eq_zero_of_fixed_hamiltonian
          (K := fun t z ↦ A.hamiltonian (t,z)) (fun _ _ ↦ rfl) (stripMap (W (.inr j)).map)
    rw [hs]
    exact finite_held_signed_transition_limit Qf Qr bf br c u F hTnn hT h (inp (.inl ()))
      (out (.inl ())) (W (.inl ())) off

/-- The true intermediate autonomous datum at an occupied auxiliary tag.
In the outgoing problem B is the transported upper-image datum. -/
def auxiliary (A B : StripData Ω) (e : Fin (m+1) ≃ (Bool ⊕ Fin N)) (j : Fin N) :
    StripData Ω :=
  if e.symm (.inl false) < e.symm (.inr j) ∧ e.symm (.inr j) < e.symm (.inl true)
  then B else A

def outputDatum (A B : StripData Ω) (e : Fin (m+1) ≃ (Bool ⊕ Fin N)) :
    Bool ⊕ Fin N → StripData Ω :=
  Sum.elim (fun b : Bool ↦ if b then B else A) (auxiliary A B e)

def inputDatum (A B : StripData Ω) (e : Fin (m+1) ≃ (Bool ⊕ Fin N)) :
    Bool ⊕ Fin N → StripData Ω :=
  Sum.elim (fun b : Bool ↦ if b then A else B) (auxiliary A B e)

/-- The data to which the matched paths belong agree automatically,
including at the extreme occupied ranks and at consecutive directed clocks. -/
theorem datum_joins (A B : StripData Ω) (e : Fin (m+1) ≃ (Bool ⊕ Fin N))
    (h : e.symm (.inl false) < e.symm (.inl true)) :
    outputDatum A B e (e 0) = A ∧ inputDatum A B e (e (Fin.last m)) = A ∧
    ∀ j : Fin m, inputDatum A B e (e j.castSucc) = outputDatum A B e (e j.succ) := by
  have read (k : Bool ⊕ Fin N) :
      outputDatum A B e k =
        (if e.symm (.inl false) < e.symm k ∧ e.symm k ≤ e.symm (.inl true) then B else A) ∧
      inputDatum A B e k =
        (if e.symm (.inl false) ≤ e.symm k ∧ e.symm k < e.symm (.inl true) then B else A) := by
    cases k with
    | inl b =>
      cases b <;> simp [outputDatum,inputDatum,h]
    | inr j =>
      have h₀ : e.symm (.inl false) ≠ e.symm (.inr j) := by
        intro hj
        cases e.symm.injective hj
      have h₁ : e.symm (.inr j) ≠ e.symm (.inl true) := by
        intro hj
        cases e.symm.injective hj
      have hr : e.symm (.inr j) ≤ e.symm (.inl true) ↔
          e.symm (.inr j) < e.symm (.inl true) := by omega
      have hl : e.symm (.inl false) ≤ e.symm (.inr j) ↔
          e.symm (.inl false) < e.symm (.inr j) := by omega
      simp [outputDatum,inputDatum,auxiliary,hr,hl]
  refine ⟨?_,?_,fun j ↦ ?_⟩
  · have hf : ¬ (e.symm (.inl false) < 0 ∧ 0 ≤ e.symm (.inl true)) :=
      fun h₀ ↦ (not_lt_of_ge (Fin.zero_le _)) h₀.1
    rw [(read _).1, e.symm_apply_apply, ite_eq_right hf]
  · have hr : ¬ (e.symm (.inl false) ≤ Fin.last m ∧ Fin.last m < e.symm (.inl true)) := by
      exact fun h₀ ↦ (not_lt_of_ge (Fin.le_last _)) h₀.2
    rw [(read _).2, e.symm_apply_apply, ite_eq_right hr]
  · rw [(read _).2, (read _).1, e.symm_apply_apply, e.symm_apply_apply]
    have he : (e.symm (.inl false) ≤ j.castSucc ∧ j.castSucc < e.symm (.inl true)) ↔
        (e.symm (.inl false) < j.succ ∧ j.succ ≤ e.symm (.inl true)) := by
      simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [he]

def longDatum (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br : HilbertParameters) (e : Fin (m+1) ≃ (Bool ⊕ Fin N)) :
    Bool ⊕ Fin N → Floer.ContinuationData Ω :=
  Sum.elim (fun b : Bool ↦ if b then Qr.family.data br else Qf.family.data bf)
    (fun j ↦ Floer.ContinuationData.ofStripData (auxiliary A B e j))

/-- The two prescribed windows of one infinite-neck order and all its
occupied autonomous levels. The two directed rows need not be adjacent. -/
theorem infinite_limit_on_matched_levels
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    (F : Extra (transition T) P N)
    (e : Fin (m+1) ≃ (Bool ⊕ Fin N))
    (horder : e.symm (.inl false) < e.symm (.inl true))
    {ε K : ℝ} {Zf Zr : Finset R2} {vf vr : R2 → Target}
    (hT : Tendsto (T ∘ F.seq) atTop atTop)
    (hf : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ ε K F.seq (F.all (.inl false)) (Qf.family.data bf) (fun _ ↦ low) Zf vf)
    (hr : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ ε K F.seq (F.all (.inl true)) (Qr.family.data br) (fun _ ↦ low) Zr vr)
    (inp : ∀ j, HamiltonianChord (inputDatum A B e j) low high)
    (out : ∀ j, HamiltonianChord (outputDatum A B e j) low high)
    (W : ∀ j, ContinuationStrip (longDatum Qf Qr bf br e j)
      (fun _ ↦ low) (fun _ ↦ high) (inp j).val (out j).val)
    (offF : ∀ z ∈ Floer.closedStrip \ (Zf : Set R2), stripMap (W (.inl false)).map z = vf z)
    (offR : ∀ z ∈ Floer.closedStrip \ (Zr : Set R2), stripMap (W (.inl true)).map z = vr z)
    (hm : ∀ j : Fin m, (inp (e j.castSucc)).val = (out (e j.succ)).val)
    (hx : ∀ᶠ n in atTop, x (F.seq n) = (inp (e (Fin.last m))).val ∧
      y (F.seq n) = (out (e 0)).val) :
    Tendsto (fun n ↦ correction (u (F.seq n))) atTop (𝓝 (∑ j, correction (W j))) := by
  obtain ⟨hL,hR,hJoin⟩ := datum_joins A B e horder
  refine sum_on_order Qf Qr bf br c u F.seq (hT.eventually (eventually_ge_atTop 0))
    e (outputDatum A B e) (inputDatum A B e) (longDatum Qf Qr bf br e)
    (fun j ↦ (inp j).val) (fun j ↦ (out j).val) W ?_ hL hR hJoin hm hx ?_
  · rintro (b|j)
    · cases b with
      | false => exact ⟨1,Qf.family.cylindricalEnds bf⟩
      | true => exact ⟨1,Qr.family.cylindricalEnds br⟩
    · exact ⟨1,fun _ _ _ _ ↦ rfl,fun _ _ _ _ ↦ rfl⟩
  · have hs : (∑ j, curvature (W j)) =
        curvature (W (.inl false)) + curvature (W (.inl true)) := by
      let f : Bool ⊕ Fin N := .inl false
      let r : Bool ⊕ Fin N := .inl true
      calc
        _ = ∑ j ∈ ({f,r} : Finset (Bool ⊕ Fin N)), curvature (W j) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          rintro (b|j) _ h
          · cases b <;> simp [f,r] at h
          · let S := auxiliary A B e j
            exact (Floer.ContinuationData.ofStripData S).integral_curvature_eq_zero_of_fixed_hamiltonian
              (K := fun t z ↦ S.hamiltonian (t,z)) (fun _ _ ↦ rfl) (stripMap (W (.inr j)).map)
        _ = _ := by simp [f,r]
    rw [hs]
    exact infinite_held_signed_transition_limit Qf Qr bf br c u F hT hf hr
      (inp (.inl false)) (out (.inl false)) (W (.inl false)) offF
      (inp (.inl true)) (out (.inl true)) (W (.inl true)) offR

end JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.balance

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.finite_limit_on_matched_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.finite_limit_on_matched_levels

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.datum_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.datum_joins

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.infinite_limit_on_matched_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.CompactCorrection.infinite_limit_on_matched_levels
