module

public import JainFirst.Floer.SplitProductProjection
public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Floer.SplitProductStrips
import all JainFirst.Floer.SplitProductProjection
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Topology.Perfect

/-! If both actual factor strips move, independently translating one gives a
continuous injective real family in the genuine product translation quotient.
Thus that product strip cannot be an isolated point. No Fredholm or expected
dimension hypothesis enters this direction of the rigid product comparison. -/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  {x y : HamiltonianChord P (L₀ ×ˢ K₀) (L₁ ×ˢ K₁)}
  (u : Strip P x y)
  (hB : (stripSnd A B P hAform hBform hH hJ u).Nonstationary)

/-- Independently shift the first actual factor, keeping the second fixed. -/
def relativeShiftRepresentative (a : ℝ) : {v : Strip P x y // v.Nonstationary} := by
  let v := stripPair A B P hAform hBform hH hJ
    ((stripFst A B P hAform hBform hH hJ u).longitudinalShift a)
    (stripSnd A B P hAform hBform hH hJ u)
  refine ⟨v, ?_⟩
  obtain ⟨s, s', t, ht⟩ := hB
  exact ⟨s, s', t, fun he ↦ ht (by
    simpa only [v, stripPair, ContinuousMap.prod_eval] using congrArg Prod.snd he)⟩

/-- This is the native compact-open topology on actual strip maps. -/
theorem continuous_relativeShiftRepresentative :
    Continuous (relativeShiftRepresentative A B P hAform hBform hH hJ u hB) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.2
  change Continuous (fun a : ℝ ↦
    (compactStripShift a (stripFst A B P hAform hBform hH hJ u).map).prodMk
      (stripSnd A B P hAform hBform hH hJ u).map)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp
    ((continuous_compactStripShift.comp (continuous_fst.prodMk continuous_const)).prodMk
      continuous_snd)).prodMk
        ((stripSnd A B P hAform hBform hH hJ u).map.continuous.comp continuous_snd)

/-- The relative translation parameter gives points of the unchanged native
translation quotient. -/
def relativeShiftPoint (a : ℝ) : StripModuli x y :=
  JainFirst.NativeInterface.V2.stripPoint P x y (relativeShiftRepresentative A B P hAform hBform hH hJ u hB a)

theorem continuous_relativeShiftPoint :
    Continuous (relativeShiftPoint A B P hAform hBform hH hJ u hB) :=
  continuous_quotient_mk'.comp
    (continuous_relativeShiftRepresentative A B P hAform hBform hH hJ u hB)

/-- Trivial longitudinal stabilizers of both nonstationary factors prevent
any relative shift from being absorbed by the common quotient action. -/
theorem relativeShiftPoint_injective
    (hA : (stripFst A B P hAform hBform hH hJ u).Nonstationary) :
    Injective (relativeShiftPoint A B P hAform hBform hH hJ u hB) := by
  intro a b hab
  obtain ⟨r, hr⟩ := Quotient.exact hab
  have hsecond : compactStripShift r (stripSnd A B P hAform hBform hH hJ u).map =
      (stripSnd A B P hAform hBform hH hJ u).map := by
    apply compactStripMap_ext
    intro s t
    rw [compactStripShift_finite]
    simpa only [relativeShiftRepresentative, stripPair, ContinuousMap.prod_eval] using
      (congrArg Prod.snd (hr s t)).symm
  have hr0 := ((stripSnd A B P hAform hBform hH hJ u).compactStripShift_eq_self_iff hB r).1 hsecond
  subst r
  have hfirst : compactStripShift a (stripFst A B P hAform hBform hH hJ u).map =
      compactStripShift b (stripFst A B P hAform hBform hH hJ u).map := by
    apply compactStripMap_ext
    intro s t
    have he := congrArg Prod.fst (hr s t)
    simpa only [relativeShiftRepresentative, stripPair, Strip.longitudinalShift_map,
      ContinuousMap.prod_eval, compactStripShift_finite, add_zero] using he
  have hperiod : compactStripShift (b - a) (stripFst A B P hAform hBform hH hJ u).map =
      (stripFst A B P hAform hBform hH hJ u).map := by
    rw [sub_eq_add_neg, add_comm b (-a), compactStripShift_add, ← hfirst,
      ← compactStripShift_add, neg_add_cancel, compactStripShift_zero]
  exact (sub_eq_zero.mp
    (((stripFst A B P hAform hBform hH hJ u).compactStripShift_eq_self_iff hA (b - a)).1
      hperiod)).symm

theorem relativeShiftPoint_zero (hu : u.Nonstationary) :
    relativeShiftPoint A B P hAform hBform hH hJ u hB 0 = JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩ := by
  apply Quotient.sound
  refine ⟨0, fun s t ↦ ?_⟩
  simp only [relativeShiftRepresentative, stripPair, Strip.longitudinalShift_map,
    ContinuousMap.prod_eval, compactStripShift_finite, add_zero]
  rfl

include hB in
/-- A genuine product strip whose factors both move is not isolated in the
native translation quotient. This proves a geometric exclusion directly. -/
theorem not_isolated_of_both_nonstationary (hu : u.Nonstationary)
    (hA : (stripFst A B P hAform hBform hH hJ u).Nonstationary) :
    ¬ IsOpen ({JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩} : Set (StripModuli x y)) := by
  intro hopen
  let f := relativeShiftPoint A B P hAform hBform hH hJ u hB
  have hf := continuous_relativeShiftPoint A B P hAform hBform hH hJ u hB
  have hinj := relativeShiftPoint_injective A B P hAform hBform hH hJ u hB hA
  have h0 : f 0 = JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩ :=
    relativeShiftPoint_zero A B P hAform hBform hH hJ u hB hu
  have hpre : f ⁻¹' {JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩} = ({0} : Set ℝ) := by
    ext a
    change f a = JainFirst.NativeInterface.V2.stripPoint P x y ⟨u, hu⟩ ↔ a = 0
    rw [← h0]
    exact hinj.eq_iff
  have hopen0 : IsOpen ({0} : Set ℝ) := by
    rw [← hpre]
    exact hopen.preimage hf
  exact (Filter.NeBot.ne (inferInstance : Filter.NeBot (𝓝[≠] (0 : ℝ))))
    ((isOpen_singleton_iff_punctured_nhds (0 : ℝ)).mp hopen0)

end JainFirst.Floer.SplitProduct
