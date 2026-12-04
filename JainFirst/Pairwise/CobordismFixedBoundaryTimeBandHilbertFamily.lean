module

public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingHilbertFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryCrossIncomingFixedTime
public import JainFirst.Pairwise.NativeFloerConfinement

/-! Compatibility and a common rectangle retain genuine open time collars
for the zero-H cross-incoming family. -/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Distributions Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift
open JainFirst.Native.Slice.Block.F3
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 180000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [CompactSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I
local notation "Time" => ℝ × M
local notation "Λ" => HilbertParameters
local notation "EM" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × E)
local notation "EMOp" => (EM →L[ℝ] EM)
local notation "EndAt" x:max => TangentSpace IM x →L[ℝ] TangentSpace IM x


/-- The active box uses the same real bound as the confinement theorem. -/
def cobordismFixedBoundary_timeBandWindow (C R a b : ℝ) (τ : ℝ → ℝ) : Set Time :=
  let Z := 8 * R * horizontalTraceRotation.im
  {q | q.1 ∈ Ioo a b ∧ |q.2.1.1.re| < C ∧ q.2.1.1.im ∈ Ioo (Z/4) (3*Z/4) ∧
    q.2.1.1.im ≠ τ q.2.1.1.re}

omit [ChartedSpace H N] [IsManifold I ∞ N] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] [CompactSpace N] in
theorem isOpen_cobordismFixedBoundary_timeBandWindow
    (C R a b : ℝ) {τ : ℝ → ℝ} (hτ : Continuous τ) :
    IsOpen (cobordismFixedBoundary_timeBandWindow (N := N) C R a b τ) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_snd.fst.fst))
        continuous_const).inter
      ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_snd.fst.fst)).inter
        (isClosed_eq (Complex.continuous_im.comp continuous_snd.fst.fst)
          (hτ.comp (Complex.continuous_re.comp continuous_snd.fst.fst))).isOpen_compl))

omit [ChartedSpace H N] [IsManifold I ∞ N] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem isCompact_closure_cobordismFixedBoundary_timeBandWindow
    {C R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (hb : b < 1) (τ : ℝ → ℝ) :
    IsCompact (closure (cobordismFixedBoundary_timeBandWindow (N := N) C R a b τ)) := by
  have hK := isCompact_closure_cobordismFixedBoundary_innerFreeWindow (N := N) (C := C) (R := R) τ
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro q hq
  have ht : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hq.1.1,hq.1.2.trans hb⟩
  let Z := 8 * R * horizontalTraceRotation.im
  have hZ : 0 < Z := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hre := abs_lt.mp hq.2.1
  have him := hq.2.2.1
  change q.2.1.1.im ∈ Ioo (Z/4) (3*Z/4) at him
  have hw : q.2.1.1 ∈ cobordismFixedBoundary_transitionRegion C R := by
    change q.2.1.1.re ∈ Ioo (-(C+1)) (C+1) ∧ q.2.1.1.im ∈ Ioo 0 Z
    exact ⟨⟨by linarith [hre.1],by linarith [hre.2]⟩,
      ⟨by linarith [him.1],by linarith [him.2]⟩⟩
  exact ⟨ht,⟨hw,him⟩,hq.2.2.2⟩


/-- For one bounded proper-stage box with literal horizontal boundary tails,
the same relative family works inside a uniform interior time band.
It fixes the whole lower graph pointwise; an open freezing neighborhood
of that graph is not part of this result. -/
theorem exists_cobordismFixedBoundary_crossIncoming_oneTimeBandFamily
    {R C B a b : ℝ} (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hB : 3*(8 * R * horizontalTraceRotation.im)/4 ≤ B)
    (τ : ℝ → ℝ) (hτ : Continuous τ) (P' : Set (Pair × N)) (rest : Set N)
    (form : SmoothTwoForm IM M) (hform : form.IsNondegenerate)
    (i : M → W) (normalize : W → M)
    {U : Set W} (hU : IsOpen U) (hi : ContMDiff IM 𝓘(ℝ, W) ∞ i)
    (hiClosed : IsClosedEmbedding i)
    (hN : ContMDiffOn 𝓘(ℝ, W) IM ∞ normalize U)
    (hdom : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (base : StripData form) (hZero : ∀ t y, base.hamiltonian (t,y) = 0)
    (F : Finset ℝ)
    (hL₀ : ∀ x ∈ cobordismFixedBoundaryLower τ P', |x.1.1.im| ≤ B ∧
      (C < |x.1.1.re| → x.1.1.im ∈ F))
    (hL₁ : ∀ x ∈ cobordismFixedBoundaryUpper hR rest, |x.1.1.im| ≤ B ∧
      (C < |x.1.1.re| → x.1.1.im ∈ F))
    (hChord : ∀ x ∈ cobordismFixedBoundaryLower τ P' ∩ cobordismFixedBoundaryUpper hR rest,
      x.1.1 ∈ NativeFloerConfinement.window C B)
    (hSplit : let proj := cobordismFixedBoundary_planarProjection (N := N) (I := I)
      ∀ (t : ℝ) (x : M), (proj x).im = τ (proj x).re ∨ C ≤ |(proj x).re| ∨ B < |(proj x).im| →
        ∀ v : TangentSpace IM x,
          mvfderiv IM proj x (base.complexStructure.tangentEndomorphism (t,x) v) =
            Complex.I * mvfderiv IM proj x v) :
    let O := cobordismFixedBoundary_timeBandWindow (N := N) C R a b τ
    let J := base.complexStructure.freezeSmooth 0
    ∃ (C₀ : ∀ q : Time, EndAt q.2) (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ)
      (r : ℝ) (family : Λ → StripData form),
      0 < r ∧ ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ interior (D : Set (ℝ × W)) ∧
      IsCompact (closure O) ∧ closure O ⊆ {q | q.1 ∈ Icc a b} ∧
      (∀ q : Time, χ (q.1,i q.2) ≠ 0 ↔ q ∈ O) ∧
      (∀ q : Time, (C₀ q).toLinearMap ∈
        (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2)) ∧
      (∀ q : Time, base.complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show EMOp from J.toEndomorphism q.2) (C₀ q)) ∧
      (∀ a, (family a).hamiltonian = base.hamiltonian) ∧
      JointStripComplexSmooth (fun a ↦ (family a).complexStructure) ∧
      (∀ a (q : Time),
        (fun Z : EndAt q.2 ↦
          Z.toLinearMap ∈ (hform.symplecticFormAt q.2).compatibleCayleyBall (J.almostComplexStructureAt q.2) ∧
          (show EMOp from (family a).complexStructure.tangentEndomorphism q) =
            compatibleCayleyFormula (V := EM) (show EMOp from J.toEndomorphism q.2)
              (show EMOp from Z))
          (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
            ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q)) ∧
      (∀ a q, (a = 0 ∨ q ∉ O) →
        (family a).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q) ∧
      ∀ f {input output : HamiltonianChord (family f) (cobordismFixedBoundaryLower τ P')
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip (family f) input output),
        ((input.val chordStart).1.1.im = 0 ∧
           (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
         (output.val chordStart).1.1.im = 0 ∧
           (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im) →
        (∀ (out : Bool) (t : ChordInterval), ((t : ℝ), (if out then output else input).val t) ∉ closure O) ∧
        ∃ z ∈ openStrip, (z.2,stripMap u.map z) ∈ O := by
  let O := cobordismFixedBoundary_timeBandWindow (N := N) C R a b τ
  let proj := cobordismFixedBoundary_planarProjection (N := N) (I := I)
  let Z := 8 * R * horizontalTraceRotation.im
  have hZ : 0 < Z := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  have hO : IsOpen O := isOpen_cobordismFixedBoundary_timeBandWindow C R a b hτ
  have hOC : IsCompact (closure O) := isCompact_closure_cobordismFixedBoundary_timeBandWindow hR ha hb τ
  have hTime : closure O ⊆ {q | q.1 ∈ Icc a b} :=
    closure_minimal (fun _ hq ↦ Ioo_subset_Icc_self hq.1)
      (isClosed_Icc.preimage continuous_fst)
  have hHeight : closure O ⊆ {q | q.2.1.1.im ∈ Icc (Z/4) (3*Z/4)} :=
    closure_minimal (fun _ hq ↦ Ioo_subset_Icc_self hq.2.2.1)
      (isClosed_Icc.preimage (Complex.continuous_im.comp continuous_snd.fst.fst))
  obtain ⟨C₀,D,χ,_,r,family,hC₀,hBase,hχ,_,hActive,hD,_,hr,hHam,hSmooth,hEq,hF⟩ :=
    exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion form hform i normalize
      hU hi hiClosed hN hdom hleft base hO hOC
  refine ⟨C₀,D,χ,r,family,hr,hχ,hD,hOC,hTime,hActive,hC₀,hBase,hHam,hSmooth,hEq,hF,?_⟩
  intro f input output u hEnds
  have hZero' (t : ℝ) (x : M) : (family f).hamiltonian (t,x) = 0 := by
    rw [hHam f]
    exact hZero t x
  have hJS (t : ℝ) (x : M) (hx : (proj x).im = τ (proj x).re ∨ C ≤ |(proj x).re| ∨ B < |(proj x).im|)
      (v : TangentSpace IM x) :
      mvfderiv IM proj x ((family f).complexStructure.tangentEndomorphism (t,x) v) =
        Complex.I * mvfderiv IM proj x v := by
    have hOff : (t,x) ∉ O := by
      intro hq
      rcases hx with hg | hr | hb
      · exact hq.2.2.2 hg
      · exact (not_lt_of_ge hr) hq.2.1
      · have hh : x.1.1.im ∈ Ioo (Z/4) (3*Z/4) := hq.2.2.1
        have hp : 0 < x.1.1.im := (by linarith : 0 < Z/4).trans hh.1
        change B < |x.1.1.im| at hb
        rw [abs_of_pos hp] at hb
        exact (not_lt_of_ge ((le_of_lt hh.2).trans hB)) hb
    rw [hF f (t,x) (Or.inr hOff)]
    exact hSplit t x hx v
  obtain ⟨hOut,hIn⟩ := cobordismFixedBoundary_actual_end_faces hR τ P' rest
    (family f) hZero' u
  have hiL : input.val chordStart ∈ cobordismFixedBoundaryLower τ P' ∩
      cobordismFixedBoundaryUpper hR rest := by
    refine ⟨?_,?_⟩
    · rw [← hIn chordStart]; exact u.atLower chordFinish
    · rw [← hIn chordFinish]; exact u.atUpper chordFinish
  have hoL : output.val chordStart ∈ cobordismFixedBoundaryLower τ P' ∩
      cobordismFixedBoundaryUpper hR rest := by
    refine ⟨?_,?_⟩
    · rw [← hOut chordStart]; exact u.atLower chordStart
    · rw [← hOut chordFinish]; exact u.atUpper chordStart
  have hWin := NativeFloerConfinement.native_strip_mem_window proj u C B F
    (fun t ↦ by
      rw [Native.Gluing.chord_constant_of_zeroHamiltonian (family f) hZero' input t]
      exact hChord _ hiL)
    (fun t ↦ by
      rw [Native.Gluing.chord_constant_of_zeroHamiltonian (family f) hZero' output t]
      exact hChord _ hoL)
    hL₀ hL₁
    (fun t x hx v ↦ hJS t x (Or.inr (by
      change ¬(|(proj x).re| ≤ C ∧ |(proj x).im| ≤ B) at hx
      by_cases hr : C ≤ |(proj x).re|
      · exact Or.inl hr
      · exact Or.inr (lt_of_not_ge (fun hi ↦ hx ⟨(lt_of_not_ge hr).le,hi⟩)))) v)
    (fun t x _ ↦ by
      rw [funext (hZero' t), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero])
  refine ⟨?_,cobordismFixedBoundary_crossIncoming_offGraph_inTimeBand_strictReal hR τ P' rest
    (family f) u hZero' hEnds hC ha hab hb
    (fun t x hx v ↦ hJS t x (hx.elim Or.inl (fun he ↦ Or.inr (Or.inl he.ge))) v)
    (fun p ↦ (hWin p).1)⟩
  intro out t ht
  have ht' := hHeight ht
  change ((if out then output else input).val t).1.1.im ∈ Icc (Z/4) (3*Z/4) at ht'
  cases out
  · simp only [Bool.false_eq_true, ite_false] at ht'
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian (family f) hZero' input t] at ht'
    rcases hEnds with ⟨hh,_⟩ | ⟨_,hh⟩ <;> rw [hh] at ht' <;>
      exact False.elim (by linarith [ht'.1,ht'.2])
  · simp only [ite_true] at ht'
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian (family f) hZero' output t] at ht'
    rcases hEnds with ⟨_,hh⟩ | ⟨hh,_⟩ <;> rw [hh] at ht' <;>
      exact False.elim (by linarith [ht'.1,ht'.2])

end JainFirst.Pairwise
