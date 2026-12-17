module

public import JainFirst.Pairwise.NativeTrineCoherentPhaseEquations
public import JainFirst.Pairwise.NativeTrinePhasePositionConvergence
public import JainFirst.Pairwise.NativeTrineRegionalTranslationAlignment
public import JainFirst.Unconditional.TrineCoherentCorrections.Regional

import all JainFirst.Floer.StripTopologyCore

/-!
# Neck injectivity for the original coherent local-trine family

The original two physical phases vanish exactly at the two component
positions. Uniform exterior convergence first localizes any translation
identifying two long-neck physical maps. Local uniqueness of the same
retained phase positions then determines both the original neck and the
translation. No phase, zero, inverse, tube, chord, datum or weight is replaced.

The native quotient consequences apply to any literal recovery of those
same maps, and in particular to the existing regional recovery of the
given coherent family. Only the eventual lower bound on the neck changes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- On a later ray of the same coherent family, equality after an arbitrary
physical translation determines both the original neck and that translation.
The conclusion is on the literal maps of the original regional zeros. -/
theorem exists_physicalMap_neck_injective (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k),
      ∀ a : ℝ,
        (C.regionalZero b ℓ (hN.trans hℓ)).physicalMap =
          compactStripShift a (C.regionalZero b k (hN.trans hk)).physicalMap →
        ℓ = k ∧ a = 0 := by
  let I := (A.branches b).inverse
  let bound : ℝ → ℝ := fun ℓ ↦
    (2 * C.bound * A.error_constant) * Real.exp (-(rate * ℓ))
  have hBound : Tendsto bound atTop (𝓝 0) :=
    trineRegional_exponential_bound_tendsto_zero (2 * C.bound * A.error_constant) hrate
  obtain ⟨εL, hεL, UL, hUL, hCentreL, hUniqueL⟩ :=
    (Csl b).left.exists_unique_small_physical_shift I.radius_pos
  obtain ⟨εR, hεR, UR, hUR, hCentreR, hUniqueR⟩ :=
    (Csl b).right.exists_unique_small_physical_shift I.radius_pos
  obtain ⟨NA, hAlign⟩ :=
    I.exists_regionalZero_translation_alignment hδ hBound hεL hεR
  obtain ⟨NU, hNear⟩ := eventually_atTop.1
    (I.eventually_regionalZero_physical_neighbourhoods hδ hBound
      hUL hCentreL hUR hCentreR)
  let N := max C.neck (max NA NU)
  have hN : C.neck ≤ N := le_max_left _ _
  have hNA (ℓ : ℝ) (hℓ : N ≤ ℓ) : NA ≤ ℓ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
  have hNU (ℓ : ℝ) (hℓ : N ≤ ℓ) : NU ≤ ℓ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  refine ⟨N, hN, ?_⟩
  intro ℓ k hℓ hk a hEq
  have hNormℓ : ‖(C.regionalZero b ℓ (hN.trans hℓ)).correction‖ ≤ bound ℓ :=
    C.correction_norm b ℓ (hN.trans hℓ)
  have hNormk : ‖(C.regionalZero b k (hN.trans hk)).correction‖ ≤ bound k :=
    C.correction_norm b k (hN.trans hk)
  have hSmall := hAlign ℓ k (hNA ℓ hℓ) (hNA k hk)
    (C.regionalZero b ℓ (hN.trans hℓ)) (C.regionalZero b k (hN.trans hk))
    hNormℓ hNormk a hEq
  have hNeark := hNear k (hNU k hk) (C.regionalZero b k (hN.trans hk)) hNormk
  let m := (C.regionalZero b k (hN.trans hk)).physicalMap
  have hZeros := C.physicalPhase_equations_of_translation b ℓ (hN.trans hℓ) m a hEq
  have hLeftZero : (Csl b).left.phase (physicalShift 0 (shiftedPhysicalMap k m)) = 0 := by
    simpa only [physicalShift_zero, m, regionalZero_physicalMap] using
      (C.left_physicalPhase_equation b k (hN.trans hk)).2
  have hRightZero : (Csl b).right.phase (physicalShift 0 (shiftedPhysicalMap (-k) m)) = 0 := by
    simpa only [physicalShift_zero, m, regionalZero_physicalMap] using
      (C.right_physicalPhase_equation b k (hN.trans hk)).2
  have hLeftShift : physicalShift (ℓ - k - a) (shiftedPhysicalMap k m) =
      shiftedPhysicalMap (ℓ - a) m := by
    rw [physicalShift_shiftedPhysicalMap]
    congr 1
    ring
  have hRightShift : physicalShift (-(ℓ - k + a)) (shiftedPhysicalMap (-k) m) =
      shiftedPhysicalMap (-ℓ - a) m := by
    rw [physicalShift_shiftedPhysicalMap]
    congr 1
    ring
  have hLeft : ℓ - k - a = 0 :=
    (hUniqueL (shiftedPhysicalMap k m) hNeark.1).2 (ℓ - k - a) 0 hSmall.1.le
      (by simpa only [abs_zero] using hεL.le)
      (by rw [hLeftShift]; exact hZeros.1.2) hLeftZero
  have hRight : -(ℓ - k + a) = 0 :=
    (hUniqueR (shiftedPhysicalMap (-k) m) hNeark.2).2 (-(ℓ - k + a)) 0
      (by simpa only [abs_neg] using hSmall.2.le)
      (by simpa only [abs_zero] using hεR.le)
      (by rw [hRightShift]; exact hZeros.2.2) hRightZero
  constructor <;> linarith

/-- Every literal native recovery of the same coherent maps inherits neck
injectivity in the original translation quotient. Neither the recovery nor
the nonstationarity witness is used to replace a map or to choose a new neck. -/
theorem exists_nativeQuotient_neck_injective (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k),
      ∀ (u v : Strip D b.1 b.2.1),
        u.map = (C.regionalZero b ℓ (hN.trans hℓ)).physicalMap →
        v.map = (C.regionalZero b k (hN.trans hk)).physicalMap →
        ∀ (hu : u.Nonstationary) (hv : v.Nonstationary),
          stripPoint D b.1 b.2.1 ⟨u, hu⟩ = stripPoint D b.1 b.2.1 ⟨v, hv⟩ →
          ℓ = k := by
  obtain ⟨N, hN, hInjective⟩ := C.exists_physicalMap_neck_injective hrate b
  refine ⟨N, hN, ?_⟩
  intro ℓ k hℓ hk u v huMap hvMap hu hv hEq
  obtain ⟨a, ha⟩ := Quotient.exact hEq
  have hm : u.map = compactStripShift a v.map :=
    compactStripMap_ext fun s t ↦ (ha s t).trans (compactStripShift_finite a v.map s t).symm
  rw [huMap, hvMap] at hm
  exact (hInjective ℓ k hℓ hk a hm).1

/-- A common later ray works on the complete original finite broken-pair
carrier. Only the lower bound changes; the same corrections and phases are
used for every member. -/
theorem exists_uniform_physicalMap_neck_injective
    [Finite (TrineHeightBrokenConfigurations D)] (hrate : 0 < rate) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b (ℓ k : ℝ) (hℓ : N ≤ ℓ) (hk : N ≤ k),
      ∀ a : ℝ,
        (C.regionalZero b ℓ (hN.trans hℓ)).physicalMap =
          compactStripShift a (C.regionalZero b k (hN.trans hk)).physicalMap →
        ℓ = k ∧ a = 0 := by
  classical
  choose n hn hInjective using C.exists_physicalMap_neck_injective hrate
  obtain ⟨T, hT⟩ := (Set.finite_range n).bddAbove
  refine ⟨max C.neck T, le_max_left _ _, ?_⟩
  intro b ℓ k hℓ hk a hEq
  have hb : n b ≤ T := hT (mem_range_self b)
  exact hInjective b ℓ k (hb.trans ((le_max_right _ _).trans hℓ))
    (hb.trans ((le_max_right _ _).trans hk)) a hEq

/-- The existing native regional recovery of the given coherent family has
an injective quotient ray at every original broken pair. Nonstationarity is
derived from the same regional zeros on one later common ray. -/
theorem exists_recoveredQuotient_neck_injective
    [Finite (TrineHeightBrokenConfigurations D)] (hrate : 0 < rate) (hδ' : 0 < δ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N,
      ∃ hn : ∀ b (ℓ : ℝ) (hℓ : N ≤ ℓ),
        ((C.toRegionalFamily hrate).recoveredStrip hδ' b ℓ (hN.trans hℓ)).Nonstationary,
        ∀ b, Function.Injective (fun ℓ : Ici N ↦
          (C.toRegionalFamily hrate).quotient hδ' b ℓ.val
            (hN.trans ℓ.property) (hn b ℓ.val ℓ.property)) := by
  obtain ⟨NI, hNI, hInjective⟩ := C.exists_uniform_physicalMap_neck_injective hrate
  obtain ⟨NN, hNN, hNonstationary⟩ := (C.toRegionalFamily hrate).exists_nonstationaryNeck hδ'
  let N := max NI NN
  have hN : C.neck ≤ N := hNI.trans (le_max_left _ _)
  have hn : ∀ b (ℓ : ℝ) (hℓ : N ≤ ℓ),
      ((C.toRegionalFamily hrate).recoveredStrip hδ' b ℓ (hN.trans hℓ)).Nonstationary := by
    intro b ℓ hℓ
    exact hNonstationary b ℓ ((le_max_right _ _).trans hℓ)
  refine ⟨N, hN, hn, ?_⟩
  intro b ℓ k hEq
  obtain ⟨a, ha⟩ := Quotient.exact hEq
  have hm : (C.regionalZero b ℓ.val (hN.trans ℓ.property)).physicalMap =
      compactStripShift a (C.regionalZero b k.val (hN.trans k.property)).physicalMap :=
    compactStripMap_ext fun s t ↦ (ha s t).trans
      (compactStripShift_finite a
        (C.regionalZero b k.val (hN.trans k.property)).physicalMap s t).symm
  apply Subtype.ext
  exact (hInjective b ℓ.val k.val ((le_max_left _ _).trans ℓ.property)
    ((le_max_left _ _).trans k.property) a hm).1

/-- A calibrated intrinsic neck readout on the original native quotient.
It is obtained from the proved injectivity of the same family, so no
calibration or injectivity hypothesis is assumed. Its values outside the
image of that family's later ray are immaterial. -/
theorem exists_calibrated_nativeNeck_readout
    [Finite (TrineHeightBrokenConfigurations D)] (hrate : 0 < rate) (hδ' : 0 < δ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N,
      ∃ hn : ∀ b (ℓ : ℝ) (hℓ : N ≤ ℓ),
        ((C.toRegionalFamily hrate).recoveredStrip hδ' b ℓ (hN.trans hℓ)).Nonstationary,
        ∃ readout : ∀ b : TrineHeightBrokenConfigurations D, StripModuli b.1 b.2.1 → ℝ,
          ∀ b (ℓ : Ici N),
            readout b ((C.toRegionalFamily hrate).quotient hδ' b ℓ.val
              (hN.trans ℓ.property) (hn b ℓ.val ℓ.property)) = ℓ.val := by
  classical
  obtain ⟨N, hN, hn, hInjective⟩ := C.exists_recoveredQuotient_neck_injective hrate hδ'
  let f (b : TrineHeightBrokenConfigurations D) (ℓ : Ici N) : StripModuli b.1 b.2.1 :=
    (C.toRegionalFamily hrate).quotient hδ' b ℓ.val
      (hN.trans ℓ.property) (hn b ℓ.val ℓ.property)
  let : Nonempty (Ici N) := ⟨⟨N, le_rfl⟩⟩
  refine ⟨N, hN, hn, fun b q ↦ (Function.invFun (f b) q).val, ?_⟩
  intro b ℓ
  exact congrArg Subtype.val (Function.leftInverse_invFun (hInjective b) ℓ)

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
