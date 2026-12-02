module

public import JainFirst.Pairwise.TrineConstantEndCoordinates
public import JainFirst.Pairwise.TrineLocalAction
public import JainFirst.NativeConstantEndDecayTransport
import all JainFirst.NativeConstantEndDecayTransport
import all JainFirst.Pairwise.TrineConstantTailResidual
import all JainFirst.Pairwise.TrineConstantTube
import all JainFirst.Floer.ContinuationCore
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Actual prescribed native tails in scalar coordinates

The prescription concerns a neighborhood of the constant chord and only one
length tail. Its Hamiltonian vector field, complex structure, and boundary
labels may vary arbitrarily in the compact middle. The scalar coordinates are
the literal inverse-chart coordinates of the original compactified map.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "T" => Icc (0 : ℝ) 1

/-- Native length tails use the same end orientation as compactification. -/
def trineEndLengthSet (out : Bool) (a : ℝ) : Set ℝ :=
  if out then Iic (-a) else Ici a

theorem isClosed_trineEndLengthSet (out : Bool) (a : ℝ) :
    IsClosed (trineEndLengthSet out a) := by
  cases out
  · exact isClosed_Ici
  · exact isClosed_Iic

theorem measurableSet_trineEndLengthSet (out : Bool) (a : ℝ) :
    MeasurableSet (trineEndLengthSet out a) :=
  (isClosed_trineEndLengthSet out a).measurableSet

theorem trineEndLengthSet_antitone (out : Bool) {a b : ℝ} (hab : a ≤ b) :
    trineEndLengthSet out b ⊆ trineEndLengthSet out a := by
  cases out
  · exact Ici_subset_Ici.mpr hab
  · exact Iic_subset_Iic.mpr (neg_le_neg hab)

/-- The pointwise prescription is imposed before choosing a solution. Its two
label clauses allow genuinely moving labels in the compact middle. -/
structure TrineEndPrescription (A : ContinuationData trineProductForm)
    (lower upper : ChordInterval → Set TrineProduct)
    (ε : ℝ) (other input out : Bool) where
  cut : ℝ
  cut_nonneg : 0 ≤ cut
  neighborhood : Set TrineProduct
  isOpen_neighborhood : IsOpen neighborhood
  chord_mem : globalArcEndPoint other input ∈ neighborhood
  hamiltonian : ∀ s ∈ trineEndLengthSet out cut, ∀ t ∈ T, ∀ p ∈ neighborhood,
    trineProductForm.hamiltonianVectorField (fun x ↦ A.hamiltonian ((s, t), x)) p =
      trineProductForm.hamiltonianVectorField
        (fun x ↦ (globalData ε).hamiltonian (t, x)) p
  complexStructure : ∀ s ∈ trineEndLengthSet out cut, ∀ t ∈ T, ∀ p ∈ neighborhood,
    ∀ v : TangentSpace I₃ p,
      A.complexStructure.tangentEndomorphism ((s, t), p) v =
        (globalData ε).complexStructure.tangentEndomorphism (t, p) v
  lower_mem : ∀ s ∈ trineEndLengthSet out cut, ∀ p ∈ neighborhood,
    p ∈ lower (stripParameter s) → p ∈ globalTrine
  upper_mem : ∀ s ∈ trineEndLengthSet out cut, ∀ p ∈ neighborhood,
    p ∈ upper (stripParameter s) → p ∈ globalEquators

/-- Ordinary data need only agree with the prescribed coefficients near the
chosen chord. Their complex structure may vary elsewhere on the target. -/
def trineEndPrescription_ofStripData (ε : ℝ) (other input out : Bool)
    (B : StripData trineProductForm) (U : Set TrineProduct)
    (hU : IsOpen U) (hx : globalArcEndPoint other input ∈ U)
    (hH : ∀ t ∈ T, ∀ p ∈ U,
      trineProductForm.hamiltonianVectorField (fun x ↦ B.hamiltonian (t, x)) p =
        trineProductForm.hamiltonianVectorField
          (fun x ↦ (globalData ε).hamiltonian (t, x)) p)
    (hJ : ∀ t ∈ T, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      B.complexStructure.tangentEndomorphism (t, p) v =
        (globalData ε).complexStructure.tangentEndomorphism (t, p) v) :
    TrineEndPrescription (ContinuationData.ofStripData B)
      (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) ε other input out where
  cut := 0
  cut_nonneg := le_rfl
  neighborhood := U
  isOpen_neighborhood := hU
  chord_mem := hx
  hamiltonian := by
    intro s _ t ht p hp
    exact hH t ht p hp
  complexStructure := by
    intro s _ t ht p hp v
    simpa only [ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk] using hJ t ht p hp v
  lower_mem := fun _ _ _ _ hp ↦ hp
  upper_mem := fun _ _ _ _ hp ↦ hp

/-- The prescribed ordinary datum supplies a concrete prescription on either
end, with no additional existence or coefficient-agreement premise. -/
def trineEndPrescription_globalData (ε : ℝ) (other input out : Bool) :
    TrineEndPrescription (ContinuationData.ofStripData (globalData ε))
      (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) ε other input out :=
  trineEndPrescription_ofStripData ε other input out (globalData ε) univ isOpen_univ
    (mem_univ _) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

/-- Read one physical complex block from the centered native fibre. -/
def trineScalarEndProjection (i : Fin 3) : Fibre →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp trineArcComplexCoordinates.toContinuousLinearMap

@[simp] theorem trineScalarEndProjection_apply (i : Fin 3) (v : Fibre) :
    trineScalarEndProjection i v = trineArcComplexCoordinates v i := rfl

/-- The scalar map is defined from the actual original compactified map. -/
def trineScalarEndMap (other input : Bool)
    (vmap : C(ChordInterval × ChordInterval, TrineProduct)) (i : Fin 3) (z : Point) : ℂ :=
  trineScalarEndProjection i (trineConstantEndCoordinates other input (stripMap vmap z))

def trineScalarEndBlockForce (ε : ℝ) (input : Bool) (i : Fin 3) : ℂ → ℂ :=
  if i = 0 then trineScalarEndForce ε (trineConstantAngle input) else fun _ ↦ 0

theorem contDiff_trineScalarEndBlockForce (ε : ℝ) (input : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (trineScalarEndBlockForce ε input i) := by
  by_cases hi : i = 0
  · simpa only [trineScalarEndBlockForce, ite_eq_left hi] using
      contDiff_trineScalarEndForce ε (trineConstantAngle input)
  · simpa only [trineScalarEndBlockForce, ite_eq_right hi] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℂ ↦ (0 : ℂ)))

theorem trineScalarEndBlockForce_projection (ε : ℝ) (input : Bool) (i : Fin 3)
    (v : Fibre) :
    trineScalarEndBlockForce ε input i (trineScalarEndProjection i v) =
      if i = 0 then Complex.equivRealProdCLM.symm
        (Simplification14.balancedForce ε ((trineConstantAngle input, 0) + (trineArcCoordinates v).1)) else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [trineScalarEndBlockForce, trineScalarEndProjection_apply,
      trineScalarEndForce, scalarPairEquiv, trineArcComplexCoordinates_apply]
  · simp only [trineScalarEndBlockForce, ite_eq_right hi]

/-- These are the scalar analytic inputs proved from the original native
strip, before any exponential estimate or weighted membership is known. -/
structure TrineScalarEndData (ε : ℝ) (input out : Bool) (a : ℝ)
    (z : Fin 3 → Point → ℂ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (z i) (trineEndLengthSet out a ×ˢ T)
  differentiableWithinStrip : ∀ i, ∀ w ∈ trineEndLengthSet out a ×ˢ T,
    DifferentiableWithinAt ℝ (z i) Floer.closedStrip w
  equation : ∀ i, ∀ w ∈ trineEndLengthSet out a ×ˢ T,
    fderivWithin ℝ (z i) Floer.closedStrip w (1, 0) +
      I * fderivWithin ℝ (z i) Floer.closedStrip w (0, 1) +
        trineScalarEndBlockForce ε input i (z i w) = 0
  lower : ∀ i, ∀ s ∈ trineEndLengthSet out a, (z i (s, 0)).im = 0
  upper : ∀ i, ∀ s ∈ trineEndLengthSet out a,
    if i = 0 then (z i (s, 1)).im = 0 else (z i (s, 1)).re = 0
  tendsto_zero : ∀ i, TendstoUniformlyOn (fun s t ↦ z i (s, t)) (fun _ ↦ 0)
    (if out then atBot else atTop) T
  finiteEnergy : ∀ i, IntegrableOn
    (fun w ↦ ‖fderivWithin ℝ (z i) Floer.closedStrip w (1, 0)‖ ^ 2)
    (trineEndLengthSet out a ×ˢ T)

private theorem scalar_equation_closed_tail {a : ℝ} {out : Bool} {z : Point → ℂ}
    {F : ℂ → ℂ} (hF : Continuous F)
    (hz : ContinuousOn z (trineEndLengthSet out a ×ˢ T))
    (hD : ContinuousOn (fderivWithin ℝ z Floer.closedStrip)
      (trineEndLengthSet out a ×ˢ T))
    (hpde : ∀ w ∈ trineEndLengthSet out a ×ˢ Ioo (0 : ℝ) 1,
      fderivWithin ℝ z Floer.closedStrip w (1, 0) +
        I * fderivWithin ℝ z Floer.closedStrip w (0, 1) + F (z w) = 0) :
    ∀ w ∈ trineEndLengthSet out a ×ˢ T,
      fderivWithin ℝ z Floer.closedStrip w (1, 0) +
        I * fderivWithin ℝ z Floer.closedStrip w (0, 1) + F (z w) = 0 := by
  let R (w : Point) := fderivWithin ℝ z Floer.closedStrip w (1, 0) +
    I * fderivWithin ℝ z Floer.closedStrip w (0, 1) + F (z w)
  have hR : ContinuousOn R (trineEndLengthSet out a ×ˢ T) :=
    ((hD.clm_apply continuousOn_const).add
      (continuousOn_const.mul (hD.clm_apply continuousOn_const))).add
        (hF.comp_continuousOn hz)
  have hsub : trineEndLengthSet out a ×ˢ Ioo (0 : ℝ) 1 ⊆
      trineEndLengthSet out a ×ˢ T := prod_mono le_rfl Ioo_subset_Icc_self
  have hclosure : trineEndLengthSet out a ×ˢ T ⊆
      closure (trineEndLengthSet out a ×ˢ Ioo (0 : ℝ) 1) := by
    simpa only [closure_prod_eq, (isClosed_trineEndLengthSet out a).closure_eq,
      closure_Ioo zero_ne_one] using
        (Subset.rfl : trineEndLengthSet out a ×ˢ T ⊆ trineEndLengthSet out a ×ˢ T)
  have hzero : EqOn R (fun _ ↦ 0) (trineEndLengthSet out a ×ˢ Ioo (0 : ℝ) 1) := hpde
  exact hzero.of_subset_closure hR continuousOn_const hsub hclosure

/-- Every actual prescribed continuation tail has the scalar analytic inputs
in its literal centered inverse coordinates. Both length orientations are
included. The prescription only applies near this chord on this end; its
compact middle, the other end, and the moving labels away from this tail are
unrestricted. No weighted membership or decay estimate is assumed. -/
theorem exists_trineScalarEndData_of_continuation
    (ε : ℝ) (other input out : Bool)
    {A : ContinuationData trineProductForm}
    {lower upper : ChordInterval → Set TrineProduct}
    {inputEnd outputEnd : C(ChordInterval, TrineProduct)}
    (u : ContinuationStrip A lower upper inputEnd outputEnd)
    (presc : TrineEndPrescription A lower upper ε other input out)
    (hEnd : ∀ t, u.map (if out then chordStart else chordFinish, t) =
      globalArcEndPoint other input) :
    ∃ a : ℝ, 0 ≤ a ∧ TrineScalarEndData ε input out a
      (trineScalarEndMap other input u.map) := by
  let ξ : Point → Fibre := fun w ↦ trineConstantEndCoordinates other input (stripMap u.map w)
  let z : Fin 3 → Point → ℂ := trineScalarEndMap other input u.map
  obtain ⟨q, hq, hξsmooth, hread, hball⟩ :=
    exists_trineConstantEndCoordinates_smooth_tail other input out u.map u.smooth hEnd
      (trineArcRadius_pos other false)
  let U := trineConstantEndTail out q
  let X := U ∩ Floer.closedStrip
  change ContDiffOn ℝ ∞ ξ X at hξsmooth
  change EqOn (stripMap u.map) (trineConstantTailMap other input ξ) X at hread
  change ∀ w ∈ X, ξ w ∈ ball (0 : Fibre) (trineArcRadius other false) at hball
  have hU : IsOpen U := isOpen_trineConstantEndTail out q
  obtain ⟨b, -, hnear⟩ := Floer.V4.compactifiedMap_constantEnd_mapsTo u.map out hEnd
    presc.isOpen_neighborhood presc.chord_mem
  let a := max q (max b presc.cut) + 1
  let Q := trineEndLengthSet out a ×ˢ T
  have ha₀ : 0 ≤ a := by dsimp [a]; linarith [le_max_left q (max b presc.cut)]
  have hqa : q < a := by dsimp [a]; linarith [le_max_left q (max b presc.cut)]
  have hba : b ≤ a := by
    dsimp [a]
    linarith [le_max_right q (max b presc.cut), le_max_left b presc.cut]
  have hpa : presc.cut ≤ a := by
    dsimp [a]
    linarith [le_max_right q (max b presc.cut), le_max_right b presc.cut]
  have hQX : Q ⊆ X := by
    intro w hw
    refine ⟨?_, hw.2⟩
    cases out
    · change q < w.1
      exact hqa.trans_le hw.1
    · change w.1 < -q
      exact hw.1.trans_lt (neg_lt_neg hqa)
  have hnearQ (w : Point) (hw : w ∈ Q) : stripMap u.map w ∈ presc.neighborhood := by
    apply hnear w.1 w.2 hw.2
    have hs := trineEndLengthSet_antitone out hba hw.1
    cases out <;> exact hs
  have hprescQ (w : Point) (hw : w ∈ Q) : w.1 ∈ trineEndLengthSet out presc.cut :=
    trineEndLengthSet_antitone out hpa hw.1
  have hStrip : Floer.closedStrip = (univ : Set ℝ) ×ˢ T := by
    ext w
    simp
  have hSuniq : UniqueDiffOn ℝ Floer.closedStrip := by
    rw [hStrip]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hXuniq : UniqueDiffOn ℝ X := by
    dsimp [X]
    rw [inter_comm]
    exact hSuniq.inter hU
  let D := fderivWithin ℝ ξ Floer.closedStrip
  have hDinter (w : Point) (hw : w ∈ Q) : D w = fderivWithin ℝ ξ X w := by
    symm
    change fderivWithin ℝ ξ (U ∩ Floer.closedStrip) w = _
    rw [inter_comm, fderivWithin_inter (hU.mem_nhds (hQX hw).1)]
  have hDX : ContinuousOn (fderivWithin ℝ ξ X) X :=
    (hξsmooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderivWithin hXuniq le_rfl
  have hD : ContinuousOn D Q := (hDX.mono hQX).congr (fun w hw ↦ hDinter w hw)
  have hξdiff (w : Point) (hw : w ∈ Q) :
      DifferentiableWithinAt ℝ ξ Floer.closedStrip w := by
    have hn : X ∈ 𝓝[ Floer.closedStrip ] w :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hQX hw).1)) self_mem_nhdsWithin
    exact ((hξsmooth w (hQX hw)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hn
  have hzD (i : Fin 3) (w : Point) (hw : w ∈ Q) :
      fderivWithin ℝ (z i) Floer.closedStrip w = (trineScalarEndProjection i).comp (D w) := by
    exact (trineScalarEndProjection i).fderivWithin_comp_left (hξdiff w hw) (hSuniq w hw.2)
  have hzDc (i : Fin 3) : ContinuousOn (fderivWithin ℝ (z i) Floer.closedStrip) Q := by
    have hcomp : ContinuousOn (fun w ↦ (trineScalarEndProjection i).comp (D w)) Q :=
      continuousOn_const.clm_comp hD
    exact hcomp.congr (fun w hw ↦ hzD i w hw)
  have hzsmooth (i : Fin 3) : ContDiffOn ℝ ∞ (z i) Q :=
    (trineScalarEndProjection i).contDiff.comp_contDiffOn (hξsmooth.mono hQX)
  have hraw (w : Point) (hw : w ∈ trineEndLengthSet out a ×ˢ Ioo (0 : ℝ) 1) :
      trineConstantTailModelResidual input ε ξ (D w) w = 0 ∧
        continuationDensity A u.map w = trineConstantTailHorizontalDensity (D w) := by
    have hwQ : w ∈ Q := ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
    have hwU : w ∈ U := (hQX hwQ).1
    have hwO : w ∈ Floer.openStrip := hw.2
    have hξ : HasFDerivAt ξ (D w) w :=
      trineConstantTail_hasFDerivAt_within hU hξsmooth hwU hwO
    have hstripnhds : Floer.closedStrip ∈ 𝓝 w := mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hwO)
      (fun _ ht ↦ Ioo_subset_Icc_self ht)
    have hmap : stripMap u.map =ᶠ[𝓝 w] trineConstantTailMap other input ξ :=
      mem_of_superset (inter_mem (hU.mem_nhds hwU) hstripnhds) (fun v hv ↦ hread hv)
    have hreadw := hread (hQX hwQ)
    have hH : trineProductForm.hamiltonianVectorField (fun p ↦ A.hamiltonian (w, p))
        (trineConstantTailMap other input ξ w) =
        trineProductForm.hamiltonianVectorField
          (fun p ↦ (globalData ε).hamiltonian (w.2, p)) (trineConstantTailMap other input ξ w) := by
      rw [← hreadw]
      exact presc.hamiltonian w.1 (hprescQ w hwQ) w.2 hwQ.2 _ (hnearQ w hwQ)
    have hJ : ∀ v : TangentSpace I₃ (trineConstantTailMap other input ξ w),
        A.complexStructure.tangentEndomorphism (w, trineConstantTailMap other input ξ w) v =
          (globalData ε).complexStructure.tangentEndomorphism
            (w.2, trineConstantTailMap other input ξ w) v := by
      rw [← hreadw]
      exact presc.complexStructure w.1 (hprescQ w hwQ) w.2 hwQ.2 _ (hnearQ w hwQ)
    exact ⟨trineConstantTail_continuation_equation_of_coefficients other input ε A u ξ w
      (D w) hξ hwO (hball w (hQX hwQ)) hmap hH hJ,
      trineConstantTail_continuation_density_of_coefficients other input ε A u ξ w
        (D w) hξ hwO (hball w (hQX hwQ)) hmap hH hJ⟩
  have hpde (i : Fin 3) (w : Point)
      (hw : w ∈ trineEndLengthSet out a ×ˢ Ioo (0 : ℝ) 1) :
      fderivWithin ℝ (z i) Floer.closedStrip w (1, 0) +
        I * fderivWithin ℝ (z i) Floer.closedStrip w (0, 1) +
          trineScalarEndBlockForce ε input i (z i w) = 0 := by
    have hwQ : w ∈ Q := ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
    have heq : trineArcComplexCoordinates
        (trineConstantTailModelResidual input ε ξ (D w) w) i = 0 := by
      rw [(hraw w hw).1]
      simp
    rw [trineConstantTailModelResidual_complex] at heq
    rw [hzD i w hwQ]
    change trineArcComplexCoordinates ((D w) (1, 0)) i +
      I * trineArcComplexCoordinates ((D w) (0, 1)) i +
        trineScalarEndBlockForce ε input i (trineScalarEndProjection i (ξ w)) = 0
    rw [trineScalarEndBlockForce_projection]
    exact heq
  have htarget (w : Point) (hw : w ∈ Q) :
      stripMap u.map w ∈ (trineArcChart other false).target := by
    rw [hread (hQX hw)]
    change trineArcChart other false (trineConstantTranslation input (ξ w)) ∈
      (trineArcChart other false).target
    exact (trineArcChart other false).map_source
      (trineConstantTranslation_mem_chart other input (ball_subset_closedBall (hball w (hQX hw))))
  refine ⟨a, ha₀, ?_⟩
  change TrineScalarEndData ε input out a z
  refine ⟨hzsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i w hw
    exact (trineScalarEndProjection i).comp_differentiableWithinAt (hξdiff w hw)
  · intro i
    exact scalar_equation_closed_tail
      (contDiff_trineScalarEndBlockForce ε input i).continuous (hzsmooth i).continuousOn
      (hzDc i) (hpde i)
  · intro i s hs
    have hw : (s, (0 : ℝ)) ∈ Q := ⟨hs, by simp⟩
    have hlower : stripMap u.map (s, 0) ∈ globalTrine :=
      presc.lower_mem s (hprescQ _ hw) _ (hnearQ _ hw)
        (by simpa [stripMap, chordParameter] using u.atLower (stripParameter s))
    have h := trineConstantEndCoordinates_boundary_complex other input false s
      (stripMap u.map (s, 0)) (htarget _ hw) (hball _ (hQX hw)) hlower i
    simpa only [Bool.false_eq_true, ite_false, z, trineScalarEndMap,
      trineScalarEndProjection_apply] using h
  · intro i s hs
    have hw : (s, (1 : ℝ)) ∈ Q := ⟨hs, by simp⟩
    have hupper : stripMap u.map (s, 1) ∈ globalEquators :=
      presc.upper_mem s (hprescQ _ hw) _ (hnearQ _ hw)
        (by simpa [stripMap, chordParameter] using u.atUpper (stripParameter s))
    have h := trineConstantEndCoordinates_boundary_complex other input true s
      (stripMap u.map (s, 1)) (htarget _ hw) (hball _ (hQX hw)) hupper i
    simpa only [ite_true, z, trineScalarEndMap,
      trineScalarEndProjection_apply] using h
  · intro i
    simpa only [Function.comp_def, map_zero, z, trineScalarEndMap] using
      (trineScalarEndProjection i).uniformContinuous.comp_tendstoUniformlyOn
        (trineConstantEndCoordinates_tendstoUniformlyOn other input out u.map hEnd)
  · intro i
    apply integrableOn_trineConstantTail_block_of_domination
      (measurableSet_trineEndLengthSet out a)
      (((hzDc i).clm_apply continuousOn_const).norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) ?_ u.finiteEnergy
    intro w hw
    have hwQ : w ∈ Q := ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
    calc
      _ = trineConstantTailBlockDensity (D w) i := by
        change ‖fderivWithin ℝ (z i) Floer.closedStrip w (1, 0)‖ ^ 2 = _
        rw [hzD i w hwQ, trineConstantTailBlockDensity_eq_normSq, Complex.normSq_eq_norm_sq]
        rfl
      _ ≤ trineConstantTailHorizontalDensity (D w) := trineConstantTailBlockDensity_le _ _
      _ = continuationDensity A u.map w := (hraw w hw).2.symm

/-- The ordinary-strip instance retains its original compactified map and
derivatives. The local prescription is required only on the chosen end. -/
theorem exists_trineScalarEndData_of_strip
    (ε : ℝ) (other input out : Bool)
    {B : StripData trineProductForm}
    {inputEnd outputEnd : HamiltonianChord B globalTrine globalEquators}
    (u : Strip B inputEnd outputEnd)
    (presc : TrineEndPrescription (ContinuationData.ofStripData B)
      (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) ε other input out)
    (hEnd : ∀ t : ChordInterval,
      (if out then outputEnd else inputEnd).val t = globalArcEndPoint other input) :
    ∃ a : ℝ, 0 ≤ a ∧ TrineScalarEndData ε input out a
      (trineScalarEndMap other input u.map) := by
  apply exists_trineScalarEndData_of_continuation ε other input out u.toContinuation presc
  intro t
  cases out
  · exact (u.atInput t).trans (hEnd t)
  · exact (u.atOutput t).trans (hEnd t)

end JainFirst.Pairwise.TrineAmbient
