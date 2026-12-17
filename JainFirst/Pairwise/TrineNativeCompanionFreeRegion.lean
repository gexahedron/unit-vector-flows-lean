module

public import JainFirst.Pairwise.TrineNativeCompanionSeparation
public import JainFirst.Native.CompactCompanionWindow
import all JainFirst.Pairwise.TrineNativeCompanionSeparation
import all JainFirst.Floer.StripDomain

/-!
# Open regions for the actual symmetric cokernel argument

Every escaping nonstationary symmetric height strip has a nonempty open
region of regular, companion-separated physical points. Both the actual
transverse derivative and the time-target preimage localization hold
throughout this region.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))


/-- Complete-slice avoidance gives one open window disjoint from all three
full compactified companion traces, including both chord ends. -/
theorem exists_trineNative_companionWindow
    (u : C(ChordInterval × ChordInterval, TrineProduct)) (z : ℝ × ℝ)
    (hz : z ∈ openStrip)
    (hAvoid : ∀ s : ChordInterval,
      stripMap u z ≠ ambientAntipode (u (s, chordParameter z.2)) ∧
      stripMap u z ≠ swapLast (u (s, chordParameter z.2)) ∧
      stripMap u z ≠ ambientAntipode (swapLast (u (s, chordParameter z.2)))) :
    ∃ N : Set (ℝ × TrineProduct), IsOpen N ∧ (z.2, stripMap u z) ∈ N ∧
      ∀ r q : ChordInterval,
        ((q : ℝ), ambientAntipode (u (r, q))) ∉ N ∧
        ((q : ℝ), swapLast (u (r, q))) ∉ N ∧
        ((q : ℝ), ambientAntipode (swapLast (u (r, q)))) ∉ N := by
  let R : C(TrineProduct, TrineProduct) :=
    ⟨ambientAntipode, contMDiff_ambientAntipode.continuous⟩
  let P : C(TrineProduct, TrineProduct) := ⟨swapLast, swapLast.continuous⟩
  let v : Fin 3 → C(ChordInterval × ChordInterval, TrineProduct) :=
    ![R.comp u, P.comp u, (R.comp P).comp u]
  have hav (i : Fin 3) (r : ChordInterval) :
      u (stripParameter z.1, chordParameter z.2) ≠ v i (r, chordParameter z.2) := by
    fin_cases i
    · exact (hAvoid r).1
    · exact (hAvoid r).2.1
    · exact (hAvoid r).2.2
  obtain ⟨N, hN, hzN, hNv⟩ := exists_compactStrip_companion_window u v
    (stripParameter z.1) (chordParameter z.2) hav
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (Set.projIcc_of_mem _ (Ioo_subset_Icc_self hz))
  refine ⟨N, hN, ?_, ?_⟩
  · simpa only [ht, stripMap] using hzN
  · intro r q
    exact ⟨hNv 0 r q, hNv 1 r q, hNv 2 r q⟩

private theorem trineNativeRegularPoint_physical
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) {z : ℝ × ℝ}
    (hz : z ∈ intrinsicStripRegularPoints (I := I₃)
      (stripMap (chordFlowStraightenedMap isSymplectic_trineProductForm.isNondegenerate u))
      (output.val chordStart) (input.val chordStart)) :
    stripTimeDerivative D u.map z ≠ 0 ∧
      (𝓝 (z.2, stripMap u.map z)).comap
        (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z := by
  let hσ := isSymplectic_trineProductForm.isNondegenerate
  let w := stripMap (chordFlowStraightenedMap hσ u)
  have hzS : z ∈ openStrip := hz.1.2
  have htv : mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w z (0, 1) ≠ 0 := by
    intro hzero
    have hCR := chordFlowStraightenedMap_equation hσ u hzS
    dsimp only at hCR
    rw [hzero, map_zero] at hCR
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w z (1, 0) +
      (0 : TangentSpace I₃ (w z)) = 0 at hCR
    exact hz.2.1 ((add_zero _).symm.trans hCR)
  have hwc : ContinuousOn w (Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)) :=
    (chordFlowStraightenedMap_smooth hσ u).continuousOn.mono
      (fun _ h ↦ Ioo_subset_Icc_self h.2)
  have hloc := comap_nhds_intrinsicStripRegularPoints hwc
    (chordFlowStraightened_tendsto_end isSymplectic_trineProductForm u true)
    (chordFlowStraightened_tendsto_end isSymplectic_trineProductForm u false) hz
  have hW : ∀ q ∈ ({z} : Set (ℝ × ℝ)),
      q ∈ openStrip ∧ w q ∉ (∅ : Set TrineProduct) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w q (0, 1) ≠ 0 ∧
        (𝓝 (q.2, w q)).comap (fun x ↦ (x.2, w x)) ≤ 𝓝 q := by
    intro q hq
    rcases mem_singleton_iff.mp hq with rfl
    exact ⟨hzS, notMem_empty _, htv, hloc⟩
  exact (chordFlow_physical_freeRegion D hσ u hW z (mem_singleton _)).2.2

/-- The native separating-point theorem supplies a whole nonempty open
testing region for the weighted unique-continuation argument. The only
frozen-set input is genuine escape from the given closed set. -/
theorem exists_trineHeight_regularCompanionFreeRegion
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p
            (D.complexStructure.tangentEndomorphism (t, p) v))
    (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
      D.complexStructure.tangentEndomorphism (t, swapLast p)
        (mfderiv I₃ I₃ swapLast p v) =
          mfderiv I₃ I₃ swapLast p (D.complexStructure.tangentEndomorphism (t, p) v))
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : u.Nonstationary)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hEscape : ∃ z ∈ openStrip, stripMap u.map z ∉ K) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧ W ⊆ openStrip ∧
      ∀ z ∈ W, stripMap u.map z ∉ K ∧ stripTimeDerivative D u.map z ≠ 0 ∧
        (𝓝 (z.2, stripMap u.map z)).comap
          (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z ∧
        ∀ s : ChordInterval,
          stripMap u.map z ≠ ambientAntipode (u.map (s, chordParameter z.2)) ∧
          stripMap u.map z ≠ swapLast (u.map (s, chordParameter z.2)) ∧
          stripMap u.map z ≠ ambientAntipode (swapLast (u.map (s, chordParameter z.2))) := by
  let w := stripMap (chordFlowStraightenedMap isSymplectic_trineProductForm.isNondegenerate u)
  let R := intrinsicStripRegularPoints (I := I₃) w
    (output.val chordStart) (input.val chordStart)
  have hreg := trineNativeStraightened_regularPoints_open_dense u hu
  dsimp only at hreg
  have hDense : Dense {z : openStrip | z.val ∈ R} := by
    apply Subtype.dense_iff.mpr
    refine hreg.2.trans (closure_mono ?_)
    intro z hz
    exact ⟨⟨z, hz.1.2⟩, hz, rfl⟩
  have hsep := trineHeight_companionSeparatingPoints_open_dense ε D hH hρ hP u hu
  have hcont : Continuous (fun z : openStrip ↦ stripMap u.map z.val) :=
    u.map.continuous.comp
      ((continuous_stripParameter.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val)))
  let Q : Set openStrip := trineNativeCompanionSeparatingPoints u.map ∩
    {z | stripMap u.map z.val ∉ K}
  have hQ : IsOpen Q := hsep.1.inter (hK.isOpen_compl.preimage hcont)
  obtain ⟨z, hzSep, hzK⟩ :=
    exists_trineHeight_companionSeparatingPoint_outside ε D hH hρ hP u hu hK hEscape
  obtain ⟨q, hq, hqReg⟩ := hDense.inter_open_nonempty Q hQ ⟨z, hzSep, hzK⟩
  let S : Set openStrip := Q ∩ {z | z.val ∈ R}
  have hS : IsOpen S := hQ.inter (hreg.1.preimage continuous_subtype_val)
  let W : Set (ℝ × ℝ) := Subtype.val '' S
  have hOpen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  refine ⟨W, hOpen.isOpenMap_subtype_val S hS, ⟨q.val, q, ⟨hq, hqReg⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · rintro _ ⟨v, hv, rfl⟩
    have hp := trineNativeRegularPoint_physical u hv.2
    exact ⟨hv.1.2, hp.1, hp.2, hv.1.1⟩

end JainFirst.Pairwise.TrineAmbient
