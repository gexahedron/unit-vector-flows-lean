module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCompactifiedTube

/-! Continuity in the actual neck parameter of the same original
compactified cylindrical tube. On the outside it is the compactified
translation of the original component tube, not a local replacement.
One buffered middle formula covers both seams. -/
public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_stripParameter lengthShift_start lengthShift_finish)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Input" => (Square × E)

variable (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E)



private theorem forwardInverse_stripEndHomeomorph (s : ℝ) :
    stripEndHomeomorph.symm (stripParameter s) = (s : EReal) :=
  stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm

private theorem forwardCompactTube_outerLeft (ℓ : ℝ) (q : Input)
    (hq : stripEndHomeomorph.symm q.1.1 < ((-1 : ℝ) : EReal)) :
    compactifiedTube ψ S T eL eR ℓ q = S.compactTube ((lengthShift ℓ q.1.1,q.1.2),eL q.2) := by
  generalize he : stripEndHomeomorph.symm q.1.1 = a at hq
  cases a using EReal.rec with
  | bot =>
    have hs : q.1.1 = chordStart :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans stripEndHomeomorph_bot)
    rw [compactifiedTube,he,EReal.rec_bot,hs,lengthShift_start]
  | top => exact False.elim (not_lt_of_ge le_top hq)
  | coe s =>
    have hs : q.1.1 = stripParameter s :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans (stripEndHomeomorph_coe s))
    have hz := (EReal.coe_lt_coe_iff.mp hq).le
    have htime : chordParameter (q.1.2 : ℝ) = q.1.2 := projIcc_of_mem zero_le_one q.1.2.property
    rw [compactifiedTube,he,EReal.rec_coe,tube_left ψ S T eL eR ℓ q.2 hz]
    rw [← S.compactTube_pullback,hs,lengthShift_stripParameter]
    simp only [Prod.mk_add_mk,add_zero,htime]

private theorem forwardCompactTube_outerRight (ℓ : ℝ) (q : Input)
    (hq : ((1 : ℝ) : EReal) < stripEndHomeomorph.symm q.1.1) :
    compactifiedTube ψ S T eL eR ℓ q = T.compactTube ((lengthShift (-ℓ) q.1.1,q.1.2),eR q.2) := by
  generalize he : stripEndHomeomorph.symm q.1.1 = a at hq
  cases a using EReal.rec with
  | bot => exact False.elim (not_lt_of_ge bot_le hq)
  | top =>
    have hs : q.1.1 = chordFinish :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans stripEndHomeomorph_top)
    rw [compactifiedTube,he,EReal.rec_top,hs,lengthShift_finish]
  | coe s =>
    have hs : q.1.1 = stripParameter s :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans (stripEndHomeomorph_coe s))
    have hz := (EReal.coe_lt_coe_iff.mp hq).le
    have htime : chordParameter (q.1.2 : ℝ) = q.1.2 := projIcc_of_mem zero_le_one q.1.2.property
    rw [compactifiedTube,he,EReal.rec_coe,tube_right ψ S T eL eR ℓ q.2 hz]
    rw [← T.compactTube_pullback,hs,lengthShift_stripParameter]
    have he' : ((s,(q.1.2 : ℝ)) : Point) - (ℓ,0) = (s+ -ℓ,q.1.2.val) := by
      ext <;> simp [sub_eq_add_neg]
    rw [he',htime]


local notation "Mid" => Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1)

/-- The selected direct splice is jointly continuous in original neck
length, compactified strip coordinates, and the same fibre ball. The
middle joint readout can be supplied using the exact finite Darboux
feature formula on the buffered strip. No assertion about a reference
chart at infinity is necessary. -/
theorem continuousOn_cylindrical_compactifiedTube_parameter
    {α : Type} [TopologicalSpace α] (len : α → ℝ) (hlen : Continuous len) {r : ℝ}
    (hLeft : MapsTo eL (ball 0 r) (ball 0 S.radius))
    (hRight : MapsTo eR (ball 0 r) (ball 0 T.radius))
    (hMid : ContinuousOn (fun p : α × (Point × E) ↦ tube ψ S T eL eR (len p.1) p.2)
      (univ ×ˢ (Mid ×ˢ ball 0 r))) :
    ContinuousOn (fun q : α × Input ↦ compactifiedTube ψ S T eL eR (len q.1) q.2)
      (univ ×ˢ ((univ : Set Square) ×ˢ ball 0 r)) := by
  let U : Set (α × Input) := univ ×ˢ ((univ : Set Square) ×ˢ ball 0 r)
  let a (q : α × Input) : EReal := stripEndHomeomorph.symm q.2.1.1
  have ha : Continuous a :=
    stripEndHomeomorph.symm.continuous.comp (continuous_fst.comp (continuous_fst.comp continuous_snd))
  let g₀ (q : α × Input) : Input :=
    ((lengthShift (len q.1) q.2.1.1,q.2.1.2),eL q.2.2)
  let g₁ (q : α × Input) : Input :=
    ((lengthShift (-(len q.1)) q.2.1.1,q.2.1.2),eR q.2.2)
  have hg₀ : Continuous g₀ := ((continuous_lengthShift.comp
    ((hlen.comp continuous_fst).prodMk continuous_snd.fst.fst)).prodMk
      continuous_snd.fst.snd).prodMk (eL.continuous.comp continuous_snd.snd)
  have hg₁ : Continuous g₁ := ((continuous_lengthShift.comp
    ((hlen.comp continuous_fst).neg.prodMk continuous_snd.fst.fst)).prodMk
      continuous_snd.fst.snd).prodMk (eR.continuous.comp continuous_snd.snd)
  have h₀ : ContinuousOn (S.compactTube ∘ g₀) U :=
    S.compactTube_continuous.comp hg₀.continuousOn (fun _ hz ↦ ⟨mem_univ _,hLeft hz.2.2⟩)
  have h₁ : ContinuousOn (T.compactTube ∘ g₁) U :=
    T.compactTube_continuous.comp hg₁.continuousOn (fun _ hz ↦ ⟨mem_univ _,hRight hz.2.2⟩)
  intro q hq
  by_cases hl : a q < ((-1 : ℝ) : EReal)
  · have hNear : (S.compactTube ∘ g₀) =ᶠ[𝓝[U] q] (fun p ↦ compactifiedTube ψ S T eL eR (len p.1) p.2) := by
      filter_upwards [(ha.continuousAt.eventually (isOpen_Iio.mem_nhds hl)).filter_mono nhdsWithin_le_nhds]
        with z hz
      exact (forwardCompactTube_outerLeft ψ S T eL eR (len z.1) z.2 hz).symm
    exact (h₀ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
  by_cases hr : ((1 : ℝ) : EReal) < a q
  · have hNear : (T.compactTube ∘ g₁) =ᶠ[𝓝[U] q] (fun p ↦ compactifiedTube ψ S T eL eR (len p.1) p.2) := by
      filter_upwards [(ha.continuousAt.eventually (isOpen_Ioi.mem_nhds hr)).filter_mono nhdsWithin_le_nhds]
        with z hz
      exact (forwardCompactTube_outerRight ψ S T eL eR (len z.1) z.2 hz).symm
    exact (h₁ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
  let V : Set (α × Input) := a ⁻¹' Ioo ((-2 : ℝ) : EReal) ((2 : ℝ) : EReal)
  have hV : IsOpen V := isOpen_Ioo.preimage ha
  have hqV : q ∈ V := ⟨(EReal.coe_lt_coe_iff.mpr (by norm_num : (-2 : ℝ) < -1)).trans_le
    (le_of_not_gt hl),(le_of_not_gt hr).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by norm_num : (1 : ℝ) < 2))⟩
  have haFinite (z : α × Input) (hz : z ∈ V) : a z ≠ ⊥ ∧ a z ≠ ⊤ := by
    constructor
    · intro h
      have hh : ((-2 : ℝ) : EReal) < a z := hz.1
      rw [h] at hh
      exact (not_lt_of_ge bot_le) hh
    · intro h
      have hh : a z < ((2 : ℝ) : EReal) := hz.2
      rw [h] at hh
      exact (not_lt_of_ge le_top) hh
  have hReal (z : α × Input) (hz : z ∈ V) : ((a z).toReal : EReal) = a z :=
    EReal.coe_toReal (haFinite z hz).2 (haFinite z hz).1
  let g (z : α × Input) : α × (Point × E) := (z.1,(((a z).toReal,z.2.1.2),z.2.2))
  have hg : ContinuousOn g V :=
    continuous_fst.continuousOn.prodMk
      (((EReal.continuousOn_toReal.comp ha.continuousOn
        (fun z hz ↦ by
          simpa only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] using haFinite z hz)).prodMk
      (continuous_subtype_val.comp continuous_snd.fst.snd).continuousOn).prodMk
        continuous_snd.snd.continuousOn)
  have hm : MapsTo g (U ∩ V) (univ ×ˢ (Mid ×ˢ ball (0 : E) r)) := by
    intro z hz
    refine ⟨mem_univ _,⟨⟨?_,z.2.1.2.property⟩,hz.1.2.2⟩⟩
    exact ⟨EReal.coe_lt_coe_iff.mp (by rw [hReal z hz.2]; exact hz.2.1),
      EReal.coe_lt_coe_iff.mp (by rw [hReal z hz.2]; exact hz.2.2)⟩
  let f (z : α × (Point × E)) := tube ψ S T eL eR (len z.1) z.2
  have hCont : ContinuousOn (f ∘ g) (U ∩ V) := hMid.comp (hg.mono inter_subset_right) hm
  have hEq : EqOn (f ∘ g) (fun z ↦ compactifiedTube ψ S T eL eR (len z.1) z.2) V := by
    intro z hz
    have hParam : stripParameter (a z).toReal = z.2.1.1 := by
      apply stripEndHomeomorph.symm.injective
      rw [forwardInverse_stripEndHomeomorph]
      exact hReal z hz
    have hT : chordParameter (z.2.1.2 : ℝ) = z.2.1.2 := projIcc_of_mem zero_le_one z.2.1.2.property
    have h := compactifiedTube_pullback ψ S T eL eR (len z.1) ((a z).toReal,z.2.1.2) z.2.2
    exact (by simpa only [hParam,hT,Function.comp_apply,g,f] using h.symm)
  exact (continuousWithinAt_inter (hV.mem_nhds hqV)).1
    ((hCont.congr (fun z hz ↦ (hEq hz.2).symm)) q ⟨hq,hqV⟩)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousOn_cylindrical_compactifiedTube_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousOn_cylindrical_compactifiedTube_parameter
