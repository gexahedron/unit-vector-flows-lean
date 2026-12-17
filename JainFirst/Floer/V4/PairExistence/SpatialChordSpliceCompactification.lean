module

public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import JainFirst.Native.BlockG2Translation
public import Mathlib.Topology.Instances.EReal.Lemmas
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification

/-! Compactification of the displaced physical splice, uniformly in
the whole displacement ball. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2
open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift lengthShift_stripParameter lengthShift_start lengthShift_finish)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Input" => (Square × E)

variable (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (ℓ : ℝ)

local notation "F" => chordFlowSplicedTube A hσ ψ S T eL eR ℓ

private theorem inverse_stripEndHomeomorph (s : ℝ) :
    stripEndHomeomorph.symm (stripParameter s) = (s : EReal) :=
  stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm

/-- The compactified physical displaced map uses the fixed original
component compactifications on its full outer regions. -/
@[expose] def chordFlowSplicedCompactTube
    (D : StripData (I := I) σ) (hD : σ.IsNondegenerate)
    (χ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (U : SpatialStripTube I (M := M) δ P) (V : SpatialStripTube I (M := M) δ Q)
    (gL gR : E ≃L[ℝ] E) (r : ℝ)
    (q : (ChordInterval × ChordInterval) × E) : M :=
  @EReal.rec (fun _ : EReal ↦ M) (U.compactTube ((chordStart,q.1.2),gL q.2))
    (fun s : ℝ ↦ chordFlowSplicedTube D hD χ U V gL gR r ((s,q.1.2.val),q.2))
    (V.compactTube ((chordFinish,q.1.2),gR q.2)) (stripEndHomeomorph.symm q.1.1)

local notation "K" => chordFlowSplicedCompactTube A hσ ψ S T eL eR ℓ

include A hσ ψ S T eL eR ℓ in
theorem chordFlowSplicedCompactTube_pullback (z : Point) (x : E) :
    K ((stripParameter z.1,chordParameter z.2),x) = F ((z.1,(chordParameter z.2 : ℝ)),x) := by
  simp only [chordFlowSplicedCompactTube,inverse_stripEndHomeomorph,EReal.rec_coe]

include A hσ ψ S T eL eR ℓ in
private theorem chordFlowSplicedCompactTube_eq_outerLeft (q : Input)
    (hq : stripEndHomeomorph.symm q.1.1 < ((-1 : ℝ) : EReal)) :
    K q = S.compactTube ((lengthShift ℓ q.1.1,q.1.2),eL q.2) := by
  generalize he : stripEndHomeomorph.symm q.1.1 = a at hq
  cases a using EReal.rec with
  | bot =>
    have hs : q.1.1 = chordStart :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans stripEndHomeomorph_bot)
    rw [chordFlowSplicedCompactTube,he,EReal.rec_bot,hs,lengthShift_start]
  | top => exact False.elim (not_lt_of_ge le_top hq)
  | coe s =>
    have hs : q.1.1 = stripParameter s :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans (stripEndHomeomorph_coe s))
    have hz := (EReal.coe_lt_coe_iff.mp hq).le
    have htime : chordParameter (q.1.2 : ℝ) = q.1.2 := projIcc_of_mem zero_le_one q.1.2.property
    rw [chordFlowSplicedCompactTube,he,EReal.rec_coe,chordFlowSplicedTube_left A hσ ψ S T eL eR ℓ q.2 hz]
    rw [← S.compactTube_pullback,hs,lengthShift_stripParameter]
    simp only [Prod.mk_add_mk,add_zero,htime]

include A hσ ψ S T eL eR ℓ in
private theorem chordFlowSplicedCompactTube_eq_outerRight (q : Input)
    (hq : ((1 : ℝ) : EReal) < stripEndHomeomorph.symm q.1.1) :
    K q = T.compactTube ((lengthShift (-ℓ) q.1.1,q.1.2),eR q.2) := by
  generalize he : stripEndHomeomorph.symm q.1.1 = a at hq
  cases a using EReal.rec with
  | bot => exact False.elim (not_lt_of_ge bot_le hq)
  | top =>
    have hs : q.1.1 = chordFinish :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans stripEndHomeomorph_top)
    rw [chordFlowSplicedCompactTube,he,EReal.rec_top,hs,lengthShift_finish]
  | coe s =>
    have hs : q.1.1 = stripParameter s :=
      (stripEndHomeomorph.apply_symm_apply q.1.1).symm.trans ((congrArg stripEndHomeomorph he).trans (stripEndHomeomorph_coe s))
    have hz := (EReal.coe_lt_coe_iff.mp hq).le
    have htime : chordParameter (q.1.2 : ℝ) = q.1.2 := projIcc_of_mem zero_le_one q.1.2.property
    rw [chordFlowSplicedCompactTube,he,EReal.rec_coe,chordFlowSplicedTube_right A hσ ψ S T eL eR ℓ q.2 hz]
    rw [← T.compactTube_pullback,hs,lengthShift_stripParameter]
    have he' : ((s,(q.1.2 : ℝ)) : Point) - (ℓ,0) = (s+ -ℓ,q.1.2.val) := by
      ext <;> simp [sub_eq_add_neg]
    rw [he',htime]

include A hσ ψ S T eL eR ℓ in
theorem continuousOn_chordFlowSplicedCompactTube {r : ℝ}
    (_hLeft : MapsTo eL (ball 0 r) (ball 0 S.radius))
    (_hRight : MapsTo eR (ball 0 r) (ball 0 T.radius))
    (_hF : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ F (closedStrip ×ˢ ball 0 r)) :
    ContinuousOn K (univ ×ˢ ball 0 r) := by
  let U : Set Input := univ ×ˢ ball 0 r
  let a (q : Input) := stripEndHomeomorph.symm q.1.1
  have ha : Continuous a := stripEndHomeomorph.symm.continuous.comp (continuous_fst.comp continuous_fst)
  let g₀ (q : Input) : Square × E := ((lengthShift ℓ q.1.1,q.1.2),eL q.2)
  let g₁ (q : Input) : Square × E := ((lengthShift (-ℓ) q.1.1,q.1.2),eR q.2)
  have hg₀ : Continuous g₀ :=
    (continuous_lengthShift.comp (continuous_const.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_fst) |>.prodMk (eL.continuous.comp continuous_snd)
  have hg₁ : Continuous g₁ :=
    (continuous_lengthShift.comp (continuous_const.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_fst) |>.prodMk (eR.continuous.comp continuous_snd)
  have h₀ : ContinuousOn (S.compactTube ∘ g₀) U :=
    S.compactTube_continuous.comp hg₀.continuousOn (fun _ h ↦ ⟨mem_univ _,_hLeft h.2⟩)
  have h₁ : ContinuousOn (T.compactTube ∘ g₁) U :=
    T.compactTube_continuous.comp hg₁.continuousOn (fun _ h ↦ ⟨mem_univ _,_hRight h.2⟩)
  intro q hq
  by_cases hl : a q < ((-1 : ℝ) : EReal)
  · have hNear : (S.compactTube ∘ g₀) =ᶠ[𝓝[U] q] K := by
      filter_upwards [(ha.continuousAt.eventually (isOpen_Iio.mem_nhds hl)).filter_mono nhdsWithin_le_nhds] with z hz
      exact (chordFlowSplicedCompactTube_eq_outerLeft A hσ ψ S T eL eR ℓ z hz).symm
    exact (h₀ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
  · by_cases hr : ((1 : ℝ) : EReal) < a q
    · have hNear : (T.compactTube ∘ g₁) =ᶠ[𝓝[U] q] K := by
        filter_upwards [(ha.continuousAt.eventually (isOpen_Ioi.mem_nhds hr)).filter_mono nhdsWithin_le_nhds] with z hz
        exact (chordFlowSplicedCompactTube_eq_outerRight A hσ ψ S T eL eR ℓ z hz).symm
      exact (h₁ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
    · let V : Set Input := a ⁻¹' ({⊥,⊤}ᶜ : Set EReal)
      have hFinit : Set.Finite ({⊥,⊤} : Set EReal) := (finite_singleton _).insert _
      have hV : IsOpen V := hFinit.isClosed.isOpen_compl.preimage ha
      have hqV : q ∈ V := by
        change a q ∉ ({⊥,⊤} : Set EReal)
        simp only [mem_insert_iff,mem_singleton_iff,not_or]
        exact ⟨fun he ↦ hl (he.symm ▸ EReal.bot_lt_coe _),fun he ↦ hr (he.symm ▸ EReal.coe_lt_top _)⟩
      let g (q : Input) : Point × E := (((a q).toReal,q.1.2),q.2)
      have hg : ContinuousOn g V :=
        ((EReal.continuousOn_toReal.comp ha.continuousOn (fun _ h ↦ h)).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousOn)).prodMk
            continuous_snd.continuousOn
      have hG : ContinuousOn (F ∘ g) (U ∩ V) := _hF.continuousOn.comp (hg.mono inter_subset_right)
        (fun z hz ↦ ⟨z.1.2.property,hz.1.2⟩)
      have hEq : EqOn (F ∘ g) K V := by
        intro z hz
        have hz' : a z ∉ ({⊥,⊤} : Set EReal) := hz
        simp only [mem_insert_iff,mem_singleton_iff,not_or] at hz'
        have hParam : stripParameter (a z).toReal = z.1.1 := by
          apply stripEndHomeomorph.symm.injective
          rw [inverse_stripEndHomeomorph]
          exact EReal.coe_toReal hz'.2 hz'.1
        have ht : chordParameter (z.1.2 : ℝ) = z.1.2 := projIcc_of_mem zero_le_one z.1.2.property
        have h := chordFlowSplicedCompactTube_pullback A hσ ψ S T eL eR ℓ
          ((a z).toReal,z.1.2) z.2
        exact (by simpa only [hParam,ht,Function.comp_apply,g] using h.symm)
      exact (continuousWithinAt_inter (hV.mem_nhds hqV)).1
        ((hG.congr (fun z hz ↦ (hEq hz.2).symm)) q ⟨hq,hqV⟩)

end JainFirst.Floer.V4
