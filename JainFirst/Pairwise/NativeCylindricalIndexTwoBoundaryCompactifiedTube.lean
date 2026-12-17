module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTraceSplice
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification
public import JainFirst.Floer.CompactLengthShiftCore
public import Mathlib.Topology.Instances.EReal.Lemmas
import all JainFirst.Floer.V4.PairExistence.StationaryStripCompactification

/-! Compactify the exact displaced zero-H cylindrical splice, not just
its central map. At both infinities it uses the original component
compactified fibres, with the original aligned frames and clocks. -/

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
local notation "Input" => Square × E

variable (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (ℓ : ℝ)

local notation "F" => tube ψ S T eL eR ℓ

private theorem inverse_stripEndHomeomorph (s : ℝ) :
    stripEndHomeomorph.symm (stripParameter s) = (s : EReal) :=
  stripEndHomeomorph.symm_apply_eq.mpr (stripEndHomeomorph_coe s).symm

/-- The compactified physical displaced map uses the fixed original
component compactifications on its full outer regions. -/
@[expose] def compactifiedTube
    (χ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (U : SpatialStripTube I (M := M) δ P) (V : SpatialStripTube I (M := M) δ Q)
    (gL gR : E ≃L[ℝ] E) (r : ℝ)
    (q : (ChordInterval × ChordInterval) × E) : M :=
  @EReal.rec (fun _ : EReal ↦ M) (U.compactTube ((chordStart,q.1.2),gL q.2))
    (fun s : ℝ ↦ tube χ U V gL gR r ((s,q.1.2.val),q.2))
    (V.compactTube ((chordFinish,q.1.2),gR q.2)) (stripEndHomeomorph.symm q.1.1)

local notation "K" => compactifiedTube ψ S T eL eR ℓ

include ψ S T eL eR ℓ in
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem compactifiedTube_pullback_clamped (z : Point) (x : E) :
    K ((stripParameter z.1,chordParameter z.2),x) = F ((z.1,(chordParameter z.2 : ℝ)),x) := by
  simp only [compactifiedTube,inverse_stripEndHomeomorph,EReal.rec_coe]


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem componentTube_time_clamp {B : Bool → ℝ → Submodule ℝ E}
    (U : SpatialStripTube I (M := M) δ B) (z : Point) (x : E) :
    U.tube ((z.1,(chordParameter z.2 : ℝ)),x) = U.tube (z,x) := by
  have ht : chordParameter (chordParameter z.2 : ℝ) = chordParameter z.2 :=
    projIcc_of_mem zero_le_one (chordParameter z.2).property
  calc
    _ = U.compactTube ((stripParameter z.1,chordParameter (chordParameter z.2 : ℝ)),x) :=
      (U.compactTube_pullback _ _).symm
    _ = _ := by rw [ht,U.compactTube_pullback]

/-- The tube formula itself uses the original transverse clamp, not an
uncompared representative outside the closed strip. This yields the
literal pullback law required by `SpatialStripTube`. -/
theorem tube_time_clamp (z : Point) (x : E) :
    F ((z.1,(chordParameter z.2 : ℝ)),x) = F (z,x) := by
  let z' : Point := (z.1,(chordParameter z.2 : ℝ))
  have hL (y : E) : S.tube ((z'+(ℓ,0)),y) = S.tube ((z+(ℓ,0)),y) := by
    have hShift : (z + (ℓ,0)).2 = z.2 := by change z.2 + 0 = z.2; exact add_zero _
    have hShift' : (z' + (ℓ,0)).2 = (chordParameter z.2 : ℝ) := by
      change (chordParameter z.2 : ℝ) + 0 = _; exact add_zero _
    have h : (z' + (ℓ,0)) = ((z + (ℓ,0)).1, (chordParameter (z + (ℓ,0)).2 : ℝ)) :=
      Prod.ext rfl (by rw [hShift,hShift'])
    rw [h]
    exact componentTube_time_clamp S (z+(ℓ,0)) y
  have hR (y : E) : T.tube ((z'-(ℓ,0)),y) = T.tube ((z-(ℓ,0)),y) := by
    have hShift : (z - (ℓ,0)).2 = z.2 := by change z.2 - 0 = z.2; exact sub_zero _
    have hShift' : (z' - (ℓ,0)).2 = (chordParameter z.2 : ℝ) := by
      change (chordParameter z.2 : ℝ) - 0 = _; exact sub_zero _
    have h : (z' - (ℓ,0)) = ((z - (ℓ,0)).1, (chordParameter (z - (ℓ,0)).2 : ℝ)) :=
      Prod.ext rfl (by rw [hShift,hShift'])
    rw [h]
    exact componentTube_time_clamp T (z-(ℓ,0)) y
  have hcL (y : E) : S.coordinateTube ψ ((z'+(ℓ,0)),y) =
      S.coordinateTube ψ ((z+(ℓ,0)),y) := congrArg ψ (hL y)
  have hcR (y : E) : T.coordinateTube ψ ((z'-(ℓ,0)),y) =
      T.coordinateTube ψ ((z-(ℓ,0)),y) := congrArg ψ (hR y)
  have hK : fibreJacobian ψ S T ℓ z' = fibreJacobian ψ S T ℓ z := by
    unfold fibreJacobian chartFibreFDeriv
    rw [funext hcL,funext hcR]
  have hJ : movingFrame ψ S T eL eR ℓ z' = movingFrame ψ S T eL eR ℓ z := by
    unfold movingFrame
    rw [hK]
  have hCoord : coordinate ψ S T eL eR ℓ z' x = coordinate ψ S T eL eR ℓ z x := by
    unfold coordinate
    rw [hK,hJ]
    dsimp only
    rw [hcL,hcR]
  change F (z',x) = F (z,x)
  by_cases hLeft : z.1 ≤ -1
  · rw [tube_left ψ S T eL eR ℓ x (show z'.1 ≤ -1 from hLeft),tube_left ψ S T eL eR ℓ x hLeft]
    exact hL _
  · by_cases hRight : 1 ≤ z.1
    · rw [tube_right ψ S T eL eR ℓ x (show 1 ≤ z'.1 from hRight),tube_right ψ S T eL eR ℓ x hRight]
      exact hR _
    · simp only [tube,show ¬ z'.1 ≤ -1 from hLeft,show ¬ 1 ≤ z'.1 from hRight,
        hLeft,hRight,ite_false,hCoord]

/-- Exact full-domain pullback of the compactified displaced tube. -/
theorem compactifiedTube_pullback (z : Point) (x : E) :
    K ((stripParameter z.1,chordParameter z.2),x) = F (z,x) :=
  (compactifiedTube_pullback_clamped ψ S T eL eR ℓ z x).trans
    (tube_time_clamp ψ S T eL eR ℓ z x)

include ψ S T eL eR ℓ in
private theorem compactifiedTube_eq_outerLeft (q : Input)
    (hq : stripEndHomeomorph.symm q.1.1 < ((-1 : ℝ) : EReal)) :
    K q = S.compactTube ((lengthShift ℓ q.1.1,q.1.2),eL q.2) := by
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

include ψ S T eL eR ℓ in
private theorem compactifiedTube_eq_outerRight (q : Input)
    (hq : ((1 : ℝ) : EReal) < stripEndHomeomorph.symm q.1.1) :
    K q = T.compactTube ((lengthShift (-ℓ) q.1.1,q.1.2),eR q.2) := by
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

include ψ S T eL eR ℓ in
theorem continuousOn_compactifiedTube {r : ℝ}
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
      exact (compactifiedTube_eq_outerLeft ψ S T eL eR ℓ z hz).symm
    exact (h₀ q hq).congr_of_eventuallyEq_of_mem hNear.symm hq
  · by_cases hr : ((1 : ℝ) : EReal) < a q
    · have hNear : (T.compactTube ∘ g₁) =ᶠ[𝓝[U] q] K := by
        filter_upwards [(ha.continuousAt.eventually (isOpen_Ioi.mem_nhds hr)).filter_mono nhdsWithin_le_nhds] with z hz
        exact (compactifiedTube_eq_outerRight ψ S T eL eR ℓ z hz).symm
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
        have h := compactifiedTube_pullback_clamped ψ S T eL eR ℓ
          ((a z).toReal,z.1.2) z.2
        exact (by simpa only [hParam,ht,Function.comp_apply,g] using h.symm)
      exact (continuousWithinAt_inter (hV.mem_nhds hqV)).1
        ((hG.congr (fun z hz ↦ (hEq hz.2).symm)) q ⟨hq,hqV⟩)


local notation "N" => coordinate ψ S T eL eR ℓ
local notation "Middle" => Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem MDifferentiableAt_spatial_fibre
    (S : SpatialStripTube I (M := M) δ P) {z : Point} (hz : z ∈ closedStrip)
    {x : E} (hx : x ∈ ball 0 S.radius) :
    MDifferentiableAt 𝓘(ℝ,E) I (fun y ↦ S.tube (z,y)) x := by
  have h := S.tube_smooth.comp (f := fun y : E ↦ (z,y))
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := ball 0 S.radius)
    (fun _ hy ↦ ⟨hz,hy⟩)
  exact ((h x hx).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The noncompact cylindrical construction supplies an actual completed
`SpatialStripTube` on its very same physical trace planes and original
weight. Both original terminal fibres and the geometric zero
preglue are read through the unchanged full source carrier. -/
theorem exists_spatialStripTube_directCylindricalSplice
    (B : Bool → Submodule ℝ E) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 < r)
    (hLeft : MapsTo eL (ball 0 r) (ball 0 S.radius))
    (hRight : MapsTo eR (ball 0 r) (ball 0 T.radius))
    (hL : ∀ z ∈ Middle, ∀ x ∈ ball (0 : E) r, z.1 ≤ -1 →
      (fibreJacobian ψ S T ℓ z).1.IsInvertible ∧ S.tube ((z+(ℓ,0)),eL x) ∈ ψ.source)
    (hR : ∀ z ∈ Middle, ∀ x ∈ ball (0 : E) r, 1 ≤ z.1 →
      (fibreJacobian ψ S T ℓ z).2.IsInvertible ∧ T.tube ((z-(ℓ,0)),eR x) ∈ ψ.source)
    (hN : ContDiffOn ℝ ∞ (fun p : Point × E ↦ N p.1 p.2) (Middle ×ˢ ball 0 r))
    (hTarget : ∀ z ∈ Middle, ∀ x ∈ ball (0 : E) r, N z x ∈ ψ.target)
    (hInv : ∀ z ∈ Middle, ∀ x ∈ ball (0 : E) r, (fderiv ℝ (N z) x).IsInvertible)
    (hMidInj : ∀ z ∈ Middle, InjOn (N z) (ball 0 r)) :
    ∃ U : SpatialStripTube I (M := M) δ (tracePlanes ψ S T eL eR B ℓ),
      U.radius = r ∧ U.compactTube = K ∧ U.tube = F := by
  have hsL {z : Point} (hz : z ∈ closedStrip) : z+(ℓ,0) ∈ closedStrip := by
    change (z+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add,add_zero] using hz
  have hsR {z : Point} (hz : z ∈ closedStrip) : z-(ℓ,0) ∈ closedStrip := by
    change (z-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    change z.2 ∈ Icc (0 : ℝ) 1 at hz
    simpa only [Prod.snd_sub,sub_zero] using hz
  have hF := tube_contMDiffOn_of_buffered_charts ψ S T eL eR ℓ r hLeft hRight hL hR hN
    (fun z hz ↦ hTarget z.1 hz.1 z.2 hz.2)
  have hMid (z : Point) (hz : z ∈ Middle) (x : E) (hx : x ∈ ball 0 r) :
      N z x ∈ ψ.target ∧ F (z,x) = ψ.symm (N z x) ∧ (fderiv ℝ (N z) x).IsInvertible :=
    ⟨hTarget z hz x hx,tube_eq_buffered_chartCoordinate ψ S T eL eR ℓ z x
      (hL z hz x hx) (hR z hz x hx),hInv z hz x hx⟩
  let P' := tracePlanes ψ S T eL eR B ℓ
  let F' (p : Point × E) := F ((p.1.1,(chordParameter p.1.2 : ℝ)),p.2)
  have hEq : EqOn F' F (closedStrip ×ˢ (univ : Set E)) := by
    intro p _
    exact tube_time_clamp ψ S T eL eR ℓ p.1 p.2
  have hInj (z : Point) : InjOn (fun x : E ↦ F' (z,x)) (ball 0 r) := by
    let w : Point := (z.1,(chordParameter z.2 : ℝ))
    have hw : w ∈ closedStrip := (chordParameter z.2).property
    intro x hx y hy he
    change F (w,x) = F (w,y) at he
    by_cases h₀ : w.1 ≤ -1
    · rw [tube_left ψ S T eL eR ℓ _ h₀,
        tube_left ψ S T eL eR ℓ _ h₀] at he
      exact eL.injective (S.tube_injective _ (hLeft hx) (hLeft hy) he)
    · by_cases h₁ : 1 ≤ w.1
      · rw [tube_right ψ S T eL eR ℓ _ h₁,
          tube_right ψ S T eL eR ℓ _ h₁] at he
        exact eR.injective (T.tube_injective _ (hRight hx) (hRight hy) he)
      · have hz : w ∈ Middle := ⟨⟨by linarith [lt_of_not_ge h₀],by linarith [lt_of_not_ge h₁]⟩,hw⟩
        rw [(hMid _ hz _ hx).2.1,(hMid _ hz _ hy).2.1] at he
        exact hMidInj _ hz hx hy
          (ψ.toPartialEquiv.symm.injOn (hMid _ hz _ hx).1 (hMid _ hz _ hy).1 he)
  have hFrames (z : Point) (x : E) (hx : x ∈ ball 0 r) :
      ∃ e : E ≃L[ℝ] TangentSpace I (F' (z,x)), ∀ u,
        e u = mfderiv 𝓘(ℝ,E) I (fun y ↦ F' (z,y)) x u := by
    let w : Point := (z.1,(chordParameter z.2 : ℝ))
    have hw : w ∈ closedStrip := (chordParameter z.2).property
    by_cases h₀ : w.1 ≤ -1
    · have he : (fun y ↦ F' (z,y)) = fun y ↦ S.tube (w+(ℓ,0),eL y) :=
        funext fun y ↦ tube_left ψ S T eL eR ℓ y h₀
      let J : E ≃L[ℝ] E := S.tube_frame (w+(ℓ,0)) (eL x) (hLeft hx)
      refine ⟨eL.trans J.symm,fun u ↦ ?_⟩
      have hD : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) eL x :=
        eL.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
      have hComp : (fun y : E ↦ S.tube (w+(ℓ,0),eL y)) =
          (fun y : E ↦ S.tube (w+(ℓ,0),y)) ∘ eL := rfl
      calc
        (eL.trans J.symm) u = mfderiv 𝓘(ℝ,E) I (fun y ↦ S.tube (w+(ℓ,0),y)) (eL x) (eL u) :=
          S.tube_frame_symm (w+(ℓ,0)) (eL x) (hLeft hx) (eL u)
        _ = mfderiv 𝓘(ℝ,E) I (fun y ↦ F' (z,y)) x u := by
          have hd := mfderiv_comp_apply x (MDifferentiableAt_spatial_fibre S (hsL hw) (hLeft hx)) hD u
          have hDerivative : fderiv ℝ (⇑eL : E → E) x = eL.toContinuousLinearMap :=
            eL.toContinuousLinearMap.hasFDerivAt.fderiv
          rw [mfderiv_eq_fderiv,hDerivative] at hd
          rw [he,hComp]
          exact hd.symm
    · by_cases h₁ : 1 ≤ w.1
      · have he : (fun y ↦ F' (z,y)) = fun y ↦ T.tube (w-(ℓ,0),eR y) :=
          funext fun y ↦ tube_right ψ S T eL eR ℓ y h₁
        let J : E ≃L[ℝ] E := T.tube_frame (w-(ℓ,0)) (eR x) (hRight hx)
        refine ⟨eR.trans J.symm,fun u ↦ ?_⟩
        have hD : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) eR x :=
          eR.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
        have hComp : (fun y : E ↦ T.tube (w-(ℓ,0),eR y)) =
            (fun y : E ↦ T.tube (w-(ℓ,0),y)) ∘ eR := rfl
        calc
          (eR.trans J.symm) u = mfderiv 𝓘(ℝ,E) I (fun y ↦ T.tube (w-(ℓ,0),y)) (eR x) (eR u) :=
            T.tube_frame_symm (w-(ℓ,0)) (eR x) (hRight hx) (eR u)
          _ = mfderiv 𝓘(ℝ,E) I (fun y ↦ F' (z,y)) x u := by
            have hd := mfderiv_comp_apply x (MDifferentiableAt_spatial_fibre T (hsR hw) (hRight hx)) hD u
            have hDerivative : fderiv ℝ (⇑eR : E → E) x = eR.toContinuousLinearMap :=
              eR.toContinuousLinearMap.hasFDerivAt.fderiv
            rw [mfderiv_eq_fderiv,hDerivative] at hd
            rw [he,hComp]
            exact hd.symm
      · have hz : w ∈ Middle := ⟨⟨by linarith [lt_of_not_ge h₀],by linarith [lt_of_not_ge h₁]⟩,hw⟩
        let u := N w x
        have hu := (hMid _ hz _ hx).1
        obtain ⟨e,he⟩ := (hMid _ hz _ hx).2.2
        let J : E ≃L[ℝ] E := partialChartFrame ψ (ψ.symm u) (ψ.toPartialEquiv.map_target hu)
        change ∃ e' : E ≃L[ℝ] E, ∀ y, e' y = mfderiv 𝓘(ℝ,E) I (fun q ↦ F' (z,q)) x y
        refine ⟨e.trans J.symm,fun y ↦ ?_⟩
        have hN' : ContDiffOn ℝ ∞ (N w) (ball 0 r) :=
          hN.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) (fun _ hv ↦ ⟨hz,hv⟩)
        have hD : DifferentiableAt ℝ (N w) x :=
          ((hN' x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
        have hQ : MDifferentiableAt 𝓘(ℝ,E) I ψ.symm u := ψ.symm.mdifferentiableAt (by simp) hu
        have hEqV : (fun q ↦ F' (z,q)) =ᶠ[𝓝 x]
            fun q ↦ ψ.symm (N w q) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun v hv ↦ (hMid _ hz _ hv).2.1
        have hEqD : (mfderiv 𝓘(ℝ,E) I (fun q ↦ F' (z,q)) x y : E) =
            mfderiv 𝓘(ℝ,E) I (ψ.symm ∘ N w) x y :=
          DFunLike.congr_fun (hEqV.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)) y
        calc
          (e.trans J.symm) y = mfderiv 𝓘(ℝ,E) I ψ.symm u (e y) :=
            by
              change J.symm (e y) = _
              have hInvU : ψ (ψ.symm u) = u := ψ.toPartialEquiv.right_inv hu
              have hh := partialChartFrame_symm_apply ψ (ψ.symm u) (ψ.toPartialEquiv.map_target hu) (e y)
              change J.symm (e y) = _ at hh
              rw [hInvU] at hh
              exact hh
          _ = mfderiv 𝓘(ℝ,E) I (ψ.symm ∘ N w) x y := by
            rw [mfderiv_comp_apply x hQ hD.mdifferentiableAt,mfderiv_eq_fderiv,← he]
            rfl
          _ = _ := hEqD.symm
  choose e he using hFrames
  obtain ⟨value,hValue,_⟩ := exists_growingStrip_vanishingRepresentative δ hδ P'
  let U : SpatialStripTube I (M := M) δ P' :=
    { value := value
      value_smooth := hValue
      radius := r
      radius_pos := hr
      tube := F'
      compactTube := K
      compactTube_continuous := continuousOn_compactifiedTube ψ S T eL eR ℓ hLeft hRight hF
      compactTube_pullback := compactifiedTube_pullback_clamped ψ S T eL eR ℓ
      tube_smooth := hF.congr (fun p hp ↦ hEq ⟨hp.1,mem_univ _⟩)
      tube_injective := hInj
      tube_frame := fun z x hx ↦ (e z x hx).symm
      tube_frame_symm := fun z x hx y ↦ he z x hx y }
  exact ⟨U,rfl,rfl,funext fun w ↦ tube_time_clamp ψ S T eL eR ℓ w.1 w.2⟩

/-- The tube's realized central frame is exactly the chart differential
followed by the inverse of the computed moving splice Jacobian. Thus the
completed offset chosen in that frame is not merely the correct norm of
an unrelated source. -/
theorem tube_frame_zero_eq_movingInverse
    {P' : Bool → ℝ → Submodule ℝ E} (U : SpatialStripTube I (M := M) δ P')
    (hTube : U.tube = F) {z : Point} (hz : z ∈ Middle)
    (hL : ∀ x ∈ ball (0 : E) U.radius, z.1 ≤ -1 →
      (fibreJacobian ψ S T ℓ z).1.IsInvertible ∧ S.tube ((z+(ℓ,0)),eL x) ∈ ψ.source)
    (hR : ∀ x ∈ ball (0 : E) U.radius, 1 ≤ z.1 →
      (fibreJacobian ψ S T ℓ z).2.IsInvertible ∧ T.tube ((z-(ℓ,0)),eR x) ∈ ψ.source)
    (hL0 : S.tube ((z+(ℓ,0)),0) ∈ ψ.source)
    (hR0 : T.tube ((z-(ℓ,0)),0) ∈ ψ.source)
    (hTarget : N z 0 ∈ ψ.target)
    (hInv : (movingFrame ψ S T eL eR ℓ z).IsInvertible) :
    ∃ hSrc : U.tube (z,0) ∈ ψ.source,
      ∀ a : TangentSpace I (U.tube (z,0)),
        U.tube_frame z 0 (mem_ball_self U.radius_pos) a =
          (movingFrame ψ S T eL eR ℓ z).inverse
            (partialChartFrame ψ (U.tube (z,0)) hSrc a) := by
  let G := movingFrame ψ S T eL eR ℓ z
  have h0 : (0 : E) ∈ ball (0 : E) U.radius := mem_ball_self U.radius_pos
  have hRead (x : E) (hx : x ∈ ball (0 : E) U.radius) :
      U.tube (z,x) = ψ.symm (N z x) := by
    rw [hTube]
    exact tube_eq_buffered_chartCoordinate ψ S T eL eR ℓ z x (hL x hx) (hR x hx)
  have hBase := hRead 0 h0
  have hSrc : U.tube (z,0) ∈ ψ.source := hBase.symm ▸ ψ.toPartialEquiv.map_target hTarget
  have hChart : ψ (U.tube (z,0)) = N z 0 := by
    rw [hBase]
    exact ψ.toPartialEquiv.right_inv hTarget
  let C := partialChartFrame ψ (U.tube (z,0)) hSrc
  let F₀ := U.tube_frame z 0 h0
  have hD := hasFDerivAt_coordinate_zero ψ S T eL eR ℓ hz.2 hL0 hR0
  have hEq : (fun x ↦ U.tube (z,x)) =ᶠ[𝓝 (0 : E)] (ψ.symm ∘ N z) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hRead
  have hFrame (x : E) : F₀.symm x = C.symm (G x) := by
    calc
      _ = mfderiv 𝓘(ℝ,E) I (fun y ↦ U.tube (z,y)) 0 x := U.tube_frame_symm z 0 h0 x
      _ = mfderiv 𝓘(ℝ,E) I (ψ.symm ∘ N z) 0 x :=
        DFunLike.congr_fun (hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)) x
      _ = mfderiv 𝓘(ℝ,E) I ψ.symm (N z 0) (G x) := by
        rw [mfderiv_comp_apply 0 (ψ.symm.mdifferentiableAt (by simp) hTarget)
          hD.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hD.fderiv]
        rfl
      _ = _ := by
        have hh := partialChartFrame_symm_apply ψ (U.tube (z,0)) hSrc (G x)
        change C.symm (G x) = _ at hh
        rw [hChart] at hh
        exact hh.symm
  refine ⟨hSrc,fun a ↦ ?_⟩
  have hE : C a = G (F₀ a) := by
    simpa only [F₀.symm_apply_apply,C.apply_symm_apply] using congrArg C (hFrame (F₀ a))
  change F₀ a = G.inverse (C a)
  rw [hE,hInv.inverse_apply_self]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tube_time_clamp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tube_time_clamp

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.compactifiedTube_pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.compactifiedTube_pullback

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousOn_compactifiedTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousOn_compactifiedTube

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.exists_spatialStripTube_directCylindricalSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.exists_spatialStripTube_directCylindricalSplice

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tube_frame_zero_eq_movingInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.tube_frame_zero_eq_movingInverse
