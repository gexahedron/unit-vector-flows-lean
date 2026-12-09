module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFeatureTailRate


public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHSignedFrameMatrixProfile
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactFirstJetComposition
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthFeatureProductJet
import all JainFirst.Floer.StripDomain

/-! Nonnegative-neck extension of the existing FiniteHFixedFeatureTailRate proof.
The same finite-neck clock, original weight, full transverse width and frozen
physical data are retained. The tail argument only needs 0 ≤ T, so it includes
the original zero-neck member without replacing it by a positive neck.

 The actual held finite round trip has a relative, full-width feature
first jet at each original signed end. The spatial inverse centre is frozen
along the genuine complete chord with its nonconstant absolute taper. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 ContinuationRemovable ContinuationEndJets JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  FiniteHReadoutTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

private theorem finiteH_tailClockGerms
    (forward d : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1) :
    ∀ᶠ s in tail d, ∀ t ∈ Width,
      (fun z : Point ↦ ((c (stripParameter z.1),(chordParameter z.2 : ℝ)),stripMap τ z)) =ᶠ[𝓝[S] (s,t)]
        (fun z : Point ↦ ((if d then T+2 else -(T+2),z.2),
          (1-z.2)*compactClock forward T (face d))) := by
  let U : Set Point := {z | if d then T+2 < z.1 else z.1 < -(T+2)}
  have hU : IsOpen U := by
    cases d
    · exact isOpen_lt continuous_fst continuous_const
    · exact isOpen_lt continuous_const continuous_fst
  have hTail : ∀ᶠ s in tail d, if d then T+2 < s else s < -(T+2) := by
    cases d
    · exact eventually_lt_atBot (-(T+2))
    · exact eventually_gt_atTop (T+2)
  filter_upwards [hTail] with s hs t _
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (show (s,t) ∈ U from hs)),
    self_mem_nhdsWithin] with z hzU hz
  have ht : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hCap : 0 ≤ T+1 := by linarith
  apply Prod.ext
  · apply Prod.ext
    · change c (stripParameter z.1) = _
      rw [hc]
      cases d
      · change continuationBoundedLength (T+1) z.1 = -(T+2)
        have h : z.1 ≤ -((T+1)+1) := by
          have h' := (show z.1 < -(T+2) from hzU)
          linarith
        rw [continuationBoundedLength_left_const hCap h]
        ring
      · change continuationBoundedLength (T+1) z.1 = T+2
        have h : (T+1)+1 ≤ z.1 := by
          have h' := (show T+2 < z.1 from hzU)
          linarith
        rw [continuationBoundedLength_right_const hCap h]
        ring
    · exact ht
  · change τ (stripParameter z.1,chordParameter z.2) = _
    rw [hτ,ht]
    apply congrArg (fun k : ℝ ↦ (1-z.2)*k)
    cases d
    · have h : z.1 ≤ -T := by
        have h := (show z.1 < -(T+2) from hzU)
        linarith
      rw [compactClock_stripParameter,clock_negative_tail hT h,sub_zero]
      exact (compactClock_chordStart forward T).symm
    · have h : T+1 ≤ z.1 := by
        have h := (show T+2 < z.1 from hzU)
        linarith
      rw [compactClock_stripParameter,clock_positive_tail hT h,sub_zero]
      exact (compactClock_chordFinish forward T).symm

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)

private theorem finiteH_actualTaper_smooth (forward : Bool) (T : ℝ)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1) :
    ContDiffOn ℝ ∞ (stripMap τ) S := by
  apply (finiteNeckClockExtended_smooth forward T).contDiffOn.congr
  intro z hz
  exact (hτ _).trans (finiteNeckClockExtended_on_strip forward T hz).symm

/-- The zero-H stationary physical end moves by the *absolute* taper when
read in the retained inverse tube. Keep the derivative of that frozen curve. -/
private theorem finiteH_rawCentre_tail
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    (u v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) S)
    (x : Target) (hFace : ∀ t, u (face d,t) = x)
    (hu : ContDiffOn ℝ ∞ (incl ∘ stripMap u) S)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail d) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖incl (stripMap u (s,t)) - incl x‖ +
      ‖fderivWithin ℝ (incl ∘ stripMap u) S (s,t)‖ ≤ B*ρ s) :
    let raw := incl ∘ stripMap v
    let frozen (z : Point) := incl (v (face d,chordParameter z.2))
    ContDiffOn ℝ ∞ raw S ∧ ContDiffOn ℝ ∞ frozen S ∧
      RelativeWidthJetBound (tail d) ρ raw frozen := by
  let raw : Point → Ambient := incl ∘ stripMap v
  let frozen (z : Point) := incl (v (face d,chordParameter z.2))
  let κ := compactClock forward T (face d)
  let k (z : Point) := -stripMap τ z
  let k₀ (z : Point) := κ*z.2-κ
  let p : Point → Ambient := incl ∘ stripMap u
  let p₀ (_ : Point) : Ambient := incl x
  let U (z : Point) := (k z,p z)
  let a (t : ℝ) : ℝ × Ambient := (κ*t-κ,incl x)
  let m (z : ℝ × Ambient) := planarGaugeAmbientMotion W z.1 z.2
  let L : Point →L[ℝ] ℝ := κ • ContinuousLinearMap.snd ℝ ℝ ℝ
  change ContDiffOn ℝ ∞ raw S ∧ ContDiffOn ℝ ∞ frozen S ∧
    RelativeWidthJetBound (tail d) ρ raw frozen
  have hUnique : UniqueDiffOn ℝ S := by
    have hS : S = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [hS]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  have hk₀F (z : Point) : HasFDerivAt k₀ L z :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_smul κ).sub_const κ
  have haF (z : Point) : HasFDerivAt (a ∘ Prod.snd) (L.prod 0) z :=
    (hk₀F z).prodMk (hasFDerivAt_const (incl x) z)
  have hkS : ContDiffOn ℝ ∞ k S := (finiteH_actualTaper_smooth forward T τ hτ).neg
  have hk₀S : ContDiffOn ℝ ∞ k₀ S :=
    (((contDiff_const.mul contDiff_snd).sub contDiff_const).contDiffOn :
      ContDiffOn ℝ ∞ (fun z : Point ↦ κ*z.2-κ) S)
  have hpS : ContDiffOn ℝ ∞ p S := hu
  have hp₀S : ContDiffOn ℝ ∞ p₀ S := contDiffOn_const
  have hUS : ContDiffOn ℝ ∞ U S := hkS.prodMk hpS
  have haS : ContDiff ℝ ∞ a :=
    (((contDiff_const.mul contDiff_id).sub contDiff_const).prodMk contDiff_const :
      ContDiff ℝ ∞ fun t : ℝ ↦ (κ*t-κ,incl x))
  have hkRate : RelativeWidthJetBound (tail d) ρ k k₀ := by
    apply RelativeWidthJetBound.of_germ
    exact (finiteH_tailClockGerms forward d hT c hc τ hτ).mono
      (fun _ hs t ht ↦ (hs t ht).mono fun z h ↦ calc
        k z = -((1-z.2)*κ) := congrArg (fun q : Point × ℝ ↦ -q.2) h
        _ = k₀ z := by dsimp only [k₀]; ring)
  have hpRate : RelativeWidthJetBound (tail d) ρ p p₀ := by
    refine ⟨B,hB,hRate.mono ?_⟩
    intro s hs t ht
    simpa only [p,p₀,Function.comp_apply,fderivWithin_const_apply,sub_zero] using hs t ht
  have hURel : RelativeWidthJetBound (tail d) ρ U (a ∘ Prod.snd) :=
    RelativeWidthJetBound.prodMk (hkS.differentiableOn (by simp))
      (hk₀S.differentiableOn (by simp)) (hpS.differentiableOn (by simp))
      (hp₀S.differentiableOn (by simp)) hkRate hpRate
  obtain ⟨M,hM,hMR⟩ := hURel
  let K : Set (ℝ × Ambient) := a '' Width
  have hK : IsCompact K := isCompact_Icc.image haS.continuous
  have haK : MapsTo a Width K := fun t ht ↦ ⟨t,ht,rfl⟩
  obtain ⟨C,hC,hMapped⟩ := map_closedStrip_tail_relativeFirstJet_of_actualCompactEnd
    m (contDiff_planarGaugeAmbientMotion W) hK U a (hUS.differentiableOn (by simp))
    (fun z _ ↦ (haF z).differentiableAt.differentiableWithinAt) haK
    (norm_nonneg (L.prod (0 : Point →L[ℝ] Ambient)))
    (fun z hz ↦ by rw [(haF z).hasFDerivWithinAt.fderivWithin (hUnique z hz)])
    hρ hM hMR
  have hPush := finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u v hvRead
  have hInv (q : Square) : v q = planarGaugeMotion W (-τ q) (u q) := by
    have hh := hPush q
    change planarGaugeMotion W (τ q) (v q) = u q at hh
    calc
      v q = planarGaugeMotion W (-τ q) (planarGaugeMotion W (τ q) (v q)) := by
        rw [planarGaugeMotion_add,neg_add_cancel,planarGaugeMotion_zero]
      _ = _ := congrArg (planarGaugeMotion W (-τ q)) hh
  have hRaw : m ∘ U = raw := by
    funext z
    change planarGaugeAmbientMotion W (-τ (stripParameter z.1,chordParameter z.2))
      (incl (u (stripParameter z.1,chordParameter z.2))) =
        incl (v (stripParameter z.1,chordParameter z.2))
    rw [planarGaugeAmbientMotion_inclusion,hInv]
  have hFrozen : EqOn (m ∘ a ∘ Prod.snd) frozen S := by
    intro z hz
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    change planarGaugeAmbientMotion W (κ*z.2-κ) (incl x) =
      incl (v (face d,chordParameter z.2))
    rw [planarGaugeAmbientMotion_inclusion,hInv,hτ,hFace,ht]
    have hKappa : κ*z.2-κ = -((1-z.2)*compactClock forward T (face d)) := by
      change κ*z.2-κ = -((1-z.2)*κ)
      ring
    rw [hKappa]
  have hmS : ContDiff ℝ ∞ m := contDiff_planarGaugeAmbientMotion W
  have hRawS : ContDiffOn ℝ ∞ raw S := hRaw ▸ hmS.comp_contDiffOn hUS
  have hFrozenS : ContDiffOn ℝ ∞ frozen S :=
    (hmS.comp (haS.comp contDiff_snd)).contDiffOn.congr (fun z hz ↦ (hFrozen hz).symm)
  refine ⟨hRawS,hFrozenS,C,hC,hMapped.mono ?_⟩
  intro s hs t ht
  have hz : (s,t) ∈ S := ht
  have hgerm : m ∘ a ∘ Prod.snd =ᶠ[𝓝[S] (s,t)] frozen := by
    filter_upwards [self_mem_nhdsWithin] with z hz'
    exact hFrozen hz'
  have h := hs t ht
  change ‖(m ∘ U) (s,t) - (m ∘ a ∘ Prod.snd) (s,t)‖ +
    ‖fderivWithin ℝ (m ∘ U) S (s,t) -
      fderivWithin ℝ (m ∘ a ∘ Prod.snd) S (s,t)‖ ≤ _ at h
  rwa [hRaw,hFrozen hz,hgerm.fderivWithin_eq_of_mem hz] at h

private theorem finiteH_feature_tail_fromMatrix
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    (u v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) S)
    (x : Target) (hFace : ∀ t, u (face d,t) = x)
    (hu : ContDiffOn ℝ ∞ (incl ∘ stripMap u) S)
    (F : CobordismFixedBoundaryAmbientFrame incl v)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail d) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖incl (stripMap u (s,t)) - incl x‖ +
      ‖fderivWithin ℝ (incl ∘ stripMap u) S (s,t)‖ ≤ B*ρ s)
    (hMatrix : CobordismFixedBoundaryMatrixProfile F.matrix d ρ) :
    let χ := stripMap (clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix))
    let β := finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd
    ContDiffOn ℝ ∞ χ S ∧ ContDiffOn ℝ ∞ β S ∧ RelativeWidthJetBound (tail d) ρ χ β := by
  let χ := stripMap (clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix))
  let β : Point → Feature := finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd
  let time (z : Point) := (chordParameter z.2 : ℝ)
  let tp := stripMap τ
  let tm (z : Point) := (1-z.2)*compactClock forward T (face d)
  let p (z : Point) := (c (stripParameter z.1),time z)
  let p₀ (z : Point) : Point := (if d then T+2 else -(T+2),z.2)
  let v₁ : Point → Ambient := incl ∘ stripMap v
  let v₀ (z : Point) := incl (v (face d,chordParameter z.2))
  let E := stripMap F.matrix
  let E₀ (_ : Point) := F.matrix (face d,stripTransportMidpoint)
  change ContDiffOn ℝ ∞ χ S ∧ ContDiffOn ℝ ∞ β S ∧ RelativeWidthJetBound (tail d) ρ χ β
  have hgerm : ∀ᶠ s in tail d, ∀ t ∈ Width,
      (fun z ↦ (p z,tp z)) =ᶠ[𝓝[S] (s,t)] (fun z ↦ (p₀ z,tm z)) :=
    finiteH_tailClockGerms forward d hT c hc τ hτ
  have hP : RelativeWidthJetBound (tail d) ρ p p₀ :=
    RelativeWidthJetBound.of_germ <| hgerm.mono fun _ hs t ht ↦
      (hs t ht).mono fun _ h ↦ congrArg Prod.fst h
  have hTp : RelativeWidthJetBound (tail d) ρ tp tm :=
    RelativeWidthJetBound.of_germ <| hgerm.mono fun _ hs t ht ↦
      (hs t ht).mono fun _ h ↦ congrArg Prod.snd h
  have hTrel : RelativeWidthJetBound (tail d) ρ time Prod.snd := by
    apply RelativeWidthJetBound.of_germ
    refine Eventually.of_forall fun s t _ ↦ ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hTime : ContDiffOn ℝ ∞ time S :=
    contDiff_snd.contDiffOn.congr fun _ hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hLen : ContDiffOn ℝ ∞ (fun z : Point ↦ c (stripParameter z.1)) S := by
    simp only [hc]
    exact ((contDiff_continuationBoundedLength (T+1)).comp contDiff_fst).contDiffOn
  have hPS : ContDiffOn ℝ ∞ p S := hLen.prodMk hTime
  have hP₀S : ContDiffOn ℝ ∞ p₀ S := contDiffOn_const.prodMk contDiff_snd.contDiffOn
  have hTpS : ContDiffOn ℝ ∞ tp S := finiteH_actualTaper_smooth forward T τ hτ
  have hTmS : ContDiffOn ℝ ∞ tm S :=
    (((contDiff_const.sub contDiff_snd).mul contDiff_const).contDiffOn :
      ContDiffOn ℝ ∞ (fun z : Point ↦ (1-z.2)*compactClock forward T (face d)) S)
  obtain ⟨hvS,hv₀S,hvRate⟩ :=
    finiteH_rawCentre_tail W forward d hT c hc τ hτ u v hvRead x hFace hu hρ hB hRate
  have hvRate' : RelativeWidthJetBound (tail d) ρ v₁ v₀ := hvRate
  have hES : ContDiffOn ℝ ∞ E S := F.matrix_smooth
  have hE₀S : ContDiffOn ℝ ∞ E₀ S := contDiffOn_const
  have hE : RelativeWidthJetBound (tail d) ρ E E₀ := by
    obtain ⟨_,B₀,hB₀,hR₀⟩ := hMatrix
    exact ⟨B₀,hB₀.le,hR₀.mono fun _ hs t ht ↦ by
      simpa only [E,E₀,fderivWithin_const_apply,sub_zero] using hs t ht⟩
  refine ⟨hPS.prodMk (hTpS.prodMk (hTime.prodMk (hvS.prodMk hES))),
    hP₀S.prodMk (hTmS.prodMk (contDiff_snd.contDiffOn.prodMk (hv₀S.prodMk hE₀S))),?_⟩
  have hV := RelativeWidthJetBound.prodMk (hvS.differentiableOn (by simp))
    (hv₀S.differentiableOn (by simp)) (hES.differentiableOn (by simp))
    (hE₀S.differentiableOn (by simp)) hvRate' hE
  have hQ := RelativeWidthJetBound.prodMk (hTime.differentiableOn (by simp))
    differentiable_snd.differentiableOn ((hvS.prodMk hES).differentiableOn (by simp))
    ((hv₀S.prodMk hE₀S).differentiableOn (by simp)) hTrel hV
  have hRest := RelativeWidthJetBound.prodMk (hTpS.differentiableOn (by simp))
    (hTmS.differentiableOn (by simp)) ((hTime.prodMk (hvS.prodMk hES)).differentiableOn (by simp))
    ((contDiff_snd.contDiffOn.prodMk (hv₀S.prodMk hE₀S)).differentiableOn (by simp)) hTp hQ
  exact RelativeWidthJetBound.prodMk (hPS.differentiableOn (by simp))
    (hP₀S.differentiableOn (by simp)) ((hTpS.prodMk (hTime.prodMk (hvS.prodMk hES))).differentiableOn (by simp))
    ((hTmS.prodMk (contDiff_snd.contDiffOn.prodMk (hv₀S.prodMk hE₀S))).differentiableOn (by simp)) hP hRest

/-- The finite absolute feature on the same selected inverse centre and
certified frame approaches both literal signed frozen features at the two
unchanged actual rates. Both stationary full chord paths and the retained
native end certificate are those of the original fixed strip. -/
theorem finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip D₀ lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ)
    (hIn : ∀ t : ChordInterval, input t = input chordStart)
    (hOut : ∀ t : ChordInterval, output t = output chordStart)
    (v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) S)
    (F : CobordismFixedBoundaryAmbientFrame incl v) :
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    SphereStripCertifiedTails v₀ T₀.matrix →
    SphereStripCertifiedTails v₁ T₁.matrix →
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
      (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
        ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
      ((continuationRetainedCertFrameSphereProduct vD Td).matrix q)) →
    let χ := stripMap (clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix))
    ∃ rPos rNeg : ℝ, 0 < rPos ∧ 0 < rNeg ∧ δ < rPos ∧ δ < rNeg ∧
      ContinuationEndJetsAt u false input rPos ∧ ContinuationEndJetsAt u true output rNeg ∧
      ContDiffOn ℝ ∞ χ S ∧
      ∀ d : Bool, let r := if d then rPos else rNeg
        let β := finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd
        CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|)) ∧
        ContDiffOn ℝ ∞ β S ∧ RelativeWidthJetBound (tail d) (fun s ↦ Real.exp (-r * |s|)) χ β := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMat χ
  obtain ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,_⟩ := hEnd
  have hu : ContDiffOn ℝ ∞ (incl ∘ stripMap u.map) S :=
    ((incl).contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hSigned (d : Bool) :
      let r := if d then rPos else rNeg
      let β := finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd
      ContDiffOn ℝ ∞ χ S ∧
        CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|)) ∧
        ContDiffOn ℝ ∞ β S ∧ RelativeWidthJetBound (tail d) (fun s ↦ Real.exp (-r * |s|)) χ β := by
    let r := if d then rPos else rNeg
    let g : C(ChordInterval,Target) := if d then input else output
    let x := g chordStart
    have hr : 0 < r := by
      cases d
      · exact hNeg
      · exact hPos
    have hJets : ContinuationEndJetsAt u (!d) g r := by
      cases d
      · exact hJetsNeg
      · exact hJetsPos
    have hChord : ∀ t : ChordInterval, g t = x := by
      cases d
      · exact hOut
      · exact hIn
    have hFace (t : ChordInterval) : u.map (face d,t) = x := by
      have h : u.map (face d,t) = g t := by
        cases d
        · exact u.atOutput t
        · exact u.atInput t
      exact h.trans (hChord t)
    have hF := finiteH_sameCertifiedFrame_signedMatrixProfile W forward d T τ hτ u v hvRead F
      hr hJets hChord T₀ T₁ Td hT₀ hT₁ hTd hMat
    have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d
    obtain ⟨B,hB,hPhys⟩ := ContinuationEndJetsAt.stationaryPhysicalFirstJet u d g hJets x hChord
      incl (incl).contMDiff
    obtain ⟨hχ,hβ,hRate⟩ :=
      finiteH_feature_tail_fromMatrix W forward d hT c hc τ hτ u.map v hvRead x hFace hu F
        hρ hB.le (hPhys.mono fun _ hs t ht ↦ (hs t ht).2) hF
    exact ⟨hχ,hF,hβ,hRate⟩
  exact ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,(hSigned false).1,
    fun d ↦ (hSigned d).2⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
