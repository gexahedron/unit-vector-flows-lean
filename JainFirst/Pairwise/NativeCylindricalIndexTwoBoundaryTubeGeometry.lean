module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySection
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The retained finite neck ball supplies the physical closed-time tube
witnesses. The only possible radius reduction is an ordinary restriction
of that ball and the two original exterior tube balls; neither the
retained weight nor any coordinate or asymptotic datum is changed. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open TauCeti.Floer (pregluingCutoff pregluingCutoff_of_le_neg_one pregluingCutoff_of_one_le)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ClosedBuffer" w:max => Set.prod (Icc (-w : ℝ) w) (Icc (0 : ℝ) 1)
local notation "Middle" w:max => Set.prod (Ioo (-w : ℝ) w) (Icc (0 : ℝ) 1)

variable {X Y E H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (a : C(Square,X)) (b : C(Square,Y))
  {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
  {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
  (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)

set_option quotPrecheck false in
local notation "left" => (fun z : Point ↦ a (stripParameter z.1,chordParameter z.2))
set_option quotPrecheck false in
local notation "right" => (fun z : Point ↦ b (stripParameter z.1,chordParameter z.2))
local notation "Λ" => compactChordSplice F₀ F₁ eL eR

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- A fixed restriction sufficient for both original component geometry
domains and both completed source charts. Choice does not depend on
neck length or on the retained weight. -/
theorem exists_fixed_splice_radius (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    ∃ r > (0 : ℝ), r ≤ N.radius ∧
      MapsTo eL (ball (0 : E) r) (ball 0 S.radius ∩ ball 0 r₀) ∧
      MapsTo eR (ball (0 : E) r) (ball 0 T.radius ∩ ball 0 r₁) := by
  let L : Set E := eL ⁻¹' (ball 0 S.radius ∩ ball 0 r₀)
  let R : Set E := eR ⁻¹' (ball 0 T.radius ∩ ball 0 r₁)
  have hlo : IsOpen L := (isOpen_ball.inter isOpen_ball).preimage eL.continuous
  have hro : IsOpen R := (isOpen_ball.inter isOpen_ball).preimage eR.continuous
  have hl : (0 : E) ∈ L := by simp [L,mem_ball_self S.radius_pos,mem_ball_self hr₀]
  have hr : (0 : E) ∈ R := by simp [R,mem_ball_self T.radius_pos,mem_ball_self hr₁]
  obtain ⟨r,hp,hs⟩ := Metric.mem_nhds_iff.mp
    ((hlo.inter hro).mem_nhds (show (0 : E) ∈ L ∩ R from ⟨hl,hr⟩))
  exact ⟨min r N.radius,lt_min hp N.radius_pos,min_le_right _ _,
    fun _ hx ↦ (hs (ball_subset_ball (min_le_left _ _) hx)).1,
    fun _ hx ↦ (hs (ball_subset_ball (min_le_left _ _) hx)).2⟩

omit [I.Boundaryless] in
/-- All buffer hypotheses used by the completed tube are derived from
the retained compact feature ball. In particular both full displaced
physical plateaux and both zero-centre component chart memberships
come from its original feature domain, and are not extra assumptions. -/
theorem exists_retained_neckTube_geometry
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hLeft : ContDiffOn ℝ ∞ left closedStrip) (hRight : ContDiffOn ℝ ∞ right closedStrip)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hRead₀ : ∀ s x, x ∈ ball (0 : E) r₀ → F₀ (left s,x) = S.coordinateTube ψ (s,x))
    (hRead₁ : ∀ s x, x ∈ ball (0 : E) r₁ → F₁ (right s,x) = T.coordinateTube ψ (s,x))
    (hSource₀ : ∀ s x, x ∈ ball (0 : E) r₀ → (left s,x) ∈ U₀ → S.tube (s,x) ∈ ψ.source)
    (hSource₁ : ∀ s x, x ∈ ball (0 : E) r₁ → (right s,x) ∈ U₁ → T.tube (s,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target) :
    ∃ trim ≥ (0 : ℝ), ∀ ℓ W, trim+W ≤ ℓ →
      (∀ z ∈ ClosedBuffer W, S.tube (z+(ℓ,0),0) ∈ ψ.source ∧ T.tube (z-(ℓ,0),0) ∈ ψ.source) ∧
      ContDiffOn ℝ ∞ (fun p : Point × E ↦ DirectSplice.coordinate ψ S T eL eR ℓ p.1 p.2) (Middle W ×ˢ ball 0 N.radius) ∧
      ContDiffOn ℝ ∞ (DirectSplice.movingFrame ψ S T eL eR ℓ) (Middle W) ∧
      (∀ z ∈ ClosedBuffer W, DirectSplice.movingFrame ψ S T eL eR ℓ z = fiberDerivative Λ (spatialSpliceMiddleFeature left right ℓ z,0)) ∧
      (∀ z ∈ ClosedBuffer W, ∀ x ∈ ball (0 : E) N.radius,
        DirectSplice.coordinate ψ S T eL eR ℓ z x = Λ (spatialSpliceMiddleFeature left right ℓ z,x)) ∧
      (∀ z ∈ ClosedBuffer W, ∀ x ∈ ball (0 : E) N.radius,
        DirectSplice.coordinate ψ S T eL eR ℓ z x ∈ ψ.target ∧ (fderiv ℝ (DirectSplice.coordinate ψ S T eL eR ℓ z) x).IsInvertible) ∧
      (∀ z ∈ ClosedBuffer W, InjOn (DirectSplice.coordinate ψ S T eL eR ℓ z) (ball 0 N.radius)) ∧
      (∀ z ∈ ClosedBuffer W, ∀ x ∈ ball (0 : E) N.radius, z.1 ≤ -1 →
        (DirectSplice.fibreJacobian ψ S T ℓ z).1.IsInvertible ∧ S.tube (z+(ℓ,0),eL x) ∈ ψ.source) ∧
      (∀ z ∈ ClosedBuffer W, ∀ x ∈ ball (0 : E) N.radius, 1 ≤ z.1 →
        (DirectSplice.fibreJacobian ψ S T ℓ z).2.IsInvertible ∧ T.tube (z-(ℓ,0),eR x) ∈ ψ.source) := by
  obtain ⟨trim,htrim,hFeatures⟩ := N.tail_features
  refine ⟨trim,htrim,fun ℓ W hℓ ↦ ?_⟩
  let q := spatialSpliceMiddleFeature left right ℓ
  have hQ (z : Point) (hz : z ∈ ClosedBuffer W) : q z ∈ N.features := by
    have hL₂ : (z+(ℓ,0)).2 = z.2 := by change z.2 + 0 = z.2; exact add_zero _
    have hR₂ : (z-(ℓ,0)).2 = z.2 := by change z.2 - 0 = z.2; exact sub_zero _
    change (a (stripParameter ((z+(ℓ,0)).1),chordParameter ((z+(ℓ,0)).2)),
      b (stripParameter ((z-(ℓ,0)).1),chordParameter ((z-(ℓ,0)).2)),pregluingCutoff z.1) ∈ N.features
    rw [hL₂,hR₂]
    exact hFeatures ℓ z.1 (chordParameter z.2) (by linarith [(abs_le.mpr hz.1 : |z.1| ≤ W)])
  have hBase (z : Point) (hz : z ∈ ClosedBuffer W) := N.base_domain (q z) (hQ z hz)
  have hdL (z : Point) (hz : z ∈ ClosedBuffer W) : DifferentiableAt ℝ F₀ (left (z+(ℓ,0)),0) :=
    ((hF₀ _ (hBase z hz).1).contDiffAt (hU₀.mem_nhds (hBase z hz).1)).differentiableAt (by simp)
  have hdR (z : Point) (hz : z ∈ ClosedBuffer W) : DifferentiableAt ℝ F₁ (right (z-(ℓ,0)),0) :=
    ((hF₁ _ (hBase z hz).2.1).contDiffAt (hU₁.mem_nhds (hBase z hz).2.1)).differentiableAt (by simp)
  have hJ (z : Point) (hz : z ∈ ClosedBuffer W) :
      DirectSplice.fibreJacobian ψ S T ℓ z =
        (fiberDerivative F₀ ((q z).1,0),fiberDerivative F₁ ((q z).2.1,0)) :=
    fibreJacobian_eq_finiteFeature_readback ψ S T ℓ left right F₀ F₁ hr₀ hr₁ hRead₀ hRead₁
      z (hdL z hz) (hdR z hz)
  have hEq (z : Point) (hz : z ∈ ClosedBuffer W) (x : E) (hx : x ∈ ball 0 N.radius) :
      DirectSplice.coordinate ψ S T eL eR ℓ z x = Λ (q z,x) :=
    coordinate_eq_finiteFeature_readback ψ S T eL eR ℓ left right F₀ F₁ hr₀ hr₁
      hRead₀ hRead₁ z x (hdL z hz) (hdR z hz)
      (N.displaced (q z) (hQ z hz) x hx).2.2.1 (N.displaced (q z) (hQ z hz) x hx).2.2.2.1
  have hZero (z : Point) (hz : z ∈ ClosedBuffer W) :
      S.tube (z+(ℓ,0),0) ∈ ψ.source ∧ T.tube (z-(ℓ,0),0) ∈ ψ.source :=
    ⟨hSource₀ _ _ (mem_ball_self hr₀) (hBase z hz).1,
      hSource₁ _ _ (mem_ball_self hr₁) (hBase z hz).2.1⟩
  have hq := contDiffOn_spatialSpliceMiddleFeature left right ℓ hLeft hRight
  have hcb : ∀ z ∈ Middle W, z ∈ ClosedBuffer W := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hFrame (z : Point) (hZ : z ∈ ClosedBuffer W) :
      DirectSplice.movingFrame ψ S T eL eR ℓ z = fiberDerivative Λ (q z,0) := by
    have hGerm : DirectSplice.coordinate ψ S T eL eR ℓ z =ᶠ[𝓝 (0 : E)] fun y ↦ Λ (q z,y) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self N.radius_pos)] with y hy
      exact hEq z hZ y hy
    have hp : (q z,(0 : E)) ∈ N.features ×ˢ ball (0 : E) N.radius :=
      ⟨hQ z hZ,mem_ball_self N.radius_pos⟩
    have hD := ((N.smooth _ hp).contDiffAt
      ((N.features_isOpen.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
    exact (DirectSplice.hasFDerivAt_coordinate_zero ψ S T eL eR ℓ hZ.2
      (hZero z hZ).1 (hZero z hZ).2).fderiv.symm.trans
      (hGerm.fderiv_eq.trans (hasFDerivAt_fiberDerivative Λ hD).fderiv)
  refine ⟨hZero,?_,?_,hFrame,hEq,?_,?_,?_,?_⟩
  · have hPull : MapsTo Prod.fst (Middle W ×ˢ ball (0 : E) N.radius) closedStrip :=
      fun w hw ↦ hw.1.2
    have hProd : ContDiffOn ℝ ∞ (fun w : Point × E ↦ (q w.1,w.2))
        (Middle W ×ˢ ball 0 N.radius) :=
      (hq.comp contDiff_fst.contDiffOn hPull).prodMk contDiff_snd.contDiffOn
    exact (N.smooth.comp hProd (fun w hw ↦ ⟨hQ _ (hcb _ hw.1),hw.2⟩)).congr
      (fun w hw ↦ hEq w.1 (hcb w.1 hw.1) w.2 hw.2)
  · have hf : ContDiffOn ℝ ∞ (fiberDerivative Λ) (N.features ×ˢ ball 0 N.radius) := by
      intro w hw
      have h := (N.smooth w hw).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hw)
      have hc : ContDiffAt ℝ ∞
          (fun p : (X × Y × ℝ) × E ↦
            (fderiv ℝ Λ p).comp (ContinuousLinearMap.inr ℝ (X × Y × ℝ) E)) w :=
        (h.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const
      exact hc.contDiffWithinAt
    have hSubset : Middle W ⊆ closedStrip := fun _ hz ↦ hz.2
    have hc : ContDiffOn ℝ ∞ (fun z ↦ fiberDerivative Λ (q z,0)) (Middle W) :=
      hf.comp ((hq.mono hSubset).prodMk contDiffOn_const)
        (fun z hz ↦ ⟨hQ z (hcb z hz),mem_ball_self N.radius_pos⟩)
    exact hc.congr (fun z hz ↦ hFrame z (hcb z hz))
  · intro z hz x hx
    have hGeom := N.displaced (q z) (hQ z hz) x hx
    refine ⟨by rw [hEq z hz x hx]; exact hChart hGeom.2.2.2.2.1,?_⟩
    have hGerm : DirectSplice.coordinate ψ S T eL eR ℓ z =ᶠ[𝓝 x] fun y ↦ Λ (q z,y) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hEq z hz y hy
    have hp : (q z,x) ∈ N.features ×ˢ ball (0 : E) N.radius := ⟨hQ z hz,hx⟩
    have hD := ((N.smooth _ hp).contDiffAt
      ((N.features_isOpen.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
    rw [hGerm.fderiv_eq,(hasFDerivAt_fiberDerivative Λ hD).fderiv]
    exact hGeom.2.2.2.2.2
  · intro z hz x hx y hy he
    rw [hEq z hz x hx,hEq z hz y hy] at he
    exact N.fibre_injective (q z) (hQ z hz) hx hy he
  · intro z hz x hx hs
    have hInv := (hBase z hz).2.2.1
    have hSwap : compactChordSpliceLeft F₀ F₁ eL eR (q z,x) = (left (z+(ℓ,0)),eL x) := by
      simp only [compactChordSpliceLeft,compactChordSpliceJacobian,q,spatialSpliceMiddleFeature,
        pregluingCutoff_of_le_neg_one hs,sub_self,one_smul,zero_smul,add_zero,
        ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
      change (_, (fiberDerivative F₀ ((q z).1,0)).inverse
        (fiberDerivative F₀ ((q z).1,0) (eL x))) = (_,eL x)
      rw [hInv.inverse_apply_self]
    have hGeom := N.displaced (q z) (hQ z hz) x hx
    refine ⟨by rw [hJ z hz]; exact hInv, hSource₀ _ _ ?_ ?_⟩
    · simpa only [hSwap] using hGeom.2.2.1
    · simpa only [hSwap] using hGeom.1
  · intro z hz x hx hs
    have hInv := (hBase z hz).2.2.2
    have hSwap : compactChordSpliceRight F₀ F₁ eL eR (q z,x) = (right (z-(ℓ,0)),eR x) := by
      simp only [compactChordSpliceRight,compactChordSpliceJacobian,q,spatialSpliceMiddleFeature,
        pregluingCutoff_of_one_le hs,sub_zero,one_smul,zero_smul,zero_add,
        ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
      change (_, (fiberDerivative F₁ ((q z).2.1,0)).inverse
        (fiberDerivative F₁ ((q z).2.1,0) (eR x))) = (_,eR x)
      rw [hInv.inverse_apply_self]
    have hGeom := N.displaced (q z) (hQ z hz) x hx
    refine ⟨by rw [hJ z hz]; exact hInv,hSource₁ _ _ ?_ ?_⟩
    · simpa only [hSwap] using hGeom.2.2.2.1
    · simpa only [hSwap] using hGeom.2.1

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neckTube_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neckTube_geometry
