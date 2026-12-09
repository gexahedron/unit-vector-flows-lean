module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.DiscTargets
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentitiesBridge
public import JainFirst.Unconditional.Polygon.Caps.Excision.DiscIdentities

/-!
# Jet calculus of GZ (node `cap-degree`, package B)

The pointwise jet identities behind the sixteen excision identities of GZ (Seidel, §11c, (11.9)):

* generic: the composite `backward ∘ forward` for two data whose frames agree up to a sign `ε` and whose
  weights differ (`discBackwardJet_forward_ratio`), the chain rule of the backward coefficient
  (`gz_stripFibreJetField_discBackwardJet`), its germ dependence, the reflected-frame identity with a weight
  ratio (`gz_jetSign_discBackwardJet`), the affine field of a Euclidean jet;
* geometric: the frames of the two cap data in the host chart `Γ₁ = R.chartCoordinate i₁`
  (`gzSin_frame`: the input cap frame is the coordinate frame for `s ≤ L + 1`; `gzSout_frame`: the output cap
  frame is MINUS the coordinate frame for `dep₀ ≤ L' + 1`), the three disc cutoffs as chart pullbacks
  (`σ_in = sin θ(s)`, `σ_out = sin θ(−s − τ)`, `χ = 1 − sin² θ₃(−s − τ)`).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local notation "Point" => (ℝ × ℝ)

/-! ### Generic jet lemmas -/

section Generic

variable {V₁ V₂ E : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n m : ℕ} {S S' : SobolevData} {d : Domain n} {d' : Domain m}

/-- **The jet of `backward ∘ forward` for two data with proportional weights**: at an open-disc point
where the frame of `S'` is `ε` times that of `S`, the backward coefficient of `S'` on the forward
transplant (datum `S`) of a jet `a` is `(S'.weight / S.weight) • jetMul S' (Ψ ∘ Φ)` on `a` with its
derivative slots multiplied by `ε`. -/
theorem discBackwardJet_forward_ratio {Φ : ℂ → V₁ →L[ℝ] E} {Ψ : ℂ → E →L[ℝ] V₂} (hS : S.Valid d)
    {z : ℂ} (hz : z ∈ Floer.openDisc) (hΦ : DifferentiableAt ℝ Φ z)
    (hΨ : DifferentiableAt ℝ Ψ z) (ε : ℝ) (h1 : S'.first z = ε • S.first z)
    (h2 : S'.second z = ε • S.second z) (a : V₁ × V₁ × V₁) :
    discBackwardJet S' d' Ψ z (discForwardValue S Φ z a, discForwardDeriv S d Φ z a) =
      (S'.weight z / S.weight z) •
        jetMul S' d' (fun w ↦ (Ψ w).comp (Φ w)) z (a.1, ε • a.2.1, ε • a.2.2) := by
  have hzS : z ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hz
  have hw0 : S.weight z ≠ 0 := (hS.2.2.2.2.2 z hzS).1.ne'
  set S'' := withWeight S' S.weight
  have key := discBackwardJet_forward (S' := S'') (d' := d') hS hz hΦ hΨ ε h1 h2 rfl a
  have hj : jetMul S'' d' (fun w ↦ (Ψ w).comp (Φ w)) z = jetMul S' d' (fun w ↦ (Ψ w).comp (Φ w)) z :=
    rfl
  rw [hj] at key
  rw [← key, discBackwardJet_apply, discBackwardJet_apply]
  change S'.weight z • _ = (S'.weight z / S.weight z) • S.weight z • _
  rw [smul_smul, div_mul_cancel₀ _ hw0]
  rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Chain rule of the backward transplant** (the generic form of `mixed_stripFibreJetField_discBackwardJet`). -/
theorem gz_stripFibreJetField_discBackwardJet {A : Point → V →L[ℝ] V} {Ψ : ℂ → E →L[ℝ] V}
    {Γ : ℂ → Point} {w : ℂ} (hd : d.surface ∈ 𝓝 w) (hΓ : DifferentiableAt ℝ Γ w)
    (hA : DifferentiableAt ℝ A (Γ w)) (hΨ : DifferentiableAt ℝ Ψ w)
    (h1 : fderiv ℝ Γ w (S.first w) = (1, 0)) (h2 : fderiv ℝ Γ w (S.second w) = (0, 1))
    (p : E × (ℂ →L[ℝ] E)) :
    stripFibreJetField A (Γ w) (discBackwardJet S d Ψ w p) =
      discBackwardJet S d (fun y ↦ (A (Γ y)).comp (Ψ y)) w p := by
  have hAΓ : DifferentiableAt ℝ (fun y ↦ A (Γ y)) w := hA.comp w hΓ
  have hcomp := fderiv_clm_comp hAΓ hΨ
  have hAd : fderiv ℝ (fun y ↦ A (Γ y)) w = (fderiv ℝ A (Γ w)).comp (fderiv ℝ Γ w) :=
    fderiv_comp w hA hΓ
  rw [discBackwardJet_apply, discBackwardJet_apply, fderivWithin_of_mem_nhds hd,
    fderivWithin_of_mem_nhds hd, hcomp, hAd, stripFibreJetField_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, add_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, h1, h2, smul_add]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_add] <;> abel

/-- The backward coefficient depends only on the germ of the field. -/
theorem gz_discBackwardJet_congr {Ψ Ψ' : ℂ → E →L[ℝ] V} {w : ℂ} (h : Ψ =ᶠ[𝓝 w] Ψ') :
    discBackwardJet S d Ψ w = discBackwardJet S d Ψ' w := by
  have h0 : Ψ w = Ψ' w := h.eq_of_nhds
  have h1 : fderivWithin ℝ Ψ d.surface w = fderivWithin ℝ Ψ' d.surface w :=
    (h.filter_mono nhdsWithin_le_nhds).fderivWithin_eq h0
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [discBackwardJet_apply, discBackwardJet_apply, h0, h1]

/-- A field vanishing near the point has vanishing backward coefficient. -/
theorem gz_discBackwardJet_eq_zero {Ψ : ℂ → E →L[ℝ] V} {w : ℂ} (h : Ψ =ᶠ[𝓝 w] fun _ ↦ 0)
    (p : E × (ℂ →L[ℝ] E)) : discBackwardJet S d Ψ w p = 0 := by
  rw [gz_discBackwardJet_congr h, discBackwardJet_apply, fderivWithin_const_apply]
  simp

/-- **A datum with the reflected frame and another weight**: if the frame of `S'` is minus that of `S`,
the backward coefficient of `S'` is the jet reflection of that of `S`, times the weight ratio. -/
theorem gz_jetSign_discBackwardJet {Ψ : ℂ → E →L[ℝ] V} {w : ℂ} (hd : d.surface ∈ 𝓝 w)
    (hd' : d'.surface ∈ 𝓝 w) (h1 : S'.first w = -S.first w) (h2 : S'.second w = -S.second w)
    (hw0 : S.weight w ≠ 0) (p : E × (ℂ →L[ℝ] E)) :
    jetSign (discBackwardJet S' d' Ψ w p) = (S'.weight w / S.weight w) • discBackwardJet S d Ψ w p := by
  rw [discBackwardJet_apply, discBackwardJet_apply, fderivWithin_of_mem_nhds hd,
    fderivWithin_of_mem_nhds hd', h1, h2, jetSign_apply, smul_smul, div_mul_cancel₀ _ hw0]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, map_neg, neg_apply] <;> module

/-- The affine field with a prescribed Euclidean jet at `w`. -/
theorem gz_exists_affine_field (w : ℂ) (j : V × (ℂ →L[ℝ] V)) :
    ∃ ξ : ℂ → V, DifferentiableAt ℝ ξ w ∧ ξ w = j.1 ∧ fderiv ℝ ξ w = j.2 := by
  refine ⟨fun y ↦ j.1 + j.2 (y - w), ?_, by simp, ?_⟩
  · exact (differentiableAt_const _).add (j.2.differentiableAt.comp w
      (differentiableAt_id.sub (differentiableAt_const _)))
  · have h : HasFDerivAt (fun y ↦ j.1 + j.2 (y - w)) j.2 w := by
      have h1 : HasFDerivAt (fun y : ℂ ↦ y - w) (ContinuousLinearMap.id ℝ ℂ) w :=
        (hasFDerivAt_id w).sub_const w
      simpa using (j.2.hasFDerivAt.comp w h1).const_add j.1
    exact h.fderiv

end Generic

/-! ### Geometry of the two cap data in the host chart -/

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

section Geometry

/-- The inverse chart reads the chart derivative as the coordinate derivative (generic in the end). -/
theorem gz_fderiv_chartCoordinate_strip (k : Fin (n + 1)) {w : ℂ} (hw : w ∈ Floer.openDisc)
    (v : Point) :
    fderiv ℝ (R.chartCoordinate k) w (fderiv ℝ (R.strip k) (R.chartCoordinate k w) v) = v := by
  have hwS := openDisc_subset_surface' (d := d) hw
  set p := R.chartCoordinate k w with hpdef
  have hpC : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip k hwS
  have hsd : DifferentiableAt ℝ (R.strip k) p := (R.strip_contDiffAt k hpC).differentiableAt (by simp)
  have hΓd : DifferentiableAt ℝ (R.chartCoordinate k) w :=
    (R.chartCoordinate_contDiffAt k hwS).differentiableAt (by simp)
  have hid : (fderiv ℝ (R.strip k) p).comp (fderiv ℝ (R.chartCoordinate k) w) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp w hsd hΓd]
    have hev : (fun y ↦ R.strip k (R.chartCoordinate k y)) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with y hy
      exact strip_chartCoordinate_of_openDisc R k hy
    exact (hev.fderiv_eq).trans fderiv_id
  have hinj : Function.Injective (fderiv ℝ (R.strip k) p) := by
    intro x y hxy
    rw [strip_fderiv_apply R k hpC, strip_fderiv_apply R k hpC] at hxy
    have hc : R.cylindricalEndVector k (R.strip k p) ≠ 0 := by
      rw [strip_chartCoordinate_of_openDisc R k hw]
      exact R.cylindricalEndVector_ne_zero k hwS
    exact Complex.equivRealProdCLM.symm.injective (mul_right_cancel₀ hc hxy)
  apply hinj
  exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (fderiv ℝ (R.strip k) p v)) hid

/-- **The input cap frame is the coordinate frame of `Γ₁`** at open-disc points of depth `≤ L + 1`. -/
theorem gzSin_frame {L δ : ℝ} {w : ℂ} (hw : w ∈ Floer.openDisc) (hp : (Γ₁ w).1 ≤ L + 1) :
    (inputCapSobolevData R i₁ L δ).first w = fderiv ℝ (R.strip i₁) (Γ₁ w) (1, 0) ∧
      (inputCapSobolevData R i₁ L δ).second w = fderiv ℝ (R.strip i₁) (Γ₁ w) (0, 1) := by
  have hwS := openDisc_subset_surface' (d := d) hw
  set p := Γ₁ w with hpdef
  have hpC : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip i₁ hwS
  have hsw : R.strip i₁ p = w := strip_chartCoordinate_of_openDisc R i₁ hw
  have hfirst : (inputCapSobolevData R i₁ L δ).first w = fderiv ℝ (R.strip i₁) p (1, 0) := by
    have h := (inputCapSobolevData_on_strip R i₁ (L := L) (δ := δ) hpC).1 hp
    rw [hsw] at h
    rw [h, strip_fderiv_apply R i₁ hpC, hsw, Complex.equivRealProdCLM_symm_apply]
    simp
  refine ⟨hfirst, ?_⟩
  rw [inputCapSobolevData_second, hfirst, strip_fderiv_apply R i₁ hpC,
    strip_fderiv_apply R i₁ hpC, Complex.equivRealProdCLM_symm_apply,
    Complex.equivRealProdCLM_symm_apply]
  simp

theorem gz_strip_zero_fun : R.strip 0 = fun p ↦ R.strip i₁ (stripShift (-τ) p) := by
  funext p
  rw [strip_zero_eq]
  rfl

theorem gz_fderiv_strip_zero {p : Point} (hp : p ∈ closedStrip) (v : Point) :
    fderiv ℝ (R.strip 0) p v = fderiv ℝ (R.strip i₁) (stripShift (-τ) p) v := by
  have hs : HasFDerivAt (stripShift (-τ)) (ContinuousLinearMap.id ℝ Point) p := by
    rw [stripShift_eq_add]
    exact (hasFDerivAt_id p).add_const _
  have hpC : DifferentiableAt ℝ (R.strip i₁) (stripShift (-τ) p) :=
    (R.strip_contDiffAt i₁ (stripShift_mem_closedStrip _ hp)).differentiableAt (by simp)
  have hc : (fun p ↦ R.strip i₁ (stripShift (-τ) p)) = R.strip i₁ ∘ stripShift (-τ) := rfl
  rw [gz_strip_zero_fun R, hc, fderiv_comp p hpC hs.differentiableAt, hs.fderiv]
  rfl

/-- **The output cap frame is MINUS the coordinate frame of `Γ₁`** at open-disc points of output depth
`≤ L' + 1`. -/
theorem gzSout_frame {L' δ : ℝ} {w : ℂ} (hw : w ∈ Floer.openDisc) (hp : R.endDepth 0 w ≤ L' + 1) :
    (outputCapSobolevData R L' δ).first w = -fderiv ℝ (R.strip i₁) (Γ₁ w) (1, 0) ∧
      (outputCapSobolevData R L' δ).second w = -fderiv ℝ (R.strip i₁) (Γ₁ w) (0, 1) := by
  have hwS := openDisc_subset_surface' (d := d) hw
  have hwP : w ∈ gzSurface d hn := openDisc_subset_pairSurface hw
  set p := R.chartCoordinate 0 w with hpdef
  have hpC : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip 0 hwS
  have hsw : R.strip 0 p = w := strip_chartCoordinate_of_openDisc R 0 hw
  have hp' : ((-p.1, 1 - p.2) : Point) ∈ closedStrip := ⟨by linarith [hpC.2], by linarith [hpC.1]⟩
  have hpp : ((-(-p.1, 1 - p.2).1, 1 - (-p.1, 1 - p.2).2) : Point) = p := by
    ext <;> simp
  have hdep : -p.1 ≤ L' + 1 := by
    have := endDepth_zero_eq R hwP
    rw [chartCoordinate_zero_eq R hwP] at hpdef
    rw [hpdef]
    simp only
    linarith
  have hshift : stripShift (-τ) p = Γ₁ w := by
    rw [hpdef, chartCoordinate_zero_eq R hwP]
    ext <;> simp [stripShift]
  have hfirst : (outputCapSobolevData R L' δ).first w = -fderiv ℝ (R.strip 0) p (1, 0) := by
    have h := (outputCapSobolevData_on_strip R (L := L') (δ := δ) hp').1 hdep
    rw [hpp, hsw] at h
    rw [h, strip_fderiv_apply R 0 hpC, hsw, Complex.equivRealProdCLM_symm_apply]
    simp
  have hsecond : (outputCapSobolevData R L' δ).second w = -fderiv ℝ (R.strip 0) p (0, 1) := by
    rw [outputCapSobolevData_second, hfirst, strip_fderiv_apply R 0 hpC,
      strip_fderiv_apply R 0 hpC, Complex.equivRealProdCLM_symm_apply,
      Complex.equivRealProdCLM_symm_apply]
    simp
  rw [gz_fderiv_strip_zero R hpC, hshift] at hfirst hsecond
  exact ⟨hfirst, hsecond⟩

theorem gzSin_coord {L δ : ℝ} {w : ℂ} (hw : w ∈ Floer.openDisc) (hp : (Γ₁ w).1 ≤ L + 1) :
    fderiv ℝ Γ₁ w ((inputCapSobolevData R i₁ L δ).first w) = (1, 0) ∧
      fderiv ℝ Γ₁ w ((inputCapSobolevData R i₁ L δ).second w) = (0, 1) := by
  obtain ⟨h1, h2⟩ := gzSin_frame R (δ := δ) hw hp
  exact ⟨by rw [h1]; exact gz_fderiv_chartCoordinate_strip R i₁ hw _,
    by rw [h2]; exact gz_fderiv_chartCoordinate_strip R i₁ hw _⟩

theorem gzSout_coord {L' δ : ℝ} {w : ℂ} (hw : w ∈ Floer.openDisc) (hp : R.endDepth 0 w ≤ L' + 1) :
    fderiv ℝ Γ₁ w ((outputCapSobolevData R L' δ).first w) = -(1, 0) ∧
      fderiv ℝ Γ₁ w ((outputCapSobolevData R L' δ).second w) = -(0, 1) := by
  obtain ⟨h1, h2⟩ := gzSout_frame R (δ := δ) hw hp
  exact ⟨by rw [h1, map_neg, gz_fderiv_chartCoordinate_strip R i₁ hw],
    by rw [h2, map_neg, gz_fderiv_chartCoordinate_strip R i₁ hw]⟩

/-- **The two frames are opposite** where both are cylindrical. -/
theorem gzSout_eq_neg_Sin {L L' δ : ℝ} {w : ℂ} (hw : w ∈ Floer.openDisc) (hp : (Γ₁ w).1 ≤ L + 1)
    (hp' : R.endDepth 0 w ≤ L' + 1) :
    (outputCapSobolevData R L' δ).first w = -(inputCapSobolevData R i₁ L δ).first w ∧
      (outputCapSobolevData R L' δ).second w = -(inputCapSobolevData R i₁ L δ).second w := by
  obtain ⟨a1, a2⟩ := gzSin_frame R (δ := δ) hw hp
  obtain ⟨b1, b2⟩ := gzSout_frame R (δ := δ) hw hp'
  exact ⟨by rw [a1, b1], by rw [a2, b2]⟩

theorem differentiableAt_gzCoord {w : ℂ} (hw : w ∈ Floer.openDisc) : DifferentiableAt ℝ Γ₁ w :=
  (contDiffAt_gzCoord R (openDisc_subset_pairSurface hw)).differentiableAt (by simp)

/-! ### The cutoffs in the chart -/

/-- The wide body cutoff as a function of `s`. -/
@[expose] def gzChiS (t s : ℝ) : ℝ := 1 - excisionSin 3 (-s - t) ^ 2

theorem contDiff_gzChiS (t : ℝ) : ContDiff ℝ ∞ (gzChiS t) :=
  contDiff_const.sub (((contDiff_excisionSin 3).comp (contDiff_id.neg.sub contDiff_const)).pow 2)

theorem gzChiS_of_ge {s : ℝ} (hs : -3 - τ ≤ s) : gzChiS τ s = 1 := by
  rw [gzChiS, excisionSin_of_le (ρ := 3) (by linarith)]
  ring

theorem gzSigmaIn_eq {w : ℂ} (hw : w ∈ d.surface) : gzSigmaIn R w = gzSinIn (Γ₁ w).1 := by
  change capCutoffOf R (gzRho n) (firstInput hn) w = _
  rw [capCutoffOf_of_mem _ hw, endDepth_firstInput_eq]
  rfl

theorem gz_surface_subset_pair : d.surface ⊆ gzSurface d hn := fun _ hw ↦
  (mem_pairSurface_iff (hn := hn)).2 ⟨(mem_surface_iff'.1 hw).1, (mem_surface_iff'.1 hw).2 0,
    (mem_surface_iff'.1 hw).2 _⟩

theorem gzSigmaOut_eq {w : ℂ} (hw : w ∈ d.surface) : gzSigmaOut R w = gzSinOut τ (Γ₁ w).1 := by
  change capCutoffOf R (gzRho n) 0 w = _
  rw [capCutoffOf_of_mem _ hw, endDepth_zero_eq R (gz_surface_subset_pair hw)]
  rfl

theorem gzChi_eq {w : ℂ} (hw : w ∈ Floer.openDisc) : gzChi R w = gzChiS τ (Γ₁ w).1 := by
  have hwS := openDisc_subset_surface' (d := d) hw
  rw [gzChi_of_mem R (DiscBoundaryExpansion.openDisc_subset_surface _ hw),
    capCutoffOf_of_mem _ hwS, endDepth_zero_eq R (openDisc_subset_pairSurface hw)]
  rfl

theorem gzSigmaIn_germ {w : ℂ} (hw : w ∈ Floer.openDisc) :
    gzSigmaIn R =ᶠ[𝓝 w] fun y ↦ gzSinIn (Γ₁ y).1 := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  exact gzSigmaIn_eq R (openDisc_subset_surface' hy)

theorem gzSigmaOut_germ {w : ℂ} (hw : w ∈ Floer.openDisc) :
    gzSigmaOut R =ᶠ[𝓝 w] fun y ↦ gzSinOut τ (Γ₁ y).1 := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  exact gzSigmaOut_eq R (openDisc_subset_surface' hy)

theorem gzChi_germ {w : ℂ} (hw : w ∈ Floer.openDisc) : gzChi R =ᶠ[𝓝 w] fun y ↦ gzChiS τ (Γ₁ y).1 := by
  filter_upwards [isOpen_ball.mem_nhds hw] with y hy
  exact gzChi_eq R hy

end Geometry

end JainFirst.Unconditional.Polygon.Caps.Degree
