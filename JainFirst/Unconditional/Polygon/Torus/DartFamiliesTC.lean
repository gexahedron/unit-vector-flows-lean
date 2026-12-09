module

public import JainFirst.Unconditional.Polygon.Torus.DartFamilies

/-!
# The twisted time translate and the flow-line families (gate2-torus2, package G4)

* `dartTField_linearization`: `𝓛(ι_d (∂ₜua_d − X_d ua_d)) = 0` (translate the `d`-th factor in `t`
  and rotate it back by the height flow);
* `dartCField_linearization`: if the `d`-th factor is the height-flow line `R_t x₀` near `z`, then
  `𝓛(ι_d R_t e₀) = 0` for every `e₀`.
-/

public noncomputable section

open Filter Function Set TauCeti WithLp
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Ambient" => (D → Vec3)

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)

private theorem openStrip_isOpen' : IsOpen (openStrip : Set Point) :=
  isOpen_Ioo.preimage continuous_snd

private theorem add_zero_zero' (q : Point) : q + ((0 : ℝ), (0 : ℝ)) = q := by
  ext <;> simp

private theorem eventually_mem_openStrip_t {z : Point} (hz : z ∈ openStrip) :
    ∀ᶠ r : ℝ in 𝓝 0, z + (0, r) ∈ openStrip := by
  have hc : Continuous (fun r : ℝ ↦ z + (0, r)) := continuous_const.add
    (continuous_const.prodMk continuous_id)
  have h0 : openStrip ∈ 𝓝 ((fun r : ℝ ↦ z + (0, r)) 0) := by
    rw [show (fun r : ℝ ↦ z + (0, r)) 0 = z from add_zero_zero' z]
    exact openStrip_isOpen'.mem_nhds hz
  exact hc.continuousAt.preimage_mem_nhds h0

omit [Fintype E] in
private theorem fderiv_eval_one {f : ℝ → Ambient} {f' : Ambient} (h : HasDerivAt f f' 0) :
    fderiv ℝ f 0 1 = f' := by
  rw [h.hasFDerivAt.fderiv]
  simp

private theorem dartRot_mem (X Y : Option V2.Label) (θ : D → ℝ) {y : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) : dartRot G φ X Y θ y ∈ sphereProductAmbientOpen D :=
  ambientRotation_mem hy _

/-- **The twisted time translate of one dart factor.** -/
theorem dartTField_linearization (d : D) {z : Point} (hz : z ∈ openStrip) :
    ambientLinearization (heightJ G φ X Y) (heightX G φ X Y) (stripAmbient u.map)
      (fun q ↦ dartProj d (fderiv ℝ (stripAmbient u.map) q (0, 1) -
        heightX G φ X Y (stripAmbient u.map q))) z = 0 := by
  classical
  set ua := stripAmbient u.map with hua
  let c : D → ℝ := -Pi.single d 1
  let w : Point × ℝ → Ambient := fun p ↦
    ua p.1 + dartProj d (dartRot G φ X Y (p.2 • c) (ua (p.1 + (0, p.2))) - ua p.1)
  have hw0 : ∀ q, w (q, 0) = ua q := by
    intro q
    simp [w, add_zero_zero', dartRot_zero]
  have hw : ContDiffAt ℝ 2 w (z, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ ua p.1) (z, 0) :=
      ContDiffAt.comp (g := stripAmbient u.map) (f := Prod.fst) (z, 0)
        (contDiffAt_stripAmbient G φ u hz) contDiffAt_fst
    have hin : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ p.1 + (0, p.2)) (z, 0) := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ ua (p.1 + (0, p.2))) (z, 0) := by
      have hz' : ContDiffAt ℝ ∞ ua ((z, (0 : ℝ)).1 + (0, (z, (0 : ℝ)).2)) := by
        rw [add_zero_zero']
        exact contDiffAt_stripAmbient G φ u hz
      exact ContDiffAt.comp (g := stripAmbient u.map) (z, 0) hz' hin
    have hθ : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ p.2 • c) (z, 0) := by fun_prop
    have h3 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ dartRot G φ X Y (p.2 • c) (ua (p.1 + (0, p.2))))
        (z, 0) :=
      ContDiffAt.comp (g := fun q : (D → ℝ) × Ambient ↦ dartRot G φ X Y q.1 q.2) (z, 0)
        (contDiff_dartRot G φ X Y).contDiffAt (hθ.prodMk h2)
    exact (h1.add ((dartProj d).contDiff.contDiffAt.comp (z, 0) (h3.sub h1))).of_le (by simp)
  have hJ : DifferentiableAt ℝ (heightJ G φ X Y) (w (z, 0)) := by
    rw [hw0]
    exact differentiableAt_heightJ G φ X Y (stripAmbient_mem _ _)
  have hres : ∀ᶠ r in 𝓝 (0 : ℝ), ambientResidual (heightJ G φ X Y) (heightX G φ X Y)
      (fun q ↦ w (q, r)) z = 0 := by
    filter_upwards [eventually_mem_openStrip_t hz] with r hzr
    have hD : HasFDerivAt (fun q ↦ w (q, r)) (fderiv ℝ ua z + (dartProj d).comp
        ((dartRot G φ X Y (r • c)).comp (fderiv ℝ ua (z + (0, r))) - fderiv ℝ ua z)) z :=
      (hasFDerivAt_stripAmbient G φ u hz).add ((dartProj d).hasFDerivAt.comp z
        (((dartRot G φ X Y (r • c)).hasFDerivAt.comp z
          (hasFDerivAt_stripAmbient_shift G φ u hzr)).sub (hasFDerivAt_stripAmbient G φ u hz)))
    have hval (e : D) : w (z, r) e =
        if e = d then dartRot G φ X Y (r • c) (ua (z + (0, r))) d else ua z e := by
      split_ifs with he
      · subst he
        simp [w, dartProj_self]
      · simp [w, dartProj_ne he]
    have hder (a : Point) (e : D) : fderiv ℝ (fun q ↦ w (q, r)) z a e =
        if e = d then dartRot G φ X Y (r • c) (fderiv ℝ ua (z + (0, r)) a) d
        else fderiv ℝ ua z a e := by
      rw [hD.fderiv]
      split_ifs with he
      · subst he
        simp [dartProj_self]
      · simp [dartProj_ne he]
    have hmem : w (z, r) ∈ sphereProductAmbientOpen D := by
      rw [mem_sphereProductAmbientOpen]
      intro e
      rw [hval]
      split_ifs
      · exact (mem_sphereProductAmbientOpen.1
          (dartRot_mem G φ X Y _ (stripAmbient_mem u.map _))) d
      · exact (mem_sphereProductAmbientOpen.1 (stripAmbient_mem u.map _)) e
    apply ambientResidual_eq_zero_of_components G φ u hmem
    intro e
    right
    by_cases he : e = d
    · subst he
      refine ⟨z + (0, r), hzr, r • c, ?_, ?_, ?_⟩ <;> simp [hval, hder, hua]
    · refine ⟨z, hz, 0, ?_, ?_, ?_⟩ <;> simp [hval, hder, he, dartRot_zero, hua]
  have hfam := ambientLinearization_eq_zero_of_family hw hJ hres
  have hu : (fun q ↦ w (q, 0)) =ᶠ[𝓝 z] ua := Eventually.of_forall hw0
  have hW : (fun q ↦ fderiv ℝ (fun r ↦ w (q, r)) 0 1) =ᶠ[𝓝 z]
      (fun q ↦ dartProj d (fderiv ℝ ua q (0, 1) - heightX G φ X Y (ua q))) := by
    filter_upwards [openStrip_isOpen'.mem_nhds hz] with q hq
    apply fderiv_eval_one
    have hline : HasDerivAt (fun r : ℝ ↦ q + (0, r)) (0, 1) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))).const_add q
    have hc := (hasFDerivAt_stripAmbient G φ u hq).comp_hasDerivAt_of_eq 0 hline
      (add_zero_zero' q).symm
    have hrot := hasDerivAt_dartRot_path G φ X Y c hc
    have h := ((dartProj d).hasFDerivAt.comp_hasDerivAt 0 (hrot.sub_const (ua q))).const_add (ua q)
    have hgoal : (dartProj d) ((fun e ↦ c e • heightX G φ X Y (ua (q + (0, 0))) e) +
        fderiv ℝ ua q (0, 1)) = dartProj d (fderiv ℝ ua q (0, 1) - heightX G φ X Y (ua q)) := by
      funext e
      by_cases he : e = d
      · subst he
        simp [dartProj_self, c, add_zero_zero', sub_eq_add_neg, add_comm]
      · simp [dartProj_ne he]
    rw [← hgoal]
    simpa [w] using h
  rw [ambientLinearization_congr hu hW] at hfam
  exact hfam

open scoped Classical in
/-- **The flow-line family of a constant dart factor.** -/
theorem dartCField_linearization (d : D) {z : Point} (hz : z ∈ openStrip) (x₀ e₀ : Ambient)
    (hx₀ : x₀ d ≠ 0)
    (hconst : ∀ᶠ q in 𝓝 z,
      stripAmbient u.map q d = dartRot G φ X Y (q.2 • Pi.single d 1) x₀ d) :
    ambientLinearization (heightJ G φ X Y) (heightX G φ X Y) (stripAmbient u.map)
      (fun q ↦ dartProj d (dartRot G φ X Y (q.2 • Pi.single d 1) e₀)) z = 0 := by
  classical
  set ua := stripAmbient u.map with hua
  let c : D → ℝ := Pi.single d 1
  let w : Point × ℝ → Ambient := fun p ↦
    ua p.1 + dartProj d (dartRot G φ X Y (p.1.2 • c) (x₀ + p.2 • e₀) - ua p.1)
  have hw0 : ∀ q, ua q d = dartRot G φ X Y (q.2 • c) x₀ d → w (q, 0) = ua q := by
    intro q hq
    have h : dartProj d (dartRot G φ X Y (q.2 • c) x₀ - ua q) = 0 := by
      funext e
      by_cases he : e = d
      · subst he
        simp [dartProj_self, hq]
      · simp [dartProj_ne he]
    simp only [w, zero_smul, add_zero]
    rw [h, add_zero]
  have hw : ContDiffAt ℝ 2 w (z, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ ua p.1) (z, 0) :=
      ContDiffAt.comp (g := stripAmbient u.map) (f := Prod.fst) (z, 0)
        (contDiffAt_stripAmbient G φ u hz) contDiffAt_fst
    have hin : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ (p.1.2 • c, x₀ + p.2 • e₀)) (z, 0) := by
      fun_prop
    have h3 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ dartRot G φ X Y (p.1.2 • c) (x₀ + p.2 • e₀))
        (z, 0) :=
      ContDiffAt.comp (g := fun q : (D → ℝ) × Ambient ↦ dartRot G φ X Y q.1 q.2) (z, 0)
        (contDiff_dartRot G φ X Y).contDiffAt hin
    exact (h1.add ((dartProj d).contDiff.contDiffAt.comp (z, 0) (h3.sub h1))).of_le (by simp)
  have hwz : w (z, 0) = ua z := hw0 z hconst.self_of_nhds
  have hJ : DifferentiableAt ℝ (heightJ G φ X Y) (w (z, 0)) := by
    rw [hwz]
    exact differentiableAt_heightJ G φ X Y (stripAmbient_mem _ _)
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, x₀ d + r • e₀ d ≠ 0 := by
    have hc : Continuous (fun r : ℝ ↦ x₀ d + r • e₀ d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hc.continuousAt.eventually_ne (by simpa using hx₀)
  have hres : ∀ᶠ r in 𝓝 (0 : ℝ), ambientResidual (heightJ G φ X Y) (heightX G φ X Y)
      (fun q ↦ w (q, r)) z = 0 := by
    filter_upwards [hnear] with r hr
    let v : Ambient := x₀ + r • e₀
    let gv : Ambient := fun e ↦ c e • heightX G φ X Y (dartRot G φ X Y (z.2 • c) v) e
    have hG : HasFDerivAt (fun q : Point ↦ dartRot G φ X Y (q.2 • c) v)
        (((1 : ℝ →L[ℝ] ℝ).smulRight gv).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
      have h := hasDerivAt_dartRot G φ X Y 0 c v z.2
      simp only [zero_add] at h
      exact h.hasFDerivAt.comp z (hasFDerivAt_snd (p := z))
    have hD : HasFDerivAt (fun q ↦ w (q, r)) (fderiv ℝ ua z + (dartProj d).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight gv - fderiv ℝ ua z)) z :=
      (hasFDerivAt_stripAmbient G φ u hz).add ((dartProj d).hasFDerivAt.comp z
        (hG.sub (hasFDerivAt_stripAmbient G φ u hz)))
    have hval (e : D) : w (z, r) e =
        if e = d then dartRot G φ X Y (z.2 • c) v d else ua z e := by
      split_ifs with he
      · subst he
        simp [w, v, dartProj_self]
      · simp [w, dartProj_ne he]
    have hder (a : Point) (e : D) : fderiv ℝ (fun q ↦ w (q, r)) z a e =
        if e = d then a.2 • gv d else fderiv ℝ ua z a e := by
      rw [hD.fderiv]
      split_ifs with he
      · subst he
        simp [dartProj_self]
      · simp [dartProj_ne he]
    have hmem : w (z, r) ∈ sphereProductAmbientOpen D := by
      rw [mem_sphereProductAmbientOpen]
      intro e
      rw [hval]
      split_ifs with he
      · rw [dartRot_apply]
        change sphereAxisAmbient _ _ (x₀ d + r • e₀ d) ≠ 0
        rw [← rotationIsometry_sphereHeightRotation]
        exact (map_ne_zero_iff _ (rotationIsometry _).injective).mpr hr
      · exact (mem_sphereProductAmbientOpen.1 (stripAmbient_mem u.map _)) e
    apply ambientResidual_eq_zero_of_components G φ u hmem
    intro e
    by_cases he : e = d
    · subst he
      left
      refine ⟨by simp [hder], ?_⟩
      have hv : w (z, r) e = dartRot G φ X Y (z.2 • c) v e := by
        rw [hval]
        simp
      rw [hder, heightX_component G φ X Y e (y' := dartRot G φ X Y (z.2 • c) v) hv]
      simp [gv, c]
    · right
      refine ⟨z, hz, 0, ?_, ?_, ?_⟩ <;> simp [hval, hder, he, dartRot_zero, hua]
  have hfam := ambientLinearization_eq_zero_of_family hw hJ hres
  have hu : (fun q ↦ w (q, 0)) =ᶠ[𝓝 z] ua := by
    filter_upwards [hconst] with q hq
    exact hw0 q hq
  have hW : (fun q ↦ fderiv ℝ (fun r ↦ w (q, r)) 0 1) =ᶠ[𝓝 z]
      (fun q ↦ dartProj d (dartRot G φ X Y (q.2 • c) e₀)) := by
    refine Eventually.of_forall fun q ↦ ?_
    apply fderiv_eval_one
    have hl : HasDerivAt ((dartRot G φ X Y (q.2 • c)) ∘ fun r : ℝ ↦ x₀ + r • e₀)
        (dartRot G φ X Y (q.2 • c) e₀) 0 := by
      have h := (dartRot G φ X Y (q.2 • c)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hasDerivAt_id' (0 : ℝ)).smul_const e₀).const_add x₀)
      simpa only [one_smul] using h
    have h := ((dartProj d).hasFDerivAt.comp_hasDerivAt 0 (hl.sub_const (ua q))).const_add (ua q)
    simpa [w] using h
  rw [ambientLinearization_congr hu hW] at hfam
  exact hfam

end JainFirst.Unconditional.Polygon.Torus
