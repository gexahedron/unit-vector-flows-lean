module

public import JainFirst.Unconditional.Polygon.Torus.DartRotations

/-!
# Dart families of solutions and the frame identities (gate2-torus2, packages G3, G4)

Let `u` be a strip of a height pair, `ua` its ambient reading and `d` a dart. Three families of
ambient maps solve the ambient Floer equation (G1) near every point of the open strip, and their
derivative directions are therefore annihilated by the ambient linearization
(`ambientLinearization_eq_zero_of_family`):

* `ι_d ∂ₛua_d` (`dartSField`): translate only the `d`-th factor in `s`;
* `ι_d (∂ₜua_d − X_d ua_d)` (`dartTField`): translate the `d`-th factor in `t` and rotate it back by
  the height flow;
* `ι_d R_t e` (`dartCField`) for every vector `e`, where the `d`-th factor is a height-flow line
  `R_t x₀`: move the starting point of the flow line.

`ambientResidual_eq_zero_of_components` is the integrated form of the structure of `J₀` used for
all three (block form, rotation equivariance, time independence).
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
local notation "Iₛ" => sphereProductModel D

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)

private theorem closedStrip_mem_nhds₃ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

private theorem openStrip_isOpen : IsOpen (openStrip : Set Point) :=
  isOpen_Ioo.preimage continuous_snd

theorem contDiffOn_stripAmbient :
    ContDiffOn ℝ ∞ (stripAmbient u.map) closedStrip :=
  ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn

theorem contDiffAt_stripAmbient {z : Point} (hz : z ∈ openStrip) :
    ContDiffAt ℝ ∞ (stripAmbient u.map) z :=
  (contDiffOn_stripAmbient G φ u z (Ioo_subset_Icc_self hz)).contDiffAt (closedStrip_mem_nhds₃ hz)

theorem hasFDerivAt_stripAmbient {z : Point} (hz : z ∈ openStrip) :
    HasFDerivAt (stripAmbient u.map) (fderiv ℝ (stripAmbient u.map) z) z :=
  ((contDiffAt_stripAmbient G φ u hz).differentiableAt (by simp)).hasFDerivAt

theorem hasFDerivAt_stripAmbient_shift {z c : Point} (hz : z + c ∈ openStrip) :
    HasFDerivAt (fun q ↦ stripAmbient u.map (q + c)) (fderiv ℝ (stripAmbient u.map) (z + c)) z := by
  have h := (hasFDerivAt_stripAmbient G φ u hz).comp z ((hasFDerivAt_id z).add_const c)
  simpa using h

/-! ### Componentwise solutions -/

/-- **Componentwise solutions.** -/
theorem ambientResidual_eq_zero_of_components {w : Point → Ambient} {z : Point}
    (hwz : w z ∈ sphereProductAmbientOpen D)
    (h : ∀ e : D, (fderiv ℝ w z (1, 0) e = 0 ∧ fderiv ℝ w z (0, 1) e = heightX G φ X Y (w z) e) ∨
      ∃ p ∈ openStrip, ∃ θ : D → ℝ,
        w z e = dartRot G φ X Y θ (stripAmbient u.map p) e ∧
        fderiv ℝ w z (1, 0) e = dartRot G φ X Y θ (fderiv ℝ (stripAmbient u.map) p (1, 0)) e ∧
        fderiv ℝ w z (0, 1) e = dartRot G φ X Y θ (fderiv ℝ (stripAmbient u.map) p (0, 1)) e) :
    ambientResidual (heightJ G φ X Y) (heightX G φ X Y) w z = 0 := by
  funext e
  unfold ambientResidual
  rw [Pi.add_apply, Pi.zero_apply]
  rcases h e with ⟨hs, ht⟩ | ⟨p, hp, θ, hv, hs, ht⟩
  · rw [hs, zero_add, heightJ_residual_component G φ X Y hwz hwz e rfl _ (heightX G φ X Y (w z)) ht,
      sub_self, map_zero, Pi.zero_apply]
  · let ρ := dartRot G φ X Y θ
    let ua := stripAmbient u.map
    have hua := stripAmbient_mem u.map p
    have hy' : ρ (ua p) ∈ sphereProductAmbientOpen D := ambientRotation_mem hua _
    have hc := heightJ_residual_component G φ X Y hwz hy' e hv (fderiv ℝ w z (0, 1))
      (ρ (fderiv ℝ ua p (0, 1))) ht
    have hX : heightX G φ X Y (ρ (ua p)) = ρ (heightX G φ X Y (ua p)) := heightX_dartRot G φ X Y θ _
    have hJ : heightJ G φ X Y (ρ (ua p)) (ρ (fderiv ℝ ua p (0, 1) - heightX G φ X Y (ua p))) =
        ρ (heightJ G φ X Y (ua p) (fderiv ℝ ua p (0, 1) - heightX G φ X Y (ua p))) :=
      roundSpatialAmbientStructure_height_rotation G φ X Y 0 _ hua _
    rw [hc, hX, ← map_sub, hJ, hs]
    have h0 := heightAmbientResidual_eq_zero G φ X Y u hp
    unfold ambientResidual at h0
    rw [← Pi.add_apply, ← map_add]
    change ρ (fderiv ℝ ua p (1, 0) + heightJ G φ X Y (ua p) (fderiv ℝ ua p (0, 1) -
      heightX G φ X Y (ua p))) e = 0
    rw [h0, map_zero, Pi.zero_apply]

/-! ### The dart projection -/

/-- Keep only the `d`-th component. -/
@[expose] def dartProj (d : D) : Ambient →L[ℝ] Ambient := by
  classical
  exact (ContinuousLinearMap.single ℝ (fun _ : D ↦ Vec3) d).comp (ContinuousLinearMap.proj d)

omit [Fintype E] in
theorem dartProj_self (d : D) (y : Ambient) : dartProj d y d = y d := by
  classical
  simp [dartProj]

omit [Fintype E] in
theorem dartProj_ne {d e : D} (h : e ≠ d) (y : Ambient) : dartProj d y e = 0 := by
  classical
  simp [dartProj, Pi.single_eq_of_ne h]

omit [Fintype E] in
theorem dartProj_eq_single (d : D) (y : Ambient) [DecidableEq D] :
    dartProj d y = Pi.single d (y d) := by
  funext e
  by_cases h : e = d
  · subst h
    rw [dartProj_self, Pi.single_eq_same]
  · rw [dartProj_ne h, Pi.single_eq_of_ne h]

/-! ### Calculus helpers -/

private theorem mem_openStrip_add {z : Point} (hz : z ∈ openStrip) (r : ℝ) :
    z + (r, 0) ∈ openStrip := by
  simpa [openStrip] using hz

private theorem add_zero_zero (q : Point) : q + ((0 : ℝ), (0 : ℝ)) = q := by
  ext <;> simp

private theorem eventually_mem_openStrip_add_t {z : Point} (hz : z ∈ openStrip) :
    ∀ᶠ r : ℝ in 𝓝 0, z + (0, r) ∈ openStrip := by
  have hc : Continuous (fun r : ℝ ↦ z + (0, r)) := continuous_const.add
    (continuous_const.prodMk continuous_id)
  have h0 : openStrip ∈ 𝓝 ((fun r : ℝ ↦ z + (0, r)) 0) := by
    rw [show (fun r : ℝ ↦ z + (0, r)) 0 = z from add_zero_zero z]
    exact openStrip_isOpen.mem_nhds hz
  exact hc.continuousAt.preimage_mem_nhds h0

omit [Fintype E] in
private theorem hasDerivAt_eval_one {f : ℝ → Ambient} {f' : Ambient} (h : HasDerivAt f f' 0) :
    fderiv ℝ f 0 1 = f' := by
  rw [h.hasFDerivAt.fderiv]
  simp

/-- The derivative of a dartwise rotation along a path. -/
theorem hasDerivAt_dartRot_path (X Y : Option V2.Label) (c : D → ℝ) {y : ℝ → Ambient} {y' : Ambient}
    (hy : HasDerivAt y y' 0) :
    HasDerivAt (fun r ↦ dartRot G φ X Y (r • c) (y r))
      ((fun e ↦ c e • heightX G φ X Y (y 0) e) + y') 0 := by
  let F : (D → ℝ) × Ambient → Ambient := fun p ↦ dartRot G φ X Y p.1 p.2
  have hF : HasFDerivAt F (fderiv ℝ F (0, y 0)) (0, y 0) :=
    ((contDiff_dartRot G φ X Y).differentiable (by simp) _).hasFDerivAt
  have hγ : HasDerivAt (fun r : ℝ ↦ (r • c, y r)) (c, y') 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r • c) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
    exact h1.prodMk hy
  have hmain := hF.comp_hasDerivAt_of_eq 0 hγ (by simp)
  -- the two partial derivatives
  have hθ : fderiv ℝ F (0, y 0) (c, 0) = fun e ↦ c e • heightX G φ X Y (y 0) e := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t • c, y 0)) (c, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).prodMk (hasDerivAt_const (0 : ℝ) (y 0))
    have hA := hF.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have hB := hasDerivAt_dartRot G φ X Y 0 c (y 0) 0
    simp only [zero_add, zero_smul, dartRot_zero] at hB
    exact hA.unique hB
  have hyv : fderiv ℝ F (0, y 0) (0, y') = y' := by
    have h1 : HasDerivAt (fun t : ℝ ↦ ((0 : D → ℝ), y 0 + t • y')) (0, y') 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (0 : D → ℝ)).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const y').const_add (y 0))
    have hA := hF.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have hB : HasDerivAt (fun t : ℝ ↦ F ((0 : D → ℝ), y 0 + t • y')) y' 0 := by
      have he : (fun t : ℝ ↦ F ((0 : D → ℝ), y 0 + t • y')) = fun t ↦ y 0 + t • y' := by
        funext t
        exact dartRot_zero G φ X Y _
      rw [he]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y').const_add (y 0)
    exact hA.unique hB
  have hsplit : fderiv ℝ F (0, y 0) (c, y') =
      fderiv ℝ F (0, y 0) (c, 0) + fderiv ℝ F (0, y 0) (0, y') := by
    rw [← map_add]
    simp
  rw [hsplit, hθ, hyv] at hmain
  exact hmain

/-! ### The three families -/

/-- The `s`-translate of one dart factor. -/
theorem dartSField_linearization (d : D) {z : Point} (hz : z ∈ openStrip) :
    ambientLinearization (heightJ G φ X Y) (heightX G φ X Y) (stripAmbient u.map)
      (fun q ↦ dartProj d (fderiv ℝ (stripAmbient u.map) q (1, 0))) z = 0 := by
  classical
  set ua := stripAmbient u.map with hua
  let w : Point × ℝ → Ambient := fun p ↦ ua p.1 + dartProj d (ua (p.1 + (p.2, 0)) - ua p.1)
  have hw0 : ∀ q, w (q, 0) = ua q := by
    intro q
    simp [w, add_zero_zero]
  have hw : ContDiffAt ℝ 2 w (z, 0) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ ua p.1) (z, 0) :=
      ContDiffAt.comp (g := stripAmbient u.map) (f := Prod.fst) (z, 0)
        (contDiffAt_stripAmbient G φ u hz) contDiffAt_fst
    have hin : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ p.1 + (p.2, 0)) (z, 0) := by fun_prop
    have h2 : ContDiffAt ℝ ∞ (fun p : Point × ℝ ↦ ua (p.1 + (p.2, 0))) (z, 0) := by
      have hz' : ContDiffAt ℝ ∞ ua ((z, (0 : ℝ)).1 + ((z, (0 : ℝ)).2, 0)) := by
        rw [add_zero_zero]
        exact contDiffAt_stripAmbient G φ u hz
      exact ContDiffAt.comp (g := stripAmbient u.map) (z, 0) hz' hin
    exact (h1.add ((dartProj d).contDiff.contDiffAt.comp (z, 0) (h2.sub h1))).of_le (by simp)
  have hJ : DifferentiableAt ℝ (heightJ G φ X Y) (w (z, 0)) := by
    rw [hw0]
    exact differentiableAt_heightJ G φ X Y (stripAmbient_mem _ _)
  have hres : ∀ᶠ r in 𝓝 (0 : ℝ), ambientResidual (heightJ G φ X Y) (heightX G φ X Y)
      (fun q ↦ w (q, r)) z = 0 := by
    refine Eventually.of_forall fun r ↦ ?_
    have hzr := mem_openStrip_add hz r
    have hD : HasFDerivAt (fun q ↦ w (q, r)) (fderiv ℝ ua z + (dartProj d).comp
        (fderiv ℝ ua (z + (r, 0)) - fderiv ℝ ua z)) z :=
      (hasFDerivAt_stripAmbient G φ u hz).add ((dartProj d).hasFDerivAt.comp z
        ((hasFDerivAt_stripAmbient_shift G φ u hzr).sub (hasFDerivAt_stripAmbient G φ u hz)))
    have hval (e : D) : w (z, r) e = if e = d then ua (z + (r, 0)) d else ua z e := by
      split_ifs with he
      · subst he
        simp [w, dartProj_self]
      · simp [w, dartProj_ne he]
    have hder (a : Point) (e : D) : fderiv ℝ (fun q ↦ w (q, r)) z a e =
        if e = d then fderiv ℝ ua (z + (r, 0)) a d else fderiv ℝ ua z a e := by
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
      · exact (mem_sphereProductAmbientOpen.1 (stripAmbient_mem u.map _)) d
      · exact (mem_sphereProductAmbientOpen.1 (stripAmbient_mem u.map _)) e
    apply ambientResidual_eq_zero_of_components G φ u hmem
    intro e
    right
    by_cases he : e = d
    · subst he
      refine ⟨z + (r, 0), hzr, 0, ?_, ?_, ?_⟩ <;> simp [hval, hder, dartRot_zero, hua]
    · refine ⟨z, hz, 0, ?_, ?_, ?_⟩ <;> simp [hval, hder, he, dartRot_zero, hua]
  have hfam := ambientLinearization_eq_zero_of_family hw hJ hres
  have hu : (fun q ↦ w (q, 0)) =ᶠ[𝓝 z] ua := Eventually.of_forall hw0
  have hW : (fun q ↦ fderiv ℝ (fun r ↦ w (q, r)) 0 1) =ᶠ[𝓝 z]
      (fun q ↦ dartProj d (fderiv ℝ ua q (1, 0))) := by
    filter_upwards [openStrip_isOpen.mem_nhds hz] with q hq
    apply hasDerivAt_eval_one
    have hline : HasDerivAt (fun r : ℝ ↦ q + (r, 0)) (1, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).const_add q
    have hc := (hasFDerivAt_stripAmbient G φ u hq).comp_hasDerivAt_of_eq 0 hline (by simp)
    have h := ((dartProj d).hasFDerivAt.comp_hasDerivAt 0 (hc.sub_const (ua q))).const_add (ua q)
    simpa [w] using h
  rw [ambientLinearization_congr hu hW] at hfam
  exact hfam

end JainFirst.Unconditional.Polygon.Torus
