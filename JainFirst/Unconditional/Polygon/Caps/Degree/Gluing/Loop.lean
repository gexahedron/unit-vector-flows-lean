module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Setup
public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface
public import JainFirst.Unconditional.Polygon.Caps.Excision.PolygonPlaneFrames
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface

/-!
# The glued loop of GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9): the boundary condition of the
glued closed-disc problem of a strip body capped by the input cap of `i₁` and the output cap is the loop
`z ↦ A (gzPlanes … z)` of totally real planes of `ℂʳ` (`gzPlanes` the frozen family of `Degree/Interface.lean`,
`A : (V, J) ≃ ℂʳ` a constant complex frame), the boundary condition of the closed-disc operator of McDuff–Salamon,
*J-holomorphic curves*, 2nd ed., Theorem C.1.10.

* `zPlanes_of_le`, `zPlanes_of_ge`: the strip body is the constant pair beyond `s = ±1`;
* `gzPlanes_eq_Z`, `gzPlanes_eq_input`, `gzPlanes_eq_output`: on the circle the family is the body planes for
  `s ≤ L`, `−s − τ ≤ L'`, the input cap planes for `1 ≤ s`, the output cap planes for `1 ≤ −s − τ`;
* `gzFamily … A z := (gzPlanes … z).map A`, `gzFamily_isMaximalTotallyReal`, `gzFamily_hasLocalSmoothBases`;
* `gzLoop … hmax hsm := circleLoop (gzFamily …) hmax hsm`, `circlePlanes_gzLoop` (for any proofs), `gzLoop_smooth`.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Caps JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.DiscSobolev
open AffineEndRadiiCaps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
  (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ Λ₀')
  (σ₁ : CapPath Ω J Λ₁ Λ₁') {L L' : ℝ}

local notation "Spair" => gzSurface d hn
local notation "Γ₁" => R.chartCoordinate (AffineEndRadiiCaps.firstInput hn)

/-! ### The strip body planes -/

theorem zPlanes_of_le {s : ℝ} (hs : s ≤ -1) (b : Bool) :
    zPlanes σ₀ σ₁ b s = if b then Λ₁ else Λ₀ := by
  cases b
  · exact σ₀.plane_of_le s hs
  · exact σ₁.plane_of_le s hs

theorem zPlanes_of_ge {s : ℝ} (hs : 1 ≤ s) (b : Bool) :
    zPlanes σ₀ σ₁ b s = if b then Λ₁' else Λ₀' := by
  cases b
  · exact σ₀.plane_of_ge s hs
  · exact σ₁.plane_of_ge s hs

theorem zPlanes_isLagrangian (b : Bool) (s : ℝ) : Ω.IsLagrangian (zPlanes σ₀ σ₁ b s) := by
  cases b
  · exact σ₀.plane_isLagrangian s
  · exact σ₁.plane_isLagrangian s

/-! ### The branches of the glued family -/

theorem gzPlanes_puncture_firstInput :
    gzPlanes R γi γo σ₀ σ₁ L L' (d.puncture (firstInput hn)) =
      inputCapPlanes R γi (firstInput hn) L 0 (d.puncture (firstInput hn)) := by
  simp [gzPlanes]

theorem gzPlanes_puncture_zero :
    gzPlanes R γi γo σ₀ σ₁ L L' (d.puncture 0) = outputCapPlanes R γo L' 0 (d.puncture 0) := by
  have h := puncture_zero_ne_firstInput (d := d) (hn := hn)
  simp [gzPlanes, h]

theorem gzPlanes_of_ge {z : ℂ} (hz : z ∈ Spair) (h : 2 ≤ (Γ₁ z).1) :
    gzPlanes R γi γo σ₀ σ₁ L L' z = inputCapPlanes R γi (firstInput hn) L 0 z := by
  obtain ⟨-, h0, h1⟩ := (mem_pairSurface_iff (hn := hn)).1 hz
  simp [gzPlanes, h0, h1, h]

theorem gzPlanes_of_le {z : ℂ} (hz : z ∈ Spair) (h : (Γ₁ z).1 ≤ -2) :
    gzPlanes R γi γo σ₀ σ₁ L L' z = outputCapPlanes R γo L' 0 z := by
  obtain ⟨-, h0, h1⟩ := (mem_pairSurface_iff (hn := hn)).1 hz
  have h2 : ¬ 2 ≤ (Γ₁ z).1 := by linarith
  simp [gzPlanes, h0, h1, h2, h]

theorem gzPlanes_of_mid {z : ℂ} (hz : z ∈ Spair) (h1' : (Γ₁ z).1 < 2) (h2' : -2 < (Γ₁ z).1) :
    gzPlanes R γi γo σ₀ σ₁ L L' z = zPlanes σ₀ σ₁ (gzSide R z) (Γ₁ z).1 := by
  obtain ⟨-, h0, h1⟩ := (mem_pairSurface_iff (hn := hn)).1 hz
  simp [gzPlanes, h0, h1, not_le.2 h1', not_le.2 h2', gzSide]

/-- Every value of the family is a cap plane or a body plane. -/
theorem gzPlanes_cases (z : ℂ) :
    gzPlanes R γi γo σ₀ σ₁ L L' z = inputCapPlanes R γi (firstInput hn) L 0 z ∨
      gzPlanes R γi γo σ₀ σ₁ L L' z = outputCapPlanes R γo L' 0 z ∨
        gzPlanes R γi γo σ₀ σ₁ L L' z = zPlanes σ₀ σ₁ (gzSide R z) (Γ₁ z).1 := by
  unfold gzPlanes
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ### The descriptions on the circle -/

/-- **The body description**: at a circle point with `s ≤ L` and `−s − τ ≤ L'` the family is the body plane. -/
theorem gzPlanes_eq_Z {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1) (hs : (Γ₁ z).1 ≤ L)
    (hs' : R.endDepth 0 z ≤ L') :
    gzPlanes R γi γo σ₀ σ₁ L L' z = zPlanes σ₀ σ₁ (gzSide R z) (Γ₁ z).1 := by
  by_cases h2 : 2 ≤ (Γ₁ z).1
  · rw [gzPlanes_of_ge R γi γo σ₀ σ₁ hz h2, inputCapPlanes_circle R γi hz hb hs,
      zPlanes_of_ge σ₀ σ₁ (by linarith)]
  · by_cases h3 : (Γ₁ z).1 ≤ -2
    · rw [gzPlanes_of_le R γi γo σ₀ σ₁ hz h3, outputCapPlanes_circle R γo hz hb hs',
        zPlanes_of_le σ₀ σ₁ (by linarith)]
    · exact gzPlanes_of_mid R γi γo σ₀ σ₁ hz (not_le.1 h2) (not_le.1 h3)

/-- **The input cap description** on the circle where `1 ≤ s` (for `2 ≤ L`). -/
theorem gzPlanes_eq_input (hL : 2 ≤ L) {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1)
    (hs : 1 ≤ (Γ₁ z).1) :
    gzPlanes R γi γo σ₀ σ₁ L L' z = inputCapPlanes R γi (firstInput hn) L 0 z := by
  by_cases h2 : 2 ≤ (Γ₁ z).1
  · exact gzPlanes_of_ge R γi γo σ₀ σ₁ hz h2
  · rw [gzPlanes_of_mid R γi γo σ₀ σ₁ hz (not_le.1 h2) (by linarith), zPlanes_of_ge σ₀ σ₁ hs,
      inputCapPlanes_circle R γi hz hb (by linarith)]

/-- **The output cap description** on the circle where `1 ≤ −s − τ` (for `2 ≤ L'`). -/
theorem gzPlanes_eq_output (hL' : 2 ≤ L') {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1)
    (hs : 1 ≤ R.endDepth 0 z) :
    gzPlanes R γi γo σ₀ σ₁ L L' z = outputCapPlanes R γo L' 0 z := by
  have hτ := gzShift_pos R
  have hs₀ := hs
  rw [endDepth_zero_eq R hz] at hs
  by_cases h3 : (Γ₁ z).1 ≤ -2
  · exact gzPlanes_of_le R γi γo σ₀ σ₁ hz h3
  · rw [gzPlanes_of_mid R γi γo σ₀ σ₁ hz (by linarith) (not_le.1 h3), zPlanes_of_le σ₀ σ₁ (by linarith),
      outputCapPlanes_circle R γo hz hb (by rw [endDepth_zero_eq R hz]; linarith)]

/-! ### The loop in `ℂʳ` -/

variable {rk : ℕ} (A : V ≃L[ℝ] (Fin rk → ℂ))

/-- **The glued family on the circle**: `z ↦ A (gzPlanes … z)`. -/
@[expose] def gzFamily (L L' : ℝ) (z : Circle) : Submodule ℝ (Fin rk → ℂ) :=
  (gzPlanes R γi γo σ₀ σ₁ L L' z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ))

variable [FiniteDimensional ℝ V]

/-- **The glued family is maximal totally real** at every circle point. -/
theorem gzFamily_isMaximalTotallyReal (hJ : Ω.Compatible J) (hdim : Module.finrank ℝ V = 2 * rk)
    (hA : ∀ v, A (capJ J v) = Complex.I • A v) (z : Circle) :
    IsMaximalTotallyReal (imagUnit rk) (gzFamily R γi γo σ₀ σ₁ A L L' z) := by
  have hmap : ∀ {Lp : Submodule ℝ V}, Ω.IsLagrangian Lp →
      IsMaximalTotallyReal (imagUnit rk) (Lp.map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ))) :=
    fun hLp ↦ isMaximalTotallyReal_map_of_complex (capJ J) (hLp.isMaximalTotallyReal_of_compatible hJ)
      hdim A.injective hA
  unfold gzFamily
  rcases gzPlanes_cases R γi γo σ₀ σ₁ (L := L) (L' := L') (z : ℂ) with h | h | h <;> rw [h] <;>
    apply hmap
  · exact γi.plane_isLagrangian _
  · exact γo.plane_isLagrangian _
  · exact zPlanes_isLagrangian σ₀ σ₁ _ _

omit [FiniteDimensional ℝ V] in
/-- Bases of a plane transported by an invertible frame and `A`. -/
theorem frame_basis {Λs : Submodule ℝ V} (e : Module.Basis (Fin rk) ℝ Λs)
    {fr fri : V →L[ℝ] V} (hinv : ∀ v, fri (fr v) = v) :
    LinearIndependent ℝ (fun j ↦ A (fr (e j : V))) ∧
      Submodule.span ℝ (Set.range fun j ↦ A (fr (e j : V))) =
        (Λs.map (fr : V →ₗ[ℝ] V)).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)) := by
  have hfr : Injective fr := fun v w h ↦ by rw [← hinv v, ← hinv w, h]
  have hG : Injective ((A : V →L[ℝ] (Fin rk → ℂ)) ∘L fr) := A.injective.comp hfr
  obtain ⟨h1, h2⟩ := linearIndependent_frame_basis e hG
  have h3 : (fun j ↦ A (fr (e j : V))) = fun j ↦ ((A : V →L[ℝ] (Fin rk → ℂ)) ∘L fr) (e j : V) := rfl
  refine ⟨h3 ▸ h1, ?_⟩
  rw [h3, h2, ← Submodule.map_comp]
  rfl

/-- The real dimension of a Lagrangian plane is `rk`. -/
theorem finrank_lagrangian {Ω' : SymplecticForm V} {J' : AlmostComplexStructure V} (hJ : Ω'.Compatible J')
    {Lp : Submodule ℝ V} (hLp : Ω'.IsLagrangian Lp) (hdim : Module.finrank ℝ V = 2 * rk) :
    Module.finrank ℝ Lp = rk := by
  have hJinj : Injective (J'.toLinearMap : V →ₗ[ℝ] V) := by
    intro v w h
    have h2 := congrArg J'.toLinearMap h
    simpa [AlmostComplexStructure.apply_apply] using h2
  have h := finrank_of_isMaximalTotallyReal hJinj (hLp.isMaximalTotallyReal_of_compatible hJ)
  omega

/-- **Bases along a cap path through a smooth parameter** `x : ℂ → ℝ`. -/
theorem capPath_localBasis {Ω' : SymplecticForm V} {J' : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
    (hJ' : Ω'.Compatible J') (hdim : Module.finrank ℝ V = 2 * rk) (γ : CapPath Ω' J' Λs Λe)
    (x : ℂ → ℝ) :
    ∃ b : ℂ → Fin rk → Fin rk → ℂ,
      (∀ w, ContDiffAt ℝ ∞ x w → ContDiffAt ℝ ∞ b w) ∧
      ∀ w, LinearIndependent ℝ (b w) ∧ Submodule.span ℝ (Set.range (b w)) =
        (γ.plane (x w)).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)) := by
  have hΛs : Ω'.IsLagrangian Λs := by
    have h := γ.plane_isLagrangian (-1)
    rwa [γ.plane_of_le _ le_rfl] at h
  let e := Module.finBasisOfFinrankEq ℝ Λs (finrank_lagrangian hJ' hΛs hdim)
  refine ⟨fun w j ↦ A (γ.frame (x w) (e j : V)), fun w hx ↦ ?_, fun w ↦ ?_⟩
  · refine contDiffAt_pi.2 fun j ↦ ?_
    exact A.contDiff.contDiffAt.comp w
      ((γ.smooth.contDiffAt.comp w hx).clm_apply contDiffAt_const)
  · exact frame_basis A e (fun v ↦ γ.inv_frame (x w) v)

/-- **Local smooth bases of the glued family.** -/
theorem gzFamily_hasLocalSmoothBases (hJ : Ω.Compatible J) (hL : 2 ≤ L) (hL' : 2 ≤ L')
    (hdim : Module.finrank ℝ V = 2 * rk) :
    HasLocalSmoothBases (gzFamily R γi γo σ₀ σ₁ A L L') := by
  apply hasLocalSmoothBases_of_sphere
  intro w₀
  obtain ⟨bo, hbo, hbasiso⟩ := capPath_localBasis A hJ hdim γo (outputCapCoordinate R L')
  obtain ⟨bi, hbi, hbasisi⟩ := capPath_localBasis A hJ hdim γi (inputCapCoordinate R (firstInput hn) L)
  have hbo' : ∀ y ∈ (outputCapDomain d hn).surface, ContDiffAt ℝ ∞ bo y := fun y hy ↦
    hbo y (outputCapCoordinate_contDiffAt R L' hy)
  have hbi' : ∀ y ∈ (inputCapDomain d).surface, ContDiffAt ℝ ∞ bi y := fun y hy ↦
    hbi y (inputCapCoordinate_contDiffAt R (firstInput hn) L hy)
  have hcircle : ∀ w : Circle, ‖(w : ℂ)‖ = 1 := fun w ↦ by simp
  have hmemS : ∀ w : Circle, (w : ℂ) ≠ d.puncture 0 → (w : ℂ) ≠ d.puncture (firstInput hn) →
      (w : ℂ) ∈ Spair := fun w h0 h1 ↦
    (mem_pairSurface_iff (hn := hn)).2 ⟨sphere_subset_closedBall w.2, h0, h1⟩
  by_cases hw0 : (w₀ : ℂ) = d.puncture 0
  · -- near `ζ₀`: the output cap description
    obtain ⟨V₁, hV₁, h0V₁, hdep⟩ := exists_nhds_puncture_depth R 0 1
    let V₂ : Set ℂ := (d.puncture '' {j | j ≠ 0})ᶜ
    have hV₂ : IsOpen V₂ := ((Set.toFinite _).image _).isClosed.isOpen_compl
    have h0V₂ : d.puncture 0 ∈ V₂ := by
      rintro ⟨j, hj, hj0⟩
      exact hj (Floer.V4.polygonDomain_puncture_injective _ hj0)
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, hw0 ▸ ⟨h0V₁, h0V₂⟩, bo, ?_, fun w hw ↦ ?_⟩
    · intro y hy
      refine (hbo' y ?_).contDiffWithinAt
      rw [outputCapDomain, mem_capDomain_surface]
      exact ⟨sphere_subset_closedBall hy.1, fun e ↦ hy.2.2 ⟨firstInput hn, firstInput_ne_zero, e.symm⟩⟩
    · refine ⟨(hbasiso w).1, ?_⟩
      rw [(hbasiso w).2]
      unfold gzFamily
      congr 1
      by_cases hwz : (w : ℂ) = d.puncture 0
      · rw [hwz, gzPlanes_puncture_zero]
        rfl
      · have hwS : (w : ℂ) ∈ d.surface := by
          refine ⟨sphere_subset_closedBall w.2, ?_⟩
          rintro ⟨j, hj⟩
          by_cases hj0 : j = 0
          · exact hwz (hj0 ▸ hj.symm)
          · exact hw.2 ⟨j, hj0, hj⟩
        have h1 : (w : ℂ) ≠ d.puncture (firstInput hn) := fun e ↦ hwS.2 ⟨_, e.symm⟩
        exact (gzPlanes_eq_output R γi γo σ₀ σ₁ hL' (hmemS w hwz h1) (hcircle w)
          (hdep w ⟨hw.1, hwS⟩).le).symm
  by_cases hw1 : (w₀ : ℂ) = d.puncture (firstInput hn)
  · -- near `ζ₁`: the input cap description
    obtain ⟨V₁, hV₁, h1V₁, hdep⟩ := exists_nhds_puncture_depth R (firstInput hn) 1
    let V₂ : Set ℂ := (d.puncture '' {j | j ≠ firstInput hn})ᶜ
    have hV₂ : IsOpen V₂ := ((Set.toFinite _).image _).isClosed.isOpen_compl
    have h1V₂ : d.puncture (firstInput hn) ∈ V₂ := by
      rintro ⟨j, hj, hj1⟩
      exact hj (Floer.V4.polygonDomain_puncture_injective _ hj1)
    refine ⟨V₁ ∩ V₂, hV₁.inter hV₂, hw1 ▸ ⟨h1V₁, h1V₂⟩, bi, ?_, fun w hw ↦ ?_⟩
    · intro y hy
      refine (hbi' y ?_).contDiffWithinAt
      rw [inputCapDomain, mem_capDomain_surface]
      exact ⟨sphere_subset_closedBall hy.1, fun e ↦ hy.2.2 ⟨0, (firstInput_ne_zero (hn := hn)).symm,
        e.symm⟩⟩
    · refine ⟨(hbasisi w).1, ?_⟩
      rw [(hbasisi w).2]
      unfold gzFamily
      congr 1
      by_cases hwz : (w : ℂ) = d.puncture (firstInput hn)
      · rw [hwz, gzPlanes_puncture_firstInput]
        rfl
      · have hwS : (w : ℂ) ∈ d.surface := by
          refine ⟨sphere_subset_closedBall w.2, ?_⟩
          rintro ⟨j, hj⟩
          by_cases hj1 : j = firstInput hn
          · exact hwz (hj1 ▸ hj.symm)
          · exact hw.2 ⟨j, hj1, hj⟩
        have h0 : (w : ℂ) ≠ d.puncture 0 := fun e ↦ hwS.2 ⟨_, e.symm⟩
        have hd := (hdep w ⟨hw.1, hwS⟩).le
        rw [endDepth_firstInput_eq] at hd
        exact (gzPlanes_eq_input R γi γo σ₀ σ₁ hL (hmemS w h0 hwz) (hcircle w) hd).symm
  -- a point of `D̄ \ {ζ₀, ζ₁}`
  have hS₀ : (w₀ : ℂ) ∈ Spair := hmemS w₀ hw0 hw1
  have hΓ : ContinuousAt (Γ₁) w₀ := (contDiffAt_gzCoord R hS₀).continuousAt
  let V₀ : Set ℂ := ({d.puncture 0, d.puncture (firstInput hn)} : Set ℂ)ᶜ
  have hV₀ : IsOpen V₀ := (Set.toFinite _).isClosed.isOpen_compl
  have hw₀V₀ : (w₀ : ℂ) ∈ V₀ := by
    simp only [V₀, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hw0, hw1⟩
  have hmemV : ∀ w : Circle, (w : ℂ) ∈ V₀ → (w : ℂ) ∈ Spair := by
    intro w hw
    simp only [V₀, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw
    exact hmemS w hw.1 hw.2
  have hsphere : ∀ y ∈ sphere (0 : ℂ) 1 ∩ V₀, y ∈ Spair := fun y hy ↦ hmemV ⟨y, hy.1⟩ hy.2
  by_cases hout : 1 < -(Γ₁ (w₀ : ℂ)).1 - gzShift R
  · -- deep in the output end
    have hev : ∀ᶠ y in 𝓝 (w₀ : ℂ), 1 < -(Γ₁ y).1 - gzShift R :=
      (continuous_fst.continuousAt.comp hΓ).neg.sub_const _ |>.eventually (Ioi_mem_nhds hout)
    obtain ⟨V₁, hV₁sub, hV₁, hw₀V₁⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨V₁ ∩ V₀, hV₁.inter hV₀, ⟨hw₀V₁, hw₀V₀⟩, bo, ?_, fun w hw ↦ ?_⟩
    · intro y hy
      exact (hbo' y (pairSurface_subset_outputCap (hsphere y ⟨hy.1, hy.2.2⟩))).contDiffWithinAt
    · have hwS := hmemV w hw.2
      refine ⟨(hbasiso w).1, ?_⟩
      rw [(hbasiso w).2]
      unfold gzFamily
      congr 1
      refine (gzPlanes_eq_output R γi γo σ₀ σ₁ hL' hwS (hcircle w) ?_).symm
      rw [endDepth_zero_eq R hwS]
      exact (hV₁sub hw.1 : _ < _).le
  by_cases hin : 1 < (Γ₁ (w₀ : ℂ)).1
  · -- deep in the input end
    have hev : ∀ᶠ y in 𝓝 (w₀ : ℂ), 1 < (Γ₁ y).1 :=
      (continuous_fst.continuousAt.comp hΓ).eventually (Ioi_mem_nhds hin)
    obtain ⟨V₁, hV₁sub, hV₁, hw₀V₁⟩ := _root_.mem_nhds_iff.1 hev
    refine ⟨V₁ ∩ V₀, hV₁.inter hV₀, ⟨hw₀V₁, hw₀V₀⟩, bi, ?_, fun w hw ↦ ?_⟩
    · intro y hy
      exact (hbi' y (pairSurface_subset_inputCap (hsphere y ⟨hy.1, hy.2.2⟩))).contDiffWithinAt
    · have hwS := hmemV w hw.2
      refine ⟨(hbasisi w).1, ?_⟩
      rw [(hbasisi w).2]
      unfold gzFamily
      congr 1
      exact (gzPlanes_eq_input R γi γo σ₀ σ₁ hL hwS (hcircle w) (hV₁sub hw.1 : _ < _).le).symm
  -- the body description
  push Not at hout hin
  set b₀ := gzSide R (w₀ : ℂ)
  have hσJ : Ω.Compatible J := hJ
  obtain ⟨bz0, hbz0, hbasisz0⟩ := capPath_localBasis A hσJ hdim σ₀ (fun w ↦ (Γ₁ w).1)
  obtain ⟨bz1, hbz1, hbasisz1⟩ := capPath_localBasis A hσJ hdim σ₁ (fun w ↦ (Γ₁ w).1)
  let bzz : ℂ → Fin rk → Fin rk → ℂ := if b₀ then bz1 else bz0
  have ht₀ := gzCoord_circle R hS₀ (hcircle w₀)
  have hev : ∀ᶠ y in 𝓝 (w₀ : ℂ), (Γ₁ y).1 < L ∧ -(Γ₁ y).1 - gzShift R < L' ∧
      |(Γ₁ y).2 - (Γ₁ (w₀ : ℂ)).2| < 1 / 2 := by
    have h1 : (Γ₁ (w₀ : ℂ)).1 < L := by linarith
    have h2 : -(Γ₁ (w₀ : ℂ)).1 - gzShift R < L' := by linarith
    refine ((continuous_fst.continuousAt.comp hΓ).eventually (Iio_mem_nhds h1)).and
      (((continuous_fst.continuousAt.comp hΓ).neg.sub_const _ |>.eventually
        (Iio_mem_nhds h2)).and ?_)
    have hc : ContinuousAt (fun y ↦ |(Γ₁ y).2 - (Γ₁ (w₀ : ℂ)).2|) w₀ :=
      ((continuous_snd.continuousAt.comp hΓ).sub continuousAt_const).abs
    have h0 : |(Γ₁ (w₀ : ℂ)).2 - (Γ₁ (w₀ : ℂ)).2| < 1 / 2 := by simp
    exact hc.eventually (Iio_mem_nhds h0)
  obtain ⟨V₁, hV₁sub, hV₁, hw₀V₁⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨V₁ ∩ V₀, hV₁.inter hV₀, ⟨hw₀V₁, hw₀V₀⟩, bzz, ?_, fun w hw ↦ ?_⟩
  · intro y hy
    have hyd := (contDiffAt_gzCoord R (hsphere y ⟨hy.1, hy.2.2⟩)).fst
    cases hb : b₀
    · simp only [bzz, hb]
      exact (hbz0 y hyd).contDiffWithinAt
    · simp only [bzz, hb]
      exact (hbz1 y hyd).contDiffWithinAt
  · have hwS := hmemV w hw.2
    obtain ⟨hs1, hs2, ht⟩ := hV₁sub hw.1
    have hside : gzSide R (w : ℂ) = b₀ := by
      have htw := gzCoord_circle R hwS (hcircle w)
      have heq : (Γ₁ (w : ℂ)).2 = (Γ₁ (w₀ : ℂ)).2 := by
        rcases htw with h | h <;> rcases ht₀ with h' | h'
        · rw [h, h']
        · rw [h, h'] at ht; norm_num at ht
        · rw [h, h'] at ht; norm_num at ht
        · rw [h, h']
      simp only [gzSide, b₀, heq]
    have hpl : gzPlanes R γi γo σ₀ σ₁ L L' w = zPlanes σ₀ σ₁ b₀ (Γ₁ (w : ℂ)).1 := by
      rw [gzPlanes_eq_Z R γi γo σ₀ σ₁ hwS (hcircle w) hs1.le
        (by rw [endDepth_zero_eq R hwS]; exact hs2.le), hside]
    unfold gzFamily
    rw [hpl]
    cases hb : b₀
    · simp only [bzz, hb]
      exact ⟨(hbasisz0 w).1, (hbasisz0 w).2⟩
    · simp only [bzz, hb]
      exact ⟨(hbasisz1 w).1, (hbasisz1 w).2⟩

omit [FiniteDimensional ℝ V] in
/-- **The glued loop of GZ** (Seidel (11.9); the boundary condition of the closed-disc operator of
McDuff–Salamon Theorem C.1.10). -/
@[expose] def gzLoop
    (hmax : ∀ z, IsMaximalTotallyReal (imagUnit rk) (gzFamily R γi γo σ₀ σ₁ A L L' z))
    (hsm : HasLocalSmoothBases (gzFamily R γi γo σ₀ σ₁ A L L')) : TotallyRealLoop (Fin rk → ℂ) :=
  circleLoop (gzFamily R γi γo σ₀ σ₁ A L L') hmax hsm

omit [FiniteDimensional ℝ V] in
/-- **The loop description**: at every circle point the loop is `A (gzPlanes … z)`. -/
theorem circlePlanes_gzLoop
    (hmax : ∀ z, IsMaximalTotallyReal (imagUnit rk) (gzFamily R γi γo σ₀ σ₁ A L L' z))
    (hsm : HasLocalSmoothBases (gzFamily R γi γo σ₀ σ₁ A L L')) (z : Circle) :
    circlePlanes (gzLoop R γi γo σ₀ σ₁ A hmax hsm) z =
      (gzPlanes R γi γo σ₀ σ₁ L L' z).map ((A : V →L[ℝ] (Fin rk → ℂ)) : V →ₗ[ℝ] (Fin rk → ℂ)) :=
  circlePlanes_circleLoop _ _ z

omit [FiniteDimensional ℝ V] in
/-- **The glued loop is a smooth totally real boundary condition.** -/
theorem gzLoop_smooth
    (hmax : ∀ z, IsMaximalTotallyReal (imagUnit rk) (gzFamily R γi γo σ₀ σ₁ A L L' z))
    (hsm : HasLocalSmoothBases (gzFamily R γi γo σ₀ σ₁ A L L')) :
    IsSmoothTotallyRealBoundary (circlePlanes (gzLoop R γi γo σ₀ σ₁ A hmax hsm)) := by
  have h : circlePlanes (gzLoop R γi γo σ₀ σ₁ A hmax hsm) = gzFamily R γi γo σ₀ σ₁ A L L' :=
    funext fun z ↦ circlePlanes_circleLoop _ _ z
  rw [h]
  exact hsm.isSmoothTotallyRealBoundary hmax

end JainFirst.Unconditional.Polygon.Caps.Degree
