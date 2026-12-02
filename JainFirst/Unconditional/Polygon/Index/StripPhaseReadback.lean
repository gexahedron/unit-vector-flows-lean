module

public import JainFirst.Unconditional.Polygon.Index.StripPhaseAngles
import all JainFirst.Unconditional.Polygon.Index.StripPhaseAngles
public import JainFirst.DeterminantSquareDisk
import all JainFirst.DeterminantSquareSection
public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.Floer.PolygonClassOrientation
public import JainFirst.Native.StripAnalysis.StripAxisCompactification

/-! Read an actual boundary section by angles of the relative cap frames. -/

public noncomputable section

open Bundle CategoryTheory Complex Filter Function Manifold Set TauCeti
open scoped unitInterval ContDiff ENNReal Manifold Topology ComplexConjugate

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 Floer.UnaryStrip NativeInterface NativeInterface.V2
  NativeInterface.V2.MarkedAffineSplice Native.StripAnalysis Native.Slice.Block
  Caps Caps.Degree Torus AffineEndRadiiCaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option autoImplicit false

/-- Reindex the complex coordinates of the constant principal symbol by the
actual darts. This gives one fixed complex basis on the whole square. -/
def stripComplexReindex (E : Type) [Fintype E] :
    (Dart E → ℂ) ≃L[ℂ] (Fin (Fintype.card (Dart E)) → ℂ) :=
  (LinearEquiv.piCongrLeft' ℂ (fun _ : Dart E ↦ ℂ) (Fintype.equivFin (Dart E))).toContinuousLinearEquiv

/-- The reindexing regarded as an equivalence of real vector spaces. -/
abbrev stripRealReindex (E : Type) [Fintype E] :
    (Dart E → ℂ) ≃L[ℝ] (Fin (Fintype.card (Dart E)) → ℂ) :=
  ((stripComplexReindex E).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv

/-- The identity on complex coordinates preserves the round principal symbol. -/
theorem stripIdentity_intertwines {n : ℕ} (v : Fin n → ℂ) :
    (ContinuousLinearEquiv.refl ℝ (Fin n → ℂ))
      (capJ (AlmostComplexStructure.ofComplexModule (Fin n → ℂ)) v) =
      Complex.I • (ContinuousLinearEquiv.refl ℝ (Fin n → ℂ)) v := by
  change (AlmostComplexStructure.ofComplexModule (Fin n → ℂ)) v = Complex.I • v
  exact AlmostComplexStructure.ofComplexModule_apply v

/-- When a cap plane is transferred to physical coordinates through the
extending complex frame, dividing that frame's determinant square gives the
angle of the cap in its constant principal coordinates. -/
theorem exists_capRayAngle {E : Type} [Fintype E]
    {Ω : SymplecticForm (Fin (Fintype.card (Dart E)) → ℂ)}
    (hΩ : Ω.Compatible (AlmostComplexStructure.ofComplexModule (Fin (Fintype.card (Dart E)) → ℂ)))
    {A B : Submodule ℝ (Fin (Fintype.card (Dart E)) → ℂ)}
    (γ : CapPath Ω (AlmostComplexStructure.ofComplexModule (Fin (Fintype.card (Dart E)) → ℂ)) A B)
    {θ : ℝ → ℝ}
    (hθ : IsCapAngle (ContinuousLinearEquiv.refl ℝ (Fin (Fintype.card (Dart E)) → ℂ)) stripIdentity_intertwines γ θ) :
    ∃ α : ℝ, ∀ (x : ℝ) (R : (Dart E → ℂ) ≃L[ℂ] (Dart E → ℂ))
      {P : Submodule ℝ (Dart E → ℂ)} (hP : IsComplexRealForm P),
      (((γ.plane x).map (stripRealReindex E).symm.toLinearMap).map
        ((R.toLinearEquiv : (Dart E → ℂ) →ₗ[ℂ] (Dart E → ℂ)).restrictScalars ℝ)) = P →
      ∀ z : ℂ, z ∈ determinantSquareRay (roundReferencePlane_isRealForm (Dart E)) hP →
      ∃ s > (0 : ℝ), z / (R.toContinuousLinearMap.det ^ 2) =
        s • (Circle.exp (2 * θ x + α) : ℂ) := by
  let D := Dart E
  let Vec := Fin (Fintype.card D) → ℂ
  let Cplx := D → ℂ
  let e := ContinuousLinearEquiv.refl ℝ Vec
  let j := stripComplexReindex E
  let jℝ := stripRealReindex E
  let A₀ := A.map (jℝ).symm.toLinearMap
  have hJ : ((LinearMap.lsmul ℂ Cplx Complex.I).restrictScalars ℝ) ∘ₗ
      jℝ.symm.toLinearMap = jℝ.symm.toLinearMap ∘ₗ (AlmostComplexStructure.ofComplexModule Vec).toLinearMap := by
    apply LinearMap.ext
    intro v
    change Complex.I • j.symm v = j.symm ((AlmostComplexStructure.ofComplexModule Vec) v)
    rw [AlmostComplexStructure.ofComplexModule_apply, map_smul]
  have hA₀ : IsComplexRealForm A₀ := by
    have hL := γ.plane_isLagrangian (-1)
    rw [γ.plane_of_le (-1) le_rfl] at hL
    exact (jℝ.symm.toLinearEquiv.isMaximalTotallyReal_map_iff hJ).2
      (hL.isMaximalTotallyReal_of_compatible hΩ)
  let hRef := roundReferencePlane_isRealForm D
  let phase₀ : Circle := ⟨hRef.maslovPhase hA₀, mem_sphere_zero_iff_norm.2 (hRef.norm_maslovPhase hA₀)⟩
  refine ⟨Complex.arg phase₀, ?_⟩
  intro x R P hP hR z hz
  let M := ((j).trans (capCFrame e stripIdentity_intertwines γ x)).trans (j).symm
  have hM :
      A₀.map ((M.toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ) =
      (γ.plane x).map (jℝ).symm.toLinearMap := by
    rw [CapPath.plane, ← Submodule.map_comp, ← Submodule.map_comp]
    apply congrArg ((fun f ↦ A.map f) : (Vec →ₗ[ℝ] Cplx) → Submodule ℝ Cplx)
    apply LinearMap.ext
    intro v
    change j.symm (e (γ.frame x (e.symm (j (j.symm v))))) = j.symm (γ.frame x v)
    simp [e]
  have hQ : (A₀.map ((M.toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ)).map
      ((R.toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ) = P :=
    (congrArg (Submodule.map ((R.toLinearEquiv : Cplx →ₗ[ℂ] Cplx).restrictScalars ℝ)) hM).trans hR
  have hRay := div_detSq_mem_determinantSquareRay hRef (hA₀.map_linearEquiv M.toLinearEquiv)
    hP R.toLinearEquiv hQ hz
  obtain ⟨s, hs, hval⟩ := hRay
  refine ⟨s, hs, hval.symm.trans ?_⟩
  have hdet : LinearMap.det (M.toLinearEquiv : Cplx →ₗ[ℂ] Cplx) = capDet e stripIdentity_intertwines γ x := by
    let B₀ : Vec →ₗ[ℂ] Vec := (capCFrame e stripIdentity_intertwines γ x).toLinearEquiv.toLinearMap
    let T₀ : Vec ≃ₗ[ℂ] Cplx := j.symm.toLinearEquiv
    change LinearMap.det ((T₀ : Vec →ₗ[ℂ] Cplx) ∘ₗ B₀ ∘ₗ (T₀.symm : Cplx →ₗ[ℂ] Vec)) = _
    rw [LinearMap.det_conj B₀ T₀]
    change LinearMap.det ((capCFrame e stripIdentity_intertwines γ x).toLinearEquiv :
      Vec →ₗ[ℂ] Vec) = capDet e stripIdentity_intertwines γ x
    rw [capCFrame_toLinearMap, capDet]
  have hp : hA₀.maslovPhase (hA₀.map_linearEquiv M.toLinearEquiv) = (Circle.exp (2 * θ x) : ℂ) := by
    let r : ℂ := ‖capDet e stripIdentity_intertwines γ x‖
    let a : ℂ := (θ x : ℂ) * Complex.I
    have hr : r ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (capDet_ne_zero e stripIdentity_intertwines γ x))
    have ha : capDet e stripIdentity_intertwines γ x = r * Complex.exp a := hθ.2.1 _
    have hConj : conj (r * Complex.exp a) = r * Complex.exp (-a) := by
      simp only [r, a, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
    rw [hA₀.maslovPhase_map, hdet, ha, hConj, mul_div_mul_left _ _ hr, ← Complex.exp_sub, Circle.coe_exp]
    apply congrArg Complex.exp
    push_cast
    dsimp [a]
    ring
  rw [← hRef.maslovPhase_mul_maslovPhase hA₀ (hA₀.map_linearEquiv M.toLinearEquiv), hp]
  change s • ((phase₀ : ℂ) * (Circle.exp (2 * θ x) : ℂ)) =
    s • (Circle.exp (2 * θ x + Complex.arg phase₀) : ℂ)
  rw [Circle.exp_add, Circle.exp_arg, Circle.coe_mul, mul_comm]

/-- The analytic transition parameter on a plateau strip side extends
through the two endpoints after clamping to the cap interval. -/
theorem exists_compactStripSideParameter (r : ℝ) (hr : 0 < r) :
    ∃ κ : C(ChordInterval, ℝ), κ chordStart = -1 ∧ κ chordFinish = 1 ∧
      ∀ s : ℝ, κ (stripParameter s) = clampIcc (-1) 1 (s / r) := by
  let g (s : ℝ) := clampIcc (-1) 1 (s / r)
  have hg : Continuous g := continuous_const.max (continuous_const.min (continuous_id.div_const r))
  have hl : Tendsto g atBot (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (-r)] with s hs
    have hs' : s / r ≤ -1 := (div_le_iff₀ hr).2 (by simpa only [neg_one_mul] using hs)
    exact (clampIcc_of_le (b := 1) (by norm_num) hs').symm
  have hu : Tendsto g atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop r] with s hs
    have hs' : 1 ≤ s / r := (le_div_iff₀ hr).2 (by simpa only [one_mul] using hs)
    exact (clampIcc_of_ge (a := -1) (by norm_num) hs').symm
  obtain ⟨κ, h, h₀, h₁⟩ := exists_stripAxisCompactification hg hl hu
  exact ⟨κ, h₀, h₁, h⟩

end JainFirst.Unconditional.Polygon.Index
