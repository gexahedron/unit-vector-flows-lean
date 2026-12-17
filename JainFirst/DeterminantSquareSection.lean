module

public import JainFirst.DeterminantSquareBundle
public import JainFirst.RelativeLineWinding
import all JainFirst.DeterminantSquareBundle
import TauCeti.Topology.VectorBundle.Section
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Basic

/-!
# Sections of the squared determinant line from real forms

The squared determinant of a real basis defines a positive ray in the squared determinant
line. The rays are convex, so continuous local representatives give a global representative
over the closed subspace. Extending it to the base gives a map to the Thom pair.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open scoped ComplexConjugate Topology

namespace JainFirst

variable {B X F ι : Type} [TopologicalSpace B] [TopologicalSpace X]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The atlas of a vector bundle pulled back along a continuous map. -/
def pullbackBundleCore (C : VectorBundleCore ℂ B F ι) (f : C(X, B)) :
    VectorBundleCore ℂ X F ι where
  baseSet i := f ⁻¹' C.baseSet i
  isOpen_baseSet i := (C.isOpen_baseSet i).preimage f.continuous
  indexAt x := C.indexAt (f x)
  mem_baseSet_at x := C.mem_baseSet_at (f x)
  coordChange i j x := C.coordChange i j (f x)
  coordChange_self i x hx := C.coordChange_self i (f x) hx
  continuousOn_coordChange i j :=
    (C.continuousOn_coordChange i j).comp f.continuous.continuousOn (fun _ hx => hx)
  coordChange_comp i j k x hx := C.coordChange_comp i j k (f x) hx

/-- Continuity of a vector in the pullback core is continuity of the lifted vector. -/
theorem continuous_pullbackBundleCore_mk_iff (C : VectorBundleCore ℂ B F ι)
    (f : C(X, B)) (v : X → F) :
    Continuous (fun x => (⟨x, v x⟩ : (pullbackBundleCore C f).TotalSpace)) ↔
      Continuous (fun x => (⟨f x, v x⟩ : C.TotalSpace)) := by
  simp only [continuous_iff_continuousAt, FiberBundle.continuousAt_totalSpace]
  have h (x : X) : (trivializationAt F (pullbackBundleCore C f).Fiber x) =
      (pullbackBundleCore C f).localTriv (C.indexAt (f x)) := rfl
  have h' (x : X) : (trivializationAt F C.Fiber (f x)) =
      C.localTriv (C.indexAt (f x)) := rfl
  simp only [h, h', VectorBundleCore.localTriv_apply, true_and,
    show ContinuousAt (fun x : X => x) _ from continuousAt_id,
    f.continuous.continuousAt]
  rfl

/-- A chart transition on the overlap is a complex-linear equivalence. -/
def bundleCoreCoordEquiv (C : VectorBundleCore ℂ B F ι) {i j : ι} {x : B}
    (hi : x ∈ C.baseSet i) (hj : x ∈ C.baseSet j) : F ≃L[ℂ] F :=
  ContinuousLinearEquiv.equivOfInverse (C.coordChange i j x) (C.coordChange j i x)
    (fun v => (C.coordChange_comp i j i x ⟨⟨hi, hj⟩, hi⟩ v).trans
      (C.coordChange_self i x hi v))
    (fun v => (C.coordChange_comp j i j x ⟨⟨hj, hi⟩, hj⟩ v).trans
      (C.coordChange_self j x hj v))

/-- A real form of a complex vector space, complementary to its multiple by `I`. -/
abbrev IsComplexRealForm (L : Submodule ℝ F) : Prop :=
  IsMaximalTotallyReal ((LinearMap.lsmul ℂ F Complex.I).restrictScalars ℝ) L

/-- The open positive ray of the squared determinant of a real frame, using the indicated
reference real form for the complex determinant coordinates. -/
def determinantSquareRay {L₀ L : Submodule ℝ F}
    (h₀ : IsComplexRealForm L₀) (h : IsComplexRealForm L) : Set ℂ :=
  (fun r : ℝ => r • h₀.maslovPhase h) '' Ioi 0

/-- In coordinates given by an automorphism taking the reference real form to the given one,
the ray consists of the positive multiples of its squared determinant. -/
theorem determinantSquareRay_map {L₀ : Submodule ℝ F}
    (h₀ : IsComplexRealForm L₀) (A : F ≃ₗ[ℂ] F) :
    determinantSquareRay h₀ (h₀.map_linearEquiv A) =
      (fun r : ℝ => r • LinearMap.det (A : F →ₗ[ℂ] F) ^ 2) '' Ioi 0 := by
  have hd : LinearMap.det (A : F →ₗ[ℂ] F) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det A).ne_zero
  let d := LinearMap.det (A : F →ₗ[ℂ] F)
  have hn : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
  have he : (Complex.normSq d : ℂ) * (d / conj d) = d ^ 2 := by
    rw [← Complex.mul_conj]
    have hc : conj d ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hd
    calc
      d * conj d * (d / conj d) = (d * d) * (conj d * (conj d)⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      _ = d ^ 2 := by rw [mul_inv_cancel₀ hc, mul_one, pow_two]
  unfold determinantSquareRay
  rw [h₀.maslovPhase_map]
  ext z
  change (∃ r : ℝ, 0 < r ∧ r • (d / conj d) = z) ↔
    ∃ r : ℝ, 0 < r ∧ r • d ^ 2 = z
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r / Complex.normSq d, div_pos hr hn, ?_⟩
    change ((r / Complex.normSq d : ℝ) : ℂ) * d ^ 2 = (r : ℂ) * (d / conj d)
    rw [← he, Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r * Complex.normSq d, mul_pos hr hn, by
      rw [← he, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]⟩

/-- Multiplying a coordinate by the squared determinant of a frame change carries the determinant
ray to the ray of the transformed real form. -/
theorem mul_mem_determinantSquareRay_map {L₀ L : Submodule ℝ F}
    (h₀ : IsComplexRealForm L₀) (h : IsComplexRealForm L) (A : F ≃ₗ[ℂ] F)
    {z : ℂ} (hz : z ∈ determinantSquareRay h₀ h) :
    LinearMap.det (A : F →ₗ[ℂ] F) ^ 2 * z ∈
      determinantSquareRay h₀ (h.map_linearEquiv A) := by
  obtain ⟨r, hr, rfl⟩ := hz
  let d := LinearMap.det (A : F →ₗ[ℂ] F)
  have hd : d ≠ 0 := by
    dsimp [d]
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det A).ne_zero
  have hn : 0 < Complex.normSq d := Complex.normSq_pos.mpr hd
  have he : (Complex.normSq d : ℂ) * (d / conj d) = d ^ 2 := by
    rw [← Complex.mul_conj]
    have hc : conj d ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hd
    calc
      d * conj d * (d / conj d) = (d * d) * (conj d * (conj d)⁻¹) := by
        rw [div_eq_mul_inv]
        ring
      _ = d ^ 2 := by rw [mul_inv_cancel₀ hc, mul_one, pow_two]
  refine ⟨r * Complex.normSq d, mul_pos hr hn, ?_⟩
  change (r * Complex.normSq d) • h₀.maslovPhase (h.map_linearEquiv A) =
    d ^ 2 * (r • h₀.maslovPhase h)
  rw [← h₀.maslovPhase_mul_maslovPhase h (h.map_linearEquiv A), h.maslovPhase_map,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
  change _ * _ * (_ * (d / conj d)) = d ^ 2 * (_ * _)
  rw [← he]
  ring

private theorem continuousOn_core_mk_coordChange (C : VectorBundleCore ℂ B F ι)
    {i : ι} (f : C(X, B)) {a : X → F} {U : Set X} (ha : ContinuousOn a U)
    (hU : MapsTo f U (C.baseSet i)) :
    ContinuousOn (fun x =>
      (⟨f x, C.coordChange i (C.indexAt (f x)) (f x) (a x)⟩ : C.TotalSpace)) U := by
  refine ((C.localTriv i).continuousOn_symm.comp
    (f.continuous.continuousOn.prodMk ha) (fun x hx => ?_)).congr (fun x hx => ?_)
  · exact (C.mem_localTriv_target _ _).2 (hU hx)
  · exact (C.localTriv_symm_fst i (f x, a x)).symm.trans
      ((C.localTriv i).mk_symm (hU hx) (a x)).symm

variable {P : TopPair.{0}} (C : VectorBundleCore ℂ P.fst F ι)
  {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
  (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))

/-- The change out of the preferred fibre coordinates into a prescribed chart. -/
def coreChartFrame (i : ι) (x : P.fst) : F ≃ₗ[ℂ] F := by
  classical
  exact if hi : x ∈ C.baseSet i then
    (bundleCoreCoordEquiv C (C.mem_baseSet_at _) hi).toLinearEquiv
    else LinearEquiv.refl ℂ F

/-- In a chart domain its coordinate frame change is the bundle transition. -/
theorem coreChartFrame_of_mem {i : ι} {x : P.fst} (hi : x ∈ C.baseSet i) :
    coreChartFrame C i x = (bundleCoreCoordEquiv C (C.mem_baseSet_at _) hi).toLinearEquiv := by
  classical
  simp only [coreChartFrame, dite_eq_left hi]

/-- A locally continuous real form along a closed subspace gives a continuous section of the
squared determinant line whose values along the subspace lie in its determinant rays. -/
theorem exists_determinantSquareSection [NormalSpace P.fst] [ParacompactSpace P.fst]
    [NormalSpace P.snd] [ParacompactSpace P.snd] (hclosed : IsClosed (range P.map))
    (hcont : ∀ x₀ : P.snd, let i := C.indexAt (P.map x₀)
      ∃ U ∈ 𝓝 x₀, U ⊆ P.map ⁻¹' C.baseSet i ∧ ContinuousOn (fun x =>
        h₀.maslovPhase ((hL x).map_linearEquiv (coreChartFrame C i (P.map x)))) U) :
    ∃ σ : ∀ x : P.fst, (squaredDeterminantCore C).Fiber x,
      Continuous (fun x => TotalSpace.mk' ℂ x (σ x)) ∧
        ∀ x : P.snd, (σ (P.map x) : ℂ) ∈ determinantSquareRay h₀ (hL x) := by
  classical
  let D := squaredDeterminantCore C
  let f : C(P.snd, P.fst) := P.map.hom
  let E := pullbackBundleCore D f
  let : ∀ x, Module ℝ (E.Fiber x) := fun _ => inferInstanceAs (Module ℝ ℂ)
  let : ∀ x, IsScalarTower ℝ ℂ (E.Fiber x) := fun _ =>
    inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let : VectorBundle ℝ ℂ E.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ E.Fiber
  have hconv (x : P.snd) :
      Convex ℝ (determinantSquareRay h₀ (hL x) : Set (E.Fiber x)) :=
    (convex_Ioi (0 : ℝ)).is_linear_image (LinearMap.smulRight
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (h₀.maslovPhase (hL x))).isLinear
  have hlocal (x₀ : P.snd) : ∃ U ∈ 𝓝 x₀, ∃ s : ∀ x, E.Fiber x,
      ContinuousOn (fun x => TotalSpace.mk' ℂ x (s x)) U ∧
        ∀ x ∈ U, (s x : ℂ) ∈ determinantSquareRay h₀ (hL x) := by
    let i := C.indexAt (f x₀)
    let a (x : P.snd) := h₀.maslovPhase ((hL x).map_linearEquiv
      (coreChartFrame C i (P.map x)))
    obtain ⟨U, hU, hUi, haU⟩ := hcont x₀
    refine ⟨U, hU, fun x => E.coordChange i (E.indexAt x) x (a x), ?_, ?_⟩
    · exact continuousOn_core_mk_coordChange E (ContinuousMap.id _) haU
        (fun _ hx => hUi hx)
    · intro x hx
      have hi : f x ∈ C.baseSet i := hUi hx
      let A := bundleCoreCoordEquiv C hi (C.mem_baseSet_at (f x))
      let A' := bundleCoreCoordEquiv C (C.mem_baseSet_at (f x)) hi
      have hA : A'.toLinearEquiv.trans A.toLinearEquiv = LinearEquiv.refl ℂ F := by
        ext v
        change C.coordChange i (C.indexAt (f x)) (f x)
          (C.coordChange (C.indexAt (f x)) i (f x) v) = v
        rw [C.coordChange_comp _ _ _ _ ⟨⟨C.mem_baseSet_at _, hi⟩, C.mem_baseSet_at _⟩,
          C.coordChange_self _ _ (C.mem_baseSet_at _)]
      have hm : ((L x).map
        ((A'.toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ)).map
          ((A.toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) = L x := by
        rw [← Submodule.map_comp, ← LinearMap.restrictScalars_comp, ← LinearEquiv.coe_trans, hA]
        simp
      have ha : a x ∈ determinantSquareRay h₀ ((hL x).map_linearEquiv A'.toLinearEquiv) := by
        refine ⟨1, zero_lt_one, ?_⟩
        change (1 : ℝ) • h₀.maslovPhase ((hL x).map_linearEquiv A'.toLinearEquiv) = a x
        rw [one_smul]
        unfold a
        rw [coreChartFrame_of_mem C (show P.map x ∈ C.baseSet i from hi)]
      have h := mul_mem_determinantSquareRay_map h₀ _ A.toLinearEquiv ha
      have hr : (h₀.maslovPhase (((hL x).map_linearEquiv A'.toLinearEquiv).map_linearEquiv
          A.toLinearEquiv)) = h₀.maslovPhase (hL x) :=
        h₀.maslovPhase_congr _ _ hm
      change D.coordChange i (C.indexAt (f x)) (f x) (a x) ∈ _
      rw [squaredDeterminantCore_coordChange_apply]
      change (C.coordChange i (C.indexAt (f x)) (f x)).det ^ 2 * a x ∈
        determinantSquareRay h₀ (((hL x).map_linearEquiv A'.toLinearEquiv).map_linearEquiv
          A.toLinearEquiv) at h
      simpa only [determinantSquareRay, hr] using h
  obtain ⟨s, hs, hmem⟩ := exists_continuous_section_forall_mem_convex_of_local
    (E := E.Fiber) (fun x => determinantSquareRay h₀ (hL x)) hconv hlocal
  have hs' : Continuous (fun x : P.snd => (⟨f x, s x⟩ : D.TotalSpace)) :=
    (continuous_pullbackBundleCore_mk_iff D f s).mp hs
  let e := P.isEmbedding_map.toHomeomorph
  let boundary : ∀ y : range P.map, D.Fiber y.val := fun y => s (e.symm y)
  have hb : Continuous (fun y : range P.map => TotalSpace.mk' ℂ y.val (boundary y)) := by
    apply (hs'.comp e.symm.continuous).congr
    intro y
    exact congrArg (fun b : P.fst => (⟨b, (s (e.symm y) : ℂ)⟩ : D.TotalSpace))
      (congrArg Subtype.val (e.apply_symm_apply y))
  let : ∀ x, Module ℝ (D.Fiber x) := fun _ => inferInstanceAs (Module ℝ ℂ)
  let : ∀ x, IsScalarTower ℝ ℂ (D.Fiber x) := fun _ =>
    inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  let : VectorBundle ℝ ℂ D.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ D.Fiber
  let : TietzeExtension.{0, 0} ℂ := .of_tvs ℝ
  obtain ⟨σ, hσ, hσeq⟩ := exists_continuous_extension_of_subtype hclosed boundary hb
  refine ⟨σ, hσ, fun x => ?_⟩
  change σ (e x).val ∈ _
  rw [hσeq (e x)]
  change s (e.symm (e x)) ∈ _
  rw [e.symm_apply_apply]
  exact hmem x

/-- A section in the squared determinant rays is nonzero along the real forms. -/
theorem ne_zero_of_mem_determinantSquareRay {L₀ L : Submodule ℝ F}
    {h₀ : IsComplexRealForm L₀} {h : IsComplexRealForm L} {z : ℂ}
    (hz : z ∈ determinantSquareRay h₀ h) : z ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hz
  exact smul_ne_zero hr.ne' (h₀.maslovPhase_ne_zero h)

end JainFirst
