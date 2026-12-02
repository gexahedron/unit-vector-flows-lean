module

public import JainFirst.DeterminantSquareSection
import all JainFirst.DeterminantSquareSection
import all JainFirst.DiscMaslov
import all JainFirst.DiscBoundaryWinding
import TauCeti.Topology.VectorBundle.Smul
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Reading determinant sections on a disc

A prescribed nonzero frame on the closed disc gives a scalar coordinate. If the
boundary coordinate lies in the positive ray of the Maslov phase, normalizing
it to the circle gives the exact phase of the tangent loop.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Metric Set TauCeti
open scoped unitInterval Manifold Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
/-- The standard two-dimensional disk and its boundary, in universe zero. -/
abbrev maslovDiskPair : TopPair.{0} := diskBoundaryPair 2

local notation "D₂" => maslovDiskPair

variable {P : TopPair.{0}} {ι : Type} {C : VectorBundleCore ℂ P.fst ℂ ι}

/-- A nowhere-zero boundary section extended to the ambient space determines a Thom pair map. -/
@[expose]
def determinantSquareSectionPairMap (sec : ∀ x, C.Fiber x)
    (hsec : Continuous (fun x => TotalSpace.mk' ℂ x (sec x)))
    (hnz : ∀ x : P.snd, sec (P.map x) ≠ 0) :
    P ⟶ thomPair ℂ C.Fiber := by
  let f : C(P.fst, C.TotalSpace) := ⟨fun x => ⟨x, sec x⟩, hsec⟩
  have hh (x : P.snd) : f (P.map x) ∈ zeroSectionCompl ℂ C.Fiber :=
    mem_zeroSectionCompl.mpr (hnz x)
  exact TopPair.ofHom (TopCat.ofHom f) (TopCat.ofHom
    ⟨fun x => ⟨f (P.map x), hh x⟩, (f.continuous.comp P.map.hom.continuous).subtype_mk hh⟩)
    (TopCat.ext fun _ => rfl)

/-- In the ambient component the Thom pair map evaluates the specified section. -/
theorem determinantSquareSectionPairMap_fst_apply (sec : ∀ x, C.Fiber x)
    (hsec : Continuous (fun x => TotalSpace.mk' ℂ x (sec x))) (hnz : ∀ x : P.snd, sec (P.map x) ≠ 0)
    (x : P.fst) :
    TopPair.Hom.fst (determinantSquareSectionPairMap sec hsec hnz) x = ⟨x, sec x⟩ := rfl

/-- The disc boundary point traversed by the positive unit-circle loop. -/
abbrev maslovDiskBoundaryPoint (t : I) : (D₂).snd :=
  sphereOneIsoCircleUnlifted.inv (Circle.expLoop t)

/-- A determinant section in a prescribed extending frame has the boundary direction and
winding of the given Maslov loop. -/
theorem determinantSquareSection_diskCoordinates {B : Type} [TopologicalSpace B]
    {C : VectorBundleCore ℂ B ℂ ι} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : P ⟶ thomPair ℂ C.Fiber) (u : D₂ ⟶ P)
    (v : C((D₂).fst, C.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0)
    (hproj : ∀ z, (TopPair.Hom.fst (u ≫ s) z).proj = (v z).proj)
    (Λ : TotallyRealLoop F) {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hphase : ∀ t : I, let z := (D₂).map (maslovDiskBoundaryPoint t)
      @Div.div ℂ inferInstance (TopPair.Hom.fst (u ≫ s) z).2 (v z).2 ∈
        determinantSquareRay h₀ (Λ.isMaximalTotallyReal t)) :
    ∃ f : D₂ ⟶ complexPuncturedPair, u ≫ s = scaleFramePairMap f v hv ∧
      (∀ t : I, (puncturedComplexDirection (TopPair.Hom.snd f (maslovDiskBoundaryPoint t)) : ℂ) =
        h₀.maslovPhase (Λ.isMaximalTotallyReal t)) ∧
      complexLineSectionWinding s (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
        Λ.maslovIndex := by
  let g := (TopPair.Hom.fst (u ≫ s)).hom
  let a (z : (D₂).fst) : ℂ := @Div.div ℂ inferInstance (g z).2 (v z).2
  have hread (z : (D₂).fst) : g z =
      TotalSpace.mk' ℂ (v z).proj (a z • (v z).2) := by
    have he : g z = TotalSpace.mk' ℂ (g z).proj ((g z).2 : ℂ) := rfl
    rw [he]
    let r : ℂ := (g z).2
    let d : ℂ := (v z).2
    have hd : d ≠ 0 := hv z
    have ha' : r = a z * d := (div_mul_cancel₀ r hd).symm
    exact (congrArg (fun x : B => (⟨x, r⟩ : C.TotalSpace)) (hproj z)).trans
      (congrArg (fun c : ℂ => (⟨(v z).proj, c⟩ : C.TotalSpace)) ha')
  have ha : Continuous a := continuous_iff_continuousAt.2 fun z =>
    TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul v.continuous.continuousAt
      g.continuous.continuousAt (Eventually.of_forall hread) (hv z)
  have hb (z : (D₂).snd) : a ((D₂).map z) ≠ 0 := by
    have hg : g ((D₂).map z) ∈ zeroSectionCompl ℂ C.Fiber := by
      let w : ↥(zeroSectionCompl ℂ C.Fiber) := TopPair.Hom.snd (u ≫ s) z
      have hw : w.val = g ((D₂).map z) := TopPair.Hom.w_apply (u ≫ s) z
      rw [← hw]
      exact w.property
    intro hz
    exact (mem_zeroSectionCompl.mp hg) (by rw [hread, hz, zero_smul])
  let f : D₂ ⟶ complexPuncturedPair := TopPair.ofHom (TopCat.ofHom ⟨a, ha⟩)
    (TopCat.ofHom ⟨fun z => ⟨a ((D₂).map z), hb z⟩,
      (ha.comp (D₂).map.hom.continuous).subtype_mk _⟩) (TopCat.ext fun _ => rfl)
  have hframe : u ≫ s = scaleFramePairMap f v hv := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    rw [scaleFramePairMap_fst_apply]
    exact hread z
  have hdir (t : I) :
      (puncturedComplexDirection (TopPair.Hom.snd f (maslovDiskBoundaryPoint t)) : ℂ) =
        h₀.maslovPhase (Λ.isMaximalTotallyReal t) := by
    let z := (D₂).map (maslovDiskBoundaryPoint t)
    have hm : a z ∈ determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) := hphase t
    obtain ⟨r, hr, he⟩ := hm
    change 0 < r at hr
    change r • h₀.maslovPhase (Λ.isMaximalTotallyReal t) = a z at he
    let w : ↥({(0 : ℂ)}ᶜ : Set ℂ) := TopPair.Hom.snd f (maslovDiskBoundaryPoint t)
    change (complSingletonHomotopyEquivSphere (0 : ℂ) w : ℂ) = _
    rw [coe_complSingletonHomotopyEquivSphere_apply]
    change ‖a z - 0‖⁻¹ • (a z - 0) = _
    rw [sub_zero, ← he, norm_smul, h₀.norm_maslovPhase, mul_one, Real.norm_eq_abs, abs_of_pos hr,
      smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  let : ∀ x, Module ℝ (C.Fiber x) := fun _ => inferInstanceAs (Module ℝ ℂ)
  let : ∀ x, IsScalarTower ℝ ℂ (C.Fiber x) := fun _ =>
    inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
  exact ⟨f, hframe, hdir,
    complexLineSectionWinding_push_disk_eq_maslovIndex s u f v hv hframe Λ h₀ hdir⟩

/-- The complex disk parameter on the positively traversed boundary is the original circle. -/
theorem diskComplexParameter_maslovDiskBoundaryPoint (t : I) :
    diskComplexParameter ((D₂).map (maslovDiskBoundaryPoint t)) = (Circle.expLoop t : ℂ) := by
  change diskComplexParameter (TopCat.diskBoundaryInclusion 2 (maslovDiskBoundaryPoint t)) = _
  rw [diskComplexParameter_boundary_eq_circle]
  exact congrArg (fun z : Circle => (z : ℂ))
    (sphereOneIsoCircleUnlifted.inv_hom_id_apply (Circle.expLoop t))

/-- Reading the determinant section in a new frame divides its preferred coordinate by the
squared determinant of that frame. -/
theorem div_detSq_mem_determinantSquareRay {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {L₀ L L' : Submodule ℝ F}
    (h₀ : IsComplexRealForm L₀) (h : IsComplexRealForm L) (h' : IsComplexRealForm L')
    (A : F ≃ₗ[ℂ] F) (hA : L.map ((A : F →ₗ[ℂ] F).restrictScalars ℝ) = L')
    {z : ℂ} (hz : z ∈ determinantSquareRay h₀ h') :
    z / LinearMap.det (A : F →ₗ[ℂ] F) ^ 2 ∈ determinantSquareRay h₀ h := by
  have hmap :
      L'.map ((A.symm : F →ₗ[ℂ] F).restrictScalars ℝ) = L :=
    (Submodule.map_symm_eq_iff (A.restrictScalars ℝ)).2 hA
  have he := h₀.maslovPhase_congr (h'.map_linearEquiv A.symm) h hmap
  have hd : LinearMap.det (A.symm : F →ₗ[ℂ] F) = (LinearMap.det (A : F →ₗ[ℂ] F))⁻¹ := by
    rw [← LinearEquiv.coe_det, ← LinearEquiv.coe_det, LinearEquiv.det_symm, map_inv,
      Units.val_inv_eq_inv_val]
  have hm := mul_mem_determinantSquareRay_map h₀ h' A.symm hz
  rw [determinantSquareRay, he, hd, inv_pow, mul_comm, ← div_eq_mul_inv] at hm
  exact hm

/-- If a differentiable chart function vanishes along a smooth map near a point, its
derivative in the preferred chart kills the map's tangent image. -/
theorem range_mfderiv_le_ker_chart_function {W H N F M V : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
    {J : ModelWithCorners ℝ W H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ, F) 1 M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : N → M} {x : N} (hg : MDifferentiableAt J 𝓘(ℝ, F) g x)
    {f : F → V} (hf : DifferentiableAt ℝ f (extChartAt 𝓘(ℝ, F) (g x) (g x)))
    (hz : ∀ᶠ y in 𝓝 x, f (extChartAt 𝓘(ℝ, F) (g x) (g y)) = 0) :
    (mfderiv J 𝓘(ℝ, F) g x).toLinearMap.range ≤
      (fderiv ℝ f (extChartAt 𝓘(ℝ, F) (g x) (g x))).ker := by
  let χ := extChartAt 𝓘(ℝ, F) (g x)
  have hχ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) χ (g x) :=
    mdifferentiableAt_extChartAt (by
      simpa only [χ, extChartAt_source] using mem_chart_source F (g x))
  have hf' : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, V) f (χ (g x)) (fderiv ℝ f (χ (g x))) :=
    hf.hasFDerivAt.hasMFDerivAt
  have hz' : f ∘ χ ∘ g =ᶠ[𝓝 x] fun _ : N => (0 : V) := hz
  have h0 : mfderiv J 𝓘(ℝ, V) (f ∘ χ ∘ g) x = 0 := by
    rw [hz'.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
  rw [mfderiv_comp x hf'.mdifferentiableAt (hχ.comp x hg), mfderiv_comp x hχ hg] at h0
  change (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, V) f (χ (g x))).comp
    ((mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) χ (g x)).comp (mfderiv J 𝓘(ℝ, F) g x)) = 0 at h0
  rw [hf'.mfderiv, show mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) χ (g x) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, F) (g x)) from mfderiv_extChartAt_self] at h0
  rintro v ⟨w, rfl⟩
  exact DFunLike.congr_fun h0 w

end JainFirst
