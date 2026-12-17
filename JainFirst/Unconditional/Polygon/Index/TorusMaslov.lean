module

public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.PaperFaithful.ClassesGeometry
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea
import all JainFirst.DeterminantSquareSection
import all JainFirst.PaperFaithful.ClassesGeometry
import JainFirst.Floer.V4.Cards.PotentialTorusSupport
import all JainFirst.EquatorDiscRegularity
import JainFirst.DiscSplitMaslov
import TauCeti.Geometry.Manifold.ContMDiff.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# Determinant winding on the graph torus

A standard hemisphere fits in a product chart with one moving component.
In that chart, the actual torus tangent boundary condition has a single
twist of index two. The hemisphere basis then determines the winding of
the common determinant section on both decorated torus pairs.
-/

public noncomputable section

open Bundle CategoryTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped Classical ContDiff Manifold TauCeti.ComplexManifold unitInterval BigOperators

namespace JainFirst.Unconditional.Polygon.Index

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section ProductCoordinates
variable {ι : Type} {F : ι → Type}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]

local notation "Πₗ" L => Submodule.pi Set.univ L

private theorem piPlane_map_product (L : ∀ i, Submodule ℝ (F i))
    (A : ∀ i, F i ≃L[ℂ] F i) :
    (Πₗ L).map ((ContinuousLinearEquiv.piCongrRight A).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      Πₗ (fun i ↦ (L i).map ((A i : F i →L[ℂ] F i).toLinearMap.restrictScalars ℝ)) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact Submodule.mem_pi.2 fun j _ ↦ ⟨v j, Submodule.mem_pi.1 hv j (mem_univ j), rfl⟩
  · intro hu
    choose v hv he using fun j ↦ Submodule.mem_map.1 (Submodule.mem_pi.1 hu j (mem_univ j))
    exact ⟨v, Submodule.mem_pi.2 (fun j _ ↦ hv j), funext he⟩

end ProductCoordinates


section TorusCoordinates

variable (D : Type) [Fintype D]
local notation "F" => (D → ℂ)
local notation "C" => roundComplexTangentCore D
local notation "J" => 𝓘(ℝ, F)
local notation "I₁" => ModelWithCorners.pi (fun _ : D ↦ 𝓡 1)

private def torusChartReference (ε : D → Bool) : D → OnePoint ℂ :=
  fun i ↦ hemispherePole (ε i)

private def torusCircleReadout (ε : D → Bool) (p : D → Circle) : D → Circle :=
  fun i ↦ if ε i then (p i)⁻¹ else p i

private theorem torusChart_apply (ε : D → Bool) (p : D → OnePoint ℂ) (i : D) :
    extChartAt J (torusChartReference D ε) p i = hemisphereChart (ε i) (p i) := by
  rw [← pi_self_model ℝ ℂ D, extChartAt_pi_apply]
  change chartAt ℂ (hemispherePole (ε i)) (p i) = _
  rw [chartAt_hemispherePole]

private theorem torusChart_source (ε : D → Bool) (p : D → OnePoint ℂ) :
    p ∈ (chartAt F (torusChartReference D ε)).source ↔
      ∀ i, p i ∈ (hemisphereChart (ε i)).source := by
  change p ∈ Set.pi Set.univ (fun i ↦ (chartAt ℂ (hemispherePole (ε i))).source) ↔ _
  rw [Set.mem_pi]
  simp only [Set.mem_univ, true_implies, chartAt_hemispherePole]

omit [Fintype D] in
private theorem torusCircleReadout_inv (ε : D → Bool) (p : D → Circle) :
    torusCircleReadout D ε (torusCircleReadout D ε p) = p := by
  funext i
  cases h : ε i <;> simp [torusCircleReadout, h]

private theorem torusCircleReadout_smooth (ε : D → Bool) :
    ContMDiff I₁ I₁ ∞ (torusCircleReadout D ε) := by
  apply contMDiff_pi_iff.2
  intro i
  have hc : ContMDiff I₁ (𝓡 1) ∞ (fun x : D → Circle ↦ x i) := contMDiff_apply
  cases h : ε i
  · simpa only [torusCircleReadout, h, Bool.false_eq_true, ite_false] using hc
  · simpa only [torusCircleReadout, h, ite_true] using hc.inv

private def torusReadoutDiffeomorph (ε : D → Bool) :
    (D → Circle) ≃ₘ⟮I₁, I₁⟯ (D → Circle) where
  toFun := torusCircleReadout D ε
  invFun := torusCircleReadout D ε
  left_inv := torusCircleReadout_inv D ε
  right_inv := torusCircleReadout_inv D ε
  contMDiff_toFun := torusCircleReadout_smooth D ε
  contMDiff_invFun := torusCircleReadout_smooth D ε

private theorem torusComplexCoordinates_torusBrane (p : D → Circle) (i : D) :
    potentialSphereCoordinates D (torusBraneParam p) i = ((p i : ℂ) : OnePoint ℂ) := by
  rw [potentialSphereCoordinates_apply]
  exact OnePoint.homeomorphSphere.symm_apply_apply _

private theorem torusChart_torusBrane_apply (ε : D → Bool) (p : D → Circle) (i : D) :
    extChartAt J (torusChartReference D ε) (potentialSphereCoordinates D (torusBraneParam p)) i =
      (torusCircleReadout D ε p i : ℂ) := by
  rw [torusChart_apply, torusComplexCoordinates_torusBrane]
  cases h : ε i <;> simp [torusCircleReadout, h, hemisphereChart, OnePoint.invChart_coe]

private theorem torusCoordDifferential_range (p : D → Circle) :
    (mfderiv I₁ J (fun x : D → Circle ↦ fun i ↦ (x i : ℂ)) p).toLinearMap.range =
      Submodule.pi Set.univ (fun i ↦ equatorTangentLine (p i)) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let circleVal : Circle → ℂ := fun z ↦ (z : ℂ)
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) 1 circleVal := contMDiff_coe_sphere (E := ℂ) (n := 1)
  let A (i : D) := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleVal (p i)
  let g (x : D → Circle) : F := fun i ↦ circleVal (x i)
  have hG : ContMDiff I₁ J 1 g :=
    contMDiff_pi_module_iff.2 fun i ↦ hc.comp contMDiff_apply
  have he : mfderiv I₁ J g p = ContinuousLinearMap.piMap A := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    let pr : F →L[ℝ] ℂ := ContinuousLinearMap.proj i
    have hpr : HasMFDerivAt J 𝓘(ℝ, ℂ) pr (g p) pr := pr.hasFDerivAt.hasMFDerivAt
    have hl := mfderiv_comp p hpr.mdifferentiableAt (hG.mdifferentiableAt (by simp))
    have hg : (pr : F → ℂ) ∘ g = circleVal ∘ (fun x : D → Circle ↦ x i) := rfl
    have heval : MDifferentiableAt I₁ (𝓡 1) (fun x : D → Circle ↦ x i) p :=
      mdifferentiableAt_apply
    rw [hg, mfderiv_comp p (hc.mdifferentiableAt (by simp)) heval,
      TauCeti.mfderiv_apply, hpr.mfderiv] at hl
    exact DFunLike.congr_fun hl.symm v
  have hA (i : D) : (A i).toLinearMap.range = equatorTangentLine (p i) :=
    range_mfderiv_circleVal (p i)
  change (mfderiv I₁ J g p).toLinearMap.range = _
  rw [he]
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    refine Submodule.mem_pi.2 fun i _ ↦ ?_
    rw [← hA]
    exact ⟨v i, rfl⟩
  · intro hw
    have hh (i : D) : ∃ v, A i v = w i := by
      apply LinearMap.mem_range.1
      rw [hA]
      exact Submodule.mem_pi.1 hw i (Set.mem_univ i)
    choose v hv using hh
    exact ⟨v, funext hv⟩

private theorem torusChartDifferential_range (ε : D → Bool) (p : D → Circle) :
    (mfderiv I₁ J
      (extChartAt J (torusChartReference D ε) ∘
        potentialSphereCoordinates D ∘ (torusBraneParam (D := D))) p).toLinearMap.range =
      Submodule.pi Set.univ (fun i ↦ equatorTangentLine (torusCircleReadout D ε p i)) := by
  let F₀ : (D → Circle) → F := fun x i ↦ (x i : ℂ)
  have hf : extChartAt J (torusChartReference D ε) ∘
      potentialSphereCoordinates D ∘ (torusBraneParam (D := D)) =
      F₀ ∘ (torusReadoutDiffeomorph D ε) := by
    funext x i
    exact torusChart_torusBrane_apply D ε x i
  rw [hf, (torusReadoutDiffeomorph D ε).range_mfderiv_comp_diffeomorph (by simp)]
  exact torusCoordDifferential_range D (torusCircleReadout D ε p)

end TorusCoordinates


section DiscChart

variable {P : TopPair.{0}} {F κ : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (C : VectorBundleCore ℂ P.fst F κ)

local notation "D₂" => maslovDiskPair
local notation "C₂" => squaredDeterminantCore C
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- An extending complex chart frame, followed by a fixed complex change of basis, reads the
determinant winding as the Maslov index of the resulting plane loop. -/
private theorem determinantWindingInChart
    (s : P ⟶ thomPair ℂ (C₂).Fiber) (u : D₂ ⟶ P) {i : κ}
    (hi : ∀ z, TopPair.Hom.fst u z ∈ C.baseSet i)
    (hproj : ∀ p, (TopPair.Hom.fst s p).proj = p)
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (L : P.snd → Submodule ℝ F) (hL : ∀ x, IsComplexRealForm (L x))
    (hs : ∀ x : P.snd, (TopPair.Hom.fst s (P.map x)).2 ∈ determinantSquareRay h₀ (hL x))
    (A : F ≃ₗ[ℂ] F) (Λ : TotallyRealLoop F)
    (hloop : ∀ t : I,
      let b := maslovDiskBoundaryPoint t
      let x := TopPair.Hom.snd u b
      let p := TopPair.Hom.fst u ((D₂).map b)
      (Λ t).map ((A : F →ₗ[ℂ] F).restrictScalars ℝ) =
        (L x).map
          ((coreChartFrame (P := P) C i p : F →ₗ[ℂ] F).restrictScalars ℝ)) :
    complexLineSectionWinding s
      (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) = Λ.maslovIndex := by
  let g : C((D₂).fst, P.fst) := (TopPair.Hom.fst u).hom
  let B (z : (D₂).fst) := bundleCoreCoordEquiv C (hi z) (C.mem_baseSet_at (g z))
  let B' (z : (D₂).fst) := bundleCoreCoordEquiv C (C.mem_baseSet_at (g z)) (hi z)
  have hsymm (z : (D₂).fst) : (B' z).symm = B z :=
    ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
  let q := LinearMap.det (A : F →ₗ[ℂ] F) ^ 2
  let v : C((D₂).fst, (C₂).TotalSpace) :=
    ⟨fun z ↦ ⟨g z, (C₂).coordChange i (C.indexAt (g z)) (g z) q⟩,
      continuousOn_univ.1 (continuousOn_core_mk_coordChange C₂ g continuousOn_const
        fun z _ ↦ hi z)⟩
  have hdet (z : (D₂).fst) :
      (v z).2 = LinearMap.det ((A.trans (B z).toLinearEquiv : F ≃ₗ[ℂ] F) : F →ₗ[ℂ] F) ^ 2 := by
    change (C₂).coordChange i (C.indexAt (g z)) (g z) q = _
    rw [squaredDeterminantCore_coordChange_apply, LinearEquiv.coe_trans, LinearMap.det_comp, mul_pow]
    rfl
  have hv (z : (D₂).fst) : (v z).2 ≠ 0 := by
    rw [hdet, ← LinearEquiv.coe_det]
    exact pow_ne_zero 2 (show (↑(LinearEquiv.det (A.trans (B z).toLinearEquiv)) : ℂ) ≠ 0 from
      (LinearEquiv.det (A.trans (B z).toLinearEquiv)).ne_zero)
  have hp (z : (D₂).fst) : (TopPair.Hom.fst (u ≫ s) z).proj = (v z).proj := hproj (g z)
  have hphase (t : I) : let z := (D₂).map (maslovDiskBoundaryPoint t)
      @Div.div ℂ inferInstance (TopPair.Hom.fst (u ≫ s) z).2 (v z).2 ∈
        determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) := by
    let b := maslovDiskBoundaryPoint t
    let z := (D₂).map b
    let x := TopPair.Hom.snd u b
    have hz : P.map x = g z := TopPair.Hom.w_apply u b
    have h := hloop t
    change (Λ t).map ((A : F →ₗ[ℂ] F).restrictScalars ℝ) =
      (L x).map ((coreChartFrame (P := P) C i (g z) : F →ₗ[ℂ] F).restrictScalars ℝ) at h
    rw [coreChartFrame_of_mem C (hi z)] at h
    have hm : (Λ t).map
        ((A.trans (B z).toLinearEquiv : F ≃ₗ[ℂ] F).toLinearMap.restrictScalars ℝ) = L x := by
      rw [LinearEquiv.coe_trans, LinearMap.restrictScalars_comp, Submodule.map_comp, h]
      change ((L x).map ((B' z).toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
        ((B z).toLinearEquiv.toLinearMap.restrictScalars ℝ) = L x
      rw [← hsymm]
      exact (Submodule.map_symm_eq_iff ((B' z).toLinearEquiv.restrictScalars ℝ)).2 rfl
    change @Div.div ℂ inferInstance (TopPair.Hom.fst s (g z)).2 (v z).2 ∈
      determinantSquareRay h₀ (Λ.isMaximalTotallyReal t)
    rw [hdet, ← hz]
    exact div_detSq_mem_determinantSquareRay h₀ (Λ.isMaximalTotallyReal t) (hL x) _ hm (hs x)
  obtain ⟨_, _, _, h⟩ := determinantSquareSection_diskCoordinates s u v hv hp Λ h₀ hphase
  exact h

end DiscChart


section TorusHemisphere

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "F" => (D → ℂ)
local notation "M" => (D → UnitSphere)
local notation "C₀" => roundComplexTangentCore D
local notation "L" => V2.decoratedLabels G
local notation "Pℓ" a => TopPair.ofSubset (X := TopCat.of M) (L a)
local notation "B" a => NativeInterface.V2.graphBranes G φ (V2.decoration a)
local notation "J" => 𝓘(ℝ, F)
local notation "D₂" => maslovDiskPair
local notation "Zₘ" => ModuleCat.of ℤ ℤ

omit [Fintype V] in
private theorem torus_decoration_support (a : Option V2.Label) (ha : V2.decoration a = .torus) :
    L a = cliffordTorus D := by
  change V2.graphLabels G (V2.decoration a) = _
  simp only [ha, V2.graphLabels]

private def graphTorusRelabel (a : Option V2.Label) (ha : V2.decoration a = .torus) :
    TopPair.ofSubset (X := TopCat.of M) (cliffordTorus D) ⟶ Pℓ a :=
  TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (fun _ hx ↦ (torus_decoration_support G a ha).symm ▸ hx)

private def graphTorusHemisphere (a : Option V2.Label) (ha : V2.decoration a = .torus)
    (d : D) (b : Bool) : D₂ ⟶ Pℓ a :=
  (EquatorDisc.standard b 1).pairMap ≫
    V3.torusFactor (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds d ≫
    graphTorusRelabel G a ha

omit [Fintype V] in
private theorem graphTorusHemisphere_coordinates (a : Option V2.Label)
    (ha : V2.decoration a = .torus) (d : D) (b : Bool) (z : (D₂).fst) (i : D) :
    potentialSphereCoordinates D (TopPair.Hom.fst (graphTorusHemisphere G a ha d b) z) i =
      if i = d then (hemisphereChart b).symm (diskComplexParameter z) else ((1 : ℂ) : OnePoint ℂ) := by
  classical
  rw [graphTorusHemisphere, TopPair.Hom.fst_comp, TopCat.comp_app, TopPair.Hom.fst_comp,
    TopCat.comp_app, graphTorusRelabel, TopPair.ofSubsetMap_fst_apply, TopCat.id_app,
    potentialSphereCoordinates_apply, V3.torusFactor_fst_apply]
  by_cases hi : i = d <;> simp only [hi, ite_true, ite_false, Homeomorph.symm_apply_apply]
  rw [EquatorDisc.pairMap_fst_apply, EquatorDisc.standard_apply, Circle.coe_one, one_mul]

private theorem exists_graphBranePoint (a : Option V2.Label) (p : L a) :
    ∃ x : (B a).carrier, (B a).embedding x = p.val := by
  change p.val ∈ Set.range (graphBranePair G φ a).map
  rw [graphBranePair_range]
  exact p.property

private def graphBranePoint (a : Option V2.Label) (p : L a) : (B a).carrier :=
  (exists_graphBranePoint G φ a p).choose

private theorem graphBranePoint_embedding (a : Option V2.Label) (p : L a) :
    (B a).embedding (graphBranePoint G φ a p) = p.val :=
  (exists_graphBranePoint G φ a p).choose_spec

private theorem graphBranePlane_in_coreChart (a : Option V2.Label) (p : (B a).carrier)
    (q : M) (hq : (B a).embedding p ∈ (C₀).baseSet ((C₀).indexAt q)) :
    (graphBraneComplexPlane G φ a p).map
      ((coreChartFrame (P := Pℓ a) C₀ ((C₀).indexAt q) ((B a).embedding p) : F →ₗ[ℂ] F).restrictScalars ℝ) =
    (mfderiv (B a).model J
      (extChartAt J (potentialSphereCoordinates D q) ∘
        potentialSphereCoordinates D ∘ (B a).embedding) p).toLinearMap.range := by
  let : IsManifold (B a).model ∞ (B a).carrier := (graphBranes_valid G φ _).1
  let p' := potentialSphereCoordinates D ((B a).embedding p)
  let q' := potentialSphereCoordinates D q
  have hc : p' ∈ (chartAt F q').source := hq
  have hdf : MDifferentiableAt (B a).model J
      (potentialSphereCoordinates D ∘ (B a).embedding) p :=
    ((potentialSphereCoordinates D).contMDiff.comp
      (NativeInterface.V2.graphBranes_embedded G φ _).1).mdifferentiableAt (by simp)
  rw [mfderiv_comp p (mdifferentiableAt_extChartAt hc) hdf,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp, graphBraneComplexPlane]
  congr 1
  apply LinearMap.ext
  intro v
  let tr := trivializationAt F (TangentSpace J) q'
  have ht : tr.continuousLinearMapAt ℝ p' = mfderiv J J (extChartAt J q') p' :=
    TangentBundle.continuousLinearMapAt_trivializationAt hc
  change (coreChartFrame (P := Pℓ a) C₀ ((C₀).indexAt q) ((B a).embedding p)) v =
    (mfderiv J J (extChartAt J q') p') v
  calc
    _ = tr.continuousLinearMapAt ℝ p' v := by
      dsimp only [tr]
      rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hc]
      have hframe := congrArg (fun e : F ≃ₗ[ℂ] F ↦ e v)
        (coreChartFrame_of_mem (P := Pℓ a) C₀ hq)
      refine hframe.trans ?_
      change tangentCoordChange 𝓘(ℂ, F) p' q' p' v = tangentCoordChange J p' q' p' v
      exact (DFunLike.congr_fun
        (tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ) ⟨mem_chart_source F p', hc⟩) v).symm
    _ = _ := DFunLike.congr_fun ht v

private def torusImaginaryFrame : F ≃L[ℂ] F :=
  ContinuousLinearEquiv.piCongrRight fun _ : D ↦
    (LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero).toContinuousLinearEquiv

private theorem torusPlane_in_imaginaryFrame (d : D) (t : I) :
    let k (i : D) : ℤ := if i = d then 2 else 0
    ((DiscSobolev.splitRotatingLoop k) t).map
      ((torusImaginaryFrame (E := E)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
      Submodule.pi Set.univ (fun i ↦
        equatorTangentLine (if i = d then Circle.expLoop t else 1)) := by
  classical
  let k (i : D) : ℤ := if i = d then 2 else 0
  change ((DiscSobolev.splitRotatingLoop k) t).map _ = _
  rw [DiscSobolev.splitRotatingLoop_apply, DiscSobolev.splitRotatingPlanes, torusImaginaryFrame,
    piPlane_map_product]
  apply congrArg (Submodule.pi Set.univ)
  funext i
  have hl (z : ℂ) :
      ((ℝ ∙ z).map (((LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero :
          ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)) = ℝ ∙ (Complex.I * z) := by
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  change ((DiscSobolev.rotatingLine (k i) (Circle.expLoop t)).map
    (((LinearEquiv.smulOfNeZero ℂ ℂ Complex.I Complex.I_ne_zero :
      ℂ ≃ₗ[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ)) = _
  by_cases hi : i = d
  · simp [k, hi, DiscSobolev.rotatingLine_two_eq_span, equatorTangentLine, hl]
  · simp [k, hi, DiscSobolev.rotatingLine_zero_eq_span, equatorTangentLine, hl]

/-- The common determinant section has Maslov winding two on an actual, positively oriented
standard hemisphere of either torus decoration. -/
private theorem graphBraneDeterminantWinding_hemisphere
    (a : Option V2.Label) (ha : V2.decoration a = .torus) (d : D) (b : Bool) :
    complexLineSectionWinding (graphBraneDeterminantPairMap G φ a)
      (TopPair.singularHomologyMap (graphTorusHemisphere G a ha d b) Zₘ 2 complexOrientedDiskClass) =
      2 := by
  classical
  let u := graphTorusHemisphere G a ha d b
  let s := graphBraneDeterminantPairMap G φ a
  let ε (i : D) := if i = d then b else false
  let q := (potentialSphereCoordinates D).symm (torusChartReference D ε)
  have hq : potentialSphereCoordinates D q = torusChartReference D ε :=
    (potentialSphereCoordinates D).apply_symm_apply _
  have hu (z : (D₂).fst) : TopPair.Hom.fst u z ∈ (C₀).baseSet ((C₀).indexAt q) := by
    change potentialSphereCoordinates D (TopPair.Hom.fst u z) ∈ (chartAt F (potentialSphereCoordinates D q)).source
    rw [hq, torusChart_source]
    intro i
    rw [graphTorusHemisphere_coordinates]
    by_cases hi : i = d
    · simp only [ε, hi, ite_true]
      exact (hemisphereChart b).map_target (by simp)
    · simp [ε, hi, hemisphereChart]
  let k (i : D) : ℤ := if i = d then 2 else 0
  let Λ := DiscSobolev.splitRotatingLoop k
  let A := (torusImaginaryFrame (E := E)).toLinearEquiv
  let ℓ (x : L a) := graphBraneComplexPlane G φ a (graphBranePoint G φ a x)
  let hℓ (x : L a) := graphBraneComplexPlane_isRealForm G φ a (graphBranePoint G φ a x)
  have hs (x : L a) : (TopPair.Hom.fst s ((Pℓ a).map x)).2 ∈
      determinantSquareRay (roundReferencePlane_isRealForm D) (hℓ x) := by
    rw [graphBraneDeterminantPairMap_fst_apply]
    change (graphBraneDeterminantSection G φ a x.val : ℂ) ∈ _
    rw [← graphBranePoint_embedding G φ a x]
    exact graphBraneDeterminantSection_ray G φ a (graphBranePoint G φ a x)
  have hw := determinantWindingInChart (P := Pℓ a) C₀ s u hu
    (fun p ↦ congrArg TotalSpace.proj (graphBraneDeterminantPairMap_fst_apply G φ a p))
    (roundReferencePlane_isRealForm D) ℓ hℓ hs A Λ
  have hloop (t : I) :
      let z := (D₂).map (maslovDiskBoundaryPoint t)
      let x := TopPair.Hom.snd u (maslovDiskBoundaryPoint t)
      (Λ t).map ((A : F →ₗ[ℂ] F).restrictScalars ℝ) =
        (ℓ x).map
          ((coreChartFrame (P := Pℓ a) C₀ ((C₀).indexAt q) (TopPair.Hom.fst u z) : F →ₗ[ℂ] F).restrictScalars ℝ) := by
    let z := (D₂).map (maslovDiskBoundaryPoint t)
    let x := TopPair.Hom.snd u (maslovDiskBoundaryPoint t)
    let p := graphBranePoint G φ a x
    have hp : (B a).embedding p = TopPair.Hom.fst u z :=
      (graphBranePoint_embedding G φ a x).trans (TopPair.Hom.w_apply u (maslovDiskBoundaryPoint t))
    have hmem : (B a).embedding p ∈ (C₀).baseSet ((C₀).indexAt q) := by
      rw [hp]
      exact hu z
    change (Λ t).map ((A : F →ₗ[ℂ] F).restrictScalars ℝ) =
      (graphBraneComplexPlane G φ a p).map ((coreChartFrame (P := Pℓ a) C₀ ((C₀).indexAt q)
        (TopPair.Hom.fst u z) : F →ₗ[ℂ] F).restrictScalars ℝ)
    rw [← hp, graphBranePlane_in_coreChart G φ a p q hmem, hq,
      show (Λ t).map ((A : F →ₗ[ℂ] F).restrictScalars ℝ) = _ from torusPlane_in_imaginaryFrame d t]
    have hchart : ∀ i : D, extChartAt J (torusChartReference D ε)
        (potentialSphereCoordinates D ((B a).embedding p)) i =
        ((if i = d then Circle.expLoop t else 1 : Circle) : ℂ) := by
      intro i
      rw [hp, torusChart_apply, graphTorusHemisphere_coordinates]
      by_cases hi : i = d
      · simp only [ε, hi, ite_true]
        rw [hemisphereChart_apply_symm, diskComplexParameter_maslovDiskBoundaryPoint]
      · simp [ε, hi, hemisphereChart]
    clear_value p
    revert p
    rw [ha]
    intro p hp hmem hchart
    change _ = (mfderiv (ModelWithCorners.pi fun _ : D ↦ 𝓡 1) J
      (extChartAt J (torusChartReference D ε) ∘ potentialSphereCoordinates D ∘
        (fun x : D → Circle ↦ torusBraneParam x)) p).toLinearMap.range
    rw [torusChartDifferential_range]
    apply congrArg (Submodule.pi Set.univ)
    funext i
    apply congrArg equatorTangentLine
    apply Circle.ext
    exact (hchart i).symm.trans (torusChart_torusBrane_apply D ε (show D → Circle from p) i)
  have hμ : Λ.maslovIndex = 2 := by
    rw [DiscSobolev.maslovIndex_splitRotatingLoop, Finset.sum_eq_single d]
    · simp [k]
    · intro i _ hi
      simp [k, hi]
    · simp
  exact (hw hloop).trans hμ

end TorusHemisphere


section DiscComparison

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "M" => (D → UnitSphere)
local notation "L" => V2.decoratedLabels G
local notation "Pℓ" a => TopPair.ofSubset (X := TopCat.of M) (L a)
local notation "T" => TopPair.ofSubset (X := TopCat.of M) (cliffordTorus D)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

private def roundTorusMaslovHom : (T).singularHomology Zₘ 2 ⟶ Zₘ :=
  ModuleCat.ofHom (∑ i : D, equatorRelativeMaslov.hom.comp
    (TopPair.singularHomologyMap
      (V3.torusProjection (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds i)
      Zₘ 2).hom)

private theorem roundTorusMaslovHom_apply (B : ↥((T).singularHomology Zₘ 2)) :
    roundTorusMaslovHom (E := E) B =
      V3.torusMaslov (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds B := by
  change (∑ i : D, equatorRelativeMaslov.hom.comp
    (TopPair.singularHomologyMap
      (V3.torusProjection (PaperFaithful.torusCoordinates (E := E)) V3.TorusCoordinates_holds i)
      Zₘ 2).hom) B = _
  unfold V3.torusMaslov
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]

private theorem braneDiscWinding_torus (a : Option V2.Label) (ha : V2.decoration a = .torus) :
    TopPair.singularHomologyMap (graphTorusRelabel G a ha) Zₘ 2 ≫
      complexLineSectionWinding (graphBraneDeterminantPairMap G φ a) = roundTorusMaslovHom (E := E) := by
  let n := Fintype.card D
  let f : Fin n ≃ D := (Fintype.equivFin D).symm
  let r := graphTorusRelabel G a ha
  let w := complexLineSectionWinding (graphBraneDeterminantPairMap G φ a)
  let k := potentialTorusRoundPair f
  let k' := potentialTorusComplexPair f
  have hk : k' ≫ k = 𝟙 (T) := potentialTorusComplexRound f
  have hK : Function.Surjective (TopPair.singularHomologyMap k Zₘ 2) := by
    intro B
    refine ⟨TopPair.singularHomologyMap k' Zₘ 2 B, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hk,
      TopPair.singularHomologyMap_id, ModuleCat.id_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro B
  obtain ⟨B', rfl⟩ := hK B
  have hey : TopPair.singularHomologyMap k Zₘ 2 ≫ TopPair.singularHomologyMap r Zₘ 2 ≫ w =
      TopPair.singularHomologyMap k Zₘ 2 ≫ roundTorusMaslovHom (E := E) := by
    apply ModuleCat.hom_ext
    apply (equatorTorusHemisphereBasis n).ext
    intro v
    rw [equatorTorusHemisphereBasis_apply]
    let B₀ := torusHemisphereClass (PaperFaithful.torusCoordinates (E := E))
      V3.TorusCoordinates_holds (f v.1, v.2)
    have hmap : TopPair.singularHomologyMap k Zₘ 2 (hemisphereClass v) = B₀ :=
      potentialTorusRoundPair_hemisphere f (PaperFaithful.torusCoordinates (E := E))
        V3.TorusCoordinates_holds v
    have hval : TopPair.singularHomologyMap r Zₘ 2 B₀ =
        TopPair.singularHomologyMap (graphTorusHemisphere G a ha (f v.1) v.2) Zₘ 2
          complexOrientedDiskClass := by
      simp only [B₀, r, torusHemisphereClass, EquatorDisc.relClass, graphTorusHemisphere,
        TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply]
    change w (TopPair.singularHomologyMap r Zₘ 2
        (TopPair.singularHomologyMap k Zₘ 2 (hemisphereClass v))) =
      roundTorusMaslovHom (E := E) (TopPair.singularHomologyMap k Zₘ 2 (hemisphereClass v))
    rw [hmap, hval, roundTorusMaslovHom_apply]
    exact (graphBraneDeterminantWinding_hemisphere G φ a ha (f v.1) v.2).trans
      (torusMaslov_torusHemisphereClass (PaperFaithful.torusCoordinates (E := E))
        V3.TorusCoordinates_holds (f v.1, v.2)).symm
  exact ConcreteCategory.congr_hom hey B'

/-- The determinant winding on either actual torus decoration equals its fixed Maslov pairing. -/
theorem graphBraneDeterminantWinding_torus (hc : G.Cubic) (a : Option V2.Label)
    (ha : V2.decoration a = .torus) (B : ↥((Pℓ a).singularHomology Zₘ 2)) :
    complexLineSectionWinding (graphBraneDeterminantPairMap G φ a) B =
      PaperFaithful.decoratedMaslov G hc a B := by
  have h := braneDiscWinding_torus G φ a ha
  cases a with
  | none =>
    rw [show graphTorusRelabel G none ha = 𝟙 (T) from TopPair.ofSubsetMap_id _,
      TopPair.singularHomologyMap_id, Category.id_comp] at h
    exact (ConcreteCategory.congr_hom h B).trans (roundTorusMaslovHom_apply B)
  | some a =>
    cases a with
    | torus =>
      rw [show graphTorusRelabel G (some .torus) ha = 𝟙 (T) from TopPair.ofSubsetMap_id _,
        TopPair.singularHomologyMap_id, Category.id_comp] at h
      exact (ConcreteCategory.congr_hom h B).trans (roundTorusMaslovHom_apply B)
    | vertex | edge => cases ha

end DiscComparison

end JainFirst.Unconditional.Polygon.Index
