module

public import JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Pairwise.TrineArcFrameBounds
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all TauCeti.Geometry.Manifold.Instances.Sphere

/-! The literal four-round-sphere target has a smooth ambient radial
retraction with an isometric inclusion differential in its native norms. -/

public noncomputable section

open Function Manifold Metric Set TauCeti TopologicalSpace
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open JainFirst.Pairwise.TrineAmbient
  (trineInclusion trineInclusion_contMDiff norm_mvfderiv_trineInclusion)
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

local notation "M" => (TrineProduct × UnitSphere)
local notation "A₃" => (Vec3 × (Vec3 × Vec3))
local notation "A" => (A₃ × Vec3)
local notation "I" => triangleModel.prod (𝓡 2)
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "Iₐ₃" => 𝓘(ℝ, A₃)
local notation "Iᵥ" => 𝓘(ℝ, Vec3)
local notation "inc₁" => (Subtype.val : UnitSphere → Vec3)

private theorem hModel₄ : ModelWithCorners.prod Iₐ₃ Iᵥ = Iₐ :=
  (modelWithCornersSelf_prod (𝕜 := ℝ) (E := A₃) (F := Vec3)).symm

private theorem hChart₄ : prodChartedSpace A₃ A₃ Vec3 Vec3 = chartedSpaceSelf A :=
  chartedSpaceSelf_prod

/-- The literal ordered inclusion of the trine ambient product and its
extra genuine round sphere into the four Euclidean factors. -/
def roundDiscHamiltonianRoundInclusion : M → A :=
  Prod.map trineInclusion inc₁

theorem contMDiff_roundDiscHamiltonianRoundInclusion :
    ContMDiff I Iₐ ∞ roundDiscHamiltonianRoundInclusion := by
  have h : ContMDiff (𝓡 2) Iᵥ ∞ inc₁ := contMDiff_coe_sphere
  simpa +instances only [roundDiscHamiltonianRoundInclusion, hModel₄, hChart₄] using
    trineInclusion_contMDiff.prodMap h

/-- The actual target tangent operator norm is the ambient Euclidean
max-product norm of the tangent vector, at every round target point. -/
theorem norm_mvfderiv_roundDiscHamiltonianRoundInclusion
    (x : M) (v : TangentSpace I x) :
    ‖mvfderiv I roundDiscHamiltonianRoundInclusion x v‖ = ‖tangentSpaceCastModel I x v‖ := by
  let fstL := ContinuousLinearMap.fst ℝ A₃ Vec3
  let sndL := ContinuousLinearMap.snd ℝ A₃ Vec3
  have hι := (contMDiff_roundDiscHamiltonianRoundInclusion x).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp_apply x fstL.differentiableAt.mdifferentiableAt hι v
  have h₂ := mfderiv_comp_apply x sndL.differentiableAt.mdifferentiableAt hι v
  have he₁ : (fstL : A → A₃) ∘ roundDiscHamiltonianRoundInclusion =
      trineInclusion ∘ Prod.fst := rfl
  have he₂ : (sndL : A → Vec3) ∘ roundDiscHamiltonianRoundInclusion = inc₁ ∘ Prod.snd := rfl
  rw [he₁, ContinuousLinearMap.mfderiv_eq] at h₁
  rw [he₂, ContinuousLinearMap.mfderiv_eq] at h₂
  have hF := mfderiv_comp_apply x ((trineInclusion_contMDiff x.1).mdifferentiableAt (by simp))
    mdifferentiableAt_fst v
  have hc : ContMDiff (𝓡 2) Iᵥ ∞ inc₁ := contMDiff_coe_sphere
  have hS := mfderiv_comp_apply x ((hc x.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd v
  rw [mfderiv_fst] at hF
  rw [mfderiv_snd] at hS
  have he : mvfderiv I roundDiscHamiltonianRoundInclusion x v =
      (mvfderiv triangleModel trineInclusion x.1 v.1, mvfderiv (𝓡 2) inc₁ x.2 v.2) :=
    Prod.ext (h₁.symm.trans hF) (h₂.symm.trans hS)
  rw [he]
  change max ‖mvfderiv triangleModel trineInclusion x.1 v.1‖
      ‖mvfderiv (𝓡 2) inc₁ x.2 v.2‖ =
    max ‖tangentSpaceCastModel triangleModel x.1 v.1‖ ‖tangentSpaceCastModel (𝓡 2) x.2 v.2‖
  rw [norm_mvfderiv_trineInclusion, Floer.V4.norm_mvfderiv_unitSphere_coe]

private abbrev O : Opens Vec3 := ⟨{0}ᶜ, isOpen_compl_singleton⟩

private def radOpen (x : O) : UnitSphere :=
  ⟨NormedSpace.normalize (x : Vec3),
    mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize x.property)⟩

private def rad : Vec3 → UnitSphere :=
  Function.extend (Subtype.val : O → Vec3) radOpen
    (fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩)

private theorem contMDiffOn_rad : ContMDiffOn Iᵥ (𝓡 2) ∞ rad (O : Set Vec3) := by
  have h : ContMDiff Iᵥ (𝓡 2) ∞ radOpen :=
    TauCeti.contMDiff_normalize_compl_zero.codRestrict_sphere
      (fun x ↦ mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize x.property))
  intro x hx
  exact ((h ⟨x, hx⟩).extend_subtypeVal
    (fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩)).contMDiffWithinAt

private theorem rad_sphere (x : UnitSphere) : rad (x : Vec3) = x := by
  let y : O := ⟨(x : Vec3), ne_zero_of_mem_unit_sphere x⟩
  have h := Subtype.val_injective.extend_apply radOpen
    (fun _ ↦ (⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩ : UnitSphere)) y
  change rad (x : Vec3) = radOpen y at h
  exact h.trans (Subtype.ext (NormedSpace.normalize_eq_self_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp x.property)))

/-- The exact open neighbourhood on which all four ambient coordinates
admit their literal smooth radial normalizations. -/
def roundDiscHamiltonianRoundAmbientOpen : Set A :=
  ((O : Set Vec3) ×ˢ ((O : Set Vec3) ×ˢ (O : Set Vec3))) ×ˢ (O : Set Vec3)

theorem isOpen_roundDiscHamiltonianRoundAmbientOpen :
    IsOpen roundDiscHamiltonianRoundAmbientOpen :=
  (O.isOpen.prod (O.isOpen.prod O.isOpen)).prod O.isOpen

def roundDiscHamiltonianRoundNormalize : A → M :=
  Prod.map (Prod.map rad (Prod.map rad rad)) rad

theorem contMDiffOn_roundDiscHamiltonianRoundNormalize :
    ContMDiffOn Iₐ I ∞ roundDiscHamiltonianRoundNormalize roundDiscHamiltonianRoundAmbientOpen := by
  let f := ContinuousLinearMap.fst ℝ A₃ Vec3
  let g := ContinuousLinearMap.snd ℝ A₃ Vec3
  let a := (ContinuousLinearMap.fst ℝ Vec3 (Vec3 × Vec3)).comp f
  let p := (ContinuousLinearMap.snd ℝ Vec3 (Vec3 × Vec3)).comp f
  let b := (ContinuousLinearMap.fst ℝ Vec3 Vec3).comp p
  let c := (ContinuousLinearMap.snd ℝ Vec3 Vec3).comp p
  have hA := contMDiffOn_rad.comp a.contDiff.contMDiff.contMDiffOn
    (show MapsTo a roundDiscHamiltonianRoundAmbientOpen O from fun _ hx ↦ hx.1.1)
  have hB := contMDiffOn_rad.comp b.contDiff.contMDiff.contMDiffOn
    (show MapsTo b roundDiscHamiltonianRoundAmbientOpen O from fun _ hx ↦ hx.1.2.1)
  have hC := contMDiffOn_rad.comp c.contDiff.contMDiff.contMDiffOn
    (show MapsTo c roundDiscHamiltonianRoundAmbientOpen O from fun _ hx ↦ hx.1.2.2)
  have hD := contMDiffOn_rad.comp g.contDiff.contMDiff.contMDiffOn
    (show MapsTo g roundDiscHamiltonianRoundAmbientOpen O from fun _ hx ↦ hx.2)
  exact (hA.prodMk (hB.prodMk hC)).prodMk hD

theorem roundDiscHamiltonianRoundInclusion_mem (x : M) :
    roundDiscHamiltonianRoundInclusion x ∈ roundDiscHamiltonianRoundAmbientOpen :=
  ⟨⟨ne_zero_of_mem_unit_sphere x.1.1,
     ne_zero_of_mem_unit_sphere x.1.2.1, ne_zero_of_mem_unit_sphere x.1.2.2⟩,
   ne_zero_of_mem_unit_sphere x.2⟩

theorem roundDiscHamiltonianRoundNormalize_inclusion (x : M) :
    roundDiscHamiltonianRoundNormalize (roundDiscHamiltonianRoundInclusion x) = x :=
  Prod.ext (Prod.ext (rad_sphere x.1.1) (Prod.ext (rad_sphere x.1.2.1) (rad_sphere x.1.2.2)))
    (rad_sphere x.2)

end JainFirst.NativeInterface.V2
