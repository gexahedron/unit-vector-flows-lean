module

public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.Data

/-!
# Genuine time-dependent coefficients in a fixed boundary target chart

The true pushed complex structure varies smoothly in time and position.
The true height field is smooth in the same coordinates. The retained
adapted chart at a fixed boundary time gives its exact standard trace.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {D W : Type} [Fintype D] [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "P" => (D → UnitSphere)
local notation "A" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "I𝓌" => 𝓘(ℝ, W)
local notation "σ" => sphereProductForm D
local notation "i" => sphereProductInclusion D
local notation "ν" => sphereProductNormalize D

local notation "Chart" => PartialDiffeomorph (sphereProductModel D) 𝓘(ℝ, W) (D → UnitSphere) W ∞

private def roundSpatialChartAmbientDomain (ψ : Chart) : Set A :=
  sphereProductAmbientOpen D ∩ ν ⁻¹' ψ.source

private theorem isOpen_roundSpatialChartAmbientDomain (ψ : Chart) : IsOpen (roundSpatialChartAmbientDomain ψ) :=
  (contMDiffOn_sphereProductNormalize D).continuousOn.isOpen_inter_preimage
    (sphereProductAmbientOpen D).isOpen ψ.open_source

private theorem sphereInclusion_mem_roundSpatialChartAmbientDomain (ψ : Chart) {y : P} (hy : y ∈ ψ.source) :
    i y ∈ roundSpatialChartAmbientDomain ψ :=
  ⟨sphereProductInclusion_mem_ambientOpen D y, by
    change ν (i y) ∈ ψ.source
    rwa [sphereProductNormalize_inclusion]⟩

private theorem contDiffOn_roundSpatialChartAmbientRead (ψ : Chart) :
    ContDiffOn ℝ ∞ (ψ ∘ ν) (roundSpatialChartAmbientDomain ψ) :=
  (ψ.contMDiffOn.comp ((contMDiffOn_sphereProductNormalize D).mono inter_subset_left)
    (fun _ h ↦ h.2)).contDiffOn

private theorem contDiffOn_roundSpatialChartAmbientWrite (ψ : Chart) :
    ContDiffOn ℝ ∞ (i ∘ ψ.symm) ψ.target :=
  ((sphereProductInclusion_contMDiff D).comp_contMDiffOn ψ.symm.contMDiffOn).contDiffOn

private theorem roundSpatialChartAmbientRead_derivative (ψ : Chart) {y : P} (hy : y ∈ ψ.source)
    (v : TangentSpace Iₛ y) :
    fderiv ℝ (ψ ∘ ν) (i y) (mfderiv Iₛ Iₐ i y v) = mfderiv Iₛ I𝓌 ψ y v := by
  have hdom := sphereInclusion_mem_roundSpatialChartAmbientDomain ψ hy
  have hd := (contDiffOn_roundSpatialChartAmbientRead ψ).differentiableOn (by simp) _ hdom
  have hu := (isOpen_roundSpatialChartAmbientDomain ψ).mem_nhds hdom
  have hi := (sphereProductInclusion_contMDiff D).mdifferentiableAt (x := y) (by simp)
  have hc := mfderiv_comp y (hd.differentiableAt hu).mdifferentiableAt hi
  rw [mfderiv_eq_fderiv] at hc
  have hEq : (ψ ∘ ν) ∘ i = ψ := by
    funext z
    simp only [Function.comp_apply, sphereProductNormalize_inclusion]
  rw [hEq] at hc
  exact (DFunLike.congr_fun hc v).symm

private theorem roundSpatialChartAmbientWrite_derivative (ψ : Chart) {z : W} (hz : z ∈ ψ.target) (v : W) :
    fderiv ℝ (i ∘ ψ.symm) z v =
      mfderiv Iₛ Iₐ i (ψ.symm z) (mfderiv I𝓌 Iₛ ψ.symm z v) := by
  have hs := ((ψ.symm.contMDiffOn z hz).contMDiffAt (ψ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := (sphereProductInclusion_contMDiff D).mdifferentiableAt (x := ψ.symm z) (by simp)
  have h := mfderiv_comp z hi hs
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- The literal target chart pushforward of the actual family at each time. -/
@[expose] def roundSpatialChartPrincipal (ψ : Chart) (B : StripData (I := Iₛ) σ) (z : ℝ × W) : W →L[ℝ] W :=
  (B.complexStructure.freeze z.1).chartPushforward ψ.toOpenPartialHomeomorph z.2

/-- The literal target derivative applied to the actual height field. -/
@[expose] def roundSpatialChartHeightField (ψ : Chart) (a : A) (z : W) : W :=
  mfderiv Iₛ I𝓌 ψ (ψ.symm z)
    ((σ).hamiltonianVectorField (sphereProductHeight a) (ψ.symm z))

theorem contDiffOn_roundSpatialChartPrincipal (ψ : Chart) (B : StripData (I := Iₛ) σ) :
    ContDiffOn ℝ ∞ (roundSpatialChartPrincipal ψ B) (univ ×ˢ ψ.target) := by
  let S : Set (ℝ × W) := univ ×ˢ ψ.target
  let y : W → A := i ∘ ψ.symm
  let U := roundSpatialChartAmbientDomain ψ
  have hy := contDiffOn_roundSpatialChartAmbientWrite ψ
  have hRead := (contDiffOn_roundSpatialChartAmbientRead ψ).fderiv_of_isOpen
    (isOpen_roundSpatialChartAmbientDomain ψ) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hWrite := hy.fderiv_of_isOpen ψ.open_target (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hm : MapsTo y ψ.target U :=
    fun z hz ↦ sphereInclusion_mem_roundSpatialChartAmbientDomain ψ (ψ.map_target hz)
  have hp : MapsTo (Prod.snd : ℝ × W → W) S ψ.target := fun _ hz ↦ hz.2
  have hl := (hRead.comp hy hm).comp contDiff_snd.contDiffOn hp
  have hr := hWrite.comp contDiff_snd.contDiffOn hp
  have hProj : ContDiffOn ℝ ∞ (fun z : ℝ × W ↦ (z.1, y z.2)) S :=
    contDiff_fst.contDiffOn.prodMk (hy.comp contDiff_snd.contDiffOn hp)
  have hj := (contDiffOn_roundSpatialAmbientStructure D B.complexStructure).comp hProj
    (fun z hz ↦ ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen D (ψ.symm z.2)⟩)
  refine (hl.clm_comp (hj.clm_comp hr)).congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  let x := ψ.symm z.2
  let u : TangentSpace Iₛ x := mfderiv I𝓌 Iₛ ψ.symm z.2 v
  let J := B.complexStructure.tangentEndomorphism (z.1, x)
  let R := fderiv ℝ (ψ ∘ ν) (i x)
  let L : TangentSpace Iₛ x →L[ℝ] A := mfderiv Iₛ Iₐ i x
  let H := roundSpatialAmbientStructure D B.complexStructure (z.1, i x)
  have hleft : roundSpatialChartPrincipal ψ B z v = mfderiv Iₛ I𝓌 ψ x (J u) := by
    rw [roundSpatialChartPrincipal, ContMDiffAlmostComplexStructure.chartPushforward_apply]
    exact congrArg (mfderiv Iₛ I𝓌 ψ x) (B.complexStructure.freeze_apply z.1 x u)
  have hwrite : fderiv ℝ (i ∘ ψ.symm) z.2 v = L u :=
    roundSpatialChartAmbientWrite_derivative ψ hz.2 v
  have hinner : H (L u) = L (J u) :=
    roundSpatialAmbientStructure_apply_inclusion D B.complexStructure z.1 x u
  have hread : R (L (J u)) = mfderiv Iₛ I𝓌 ψ x (J u) :=
    roundSpatialChartAmbientRead_derivative ψ (ψ.map_target hz.2) (J u)
  change roundSpatialChartPrincipal ψ B z v = R (H (fderiv ℝ (i ∘ ψ.symm) z.2 v))
  exact hleft.trans (hread.symm.trans ((congrArg R hinner.symm).trans (congrArg (R ∘ H) hwrite.symm)))

theorem contDiffOn_roundSpatialChartHeightField (ψ : Chart) (a : A) :
    ContDiffOn ℝ ∞ (roundSpatialChartHeightField ψ a) ψ.target := by
  let y : W → A := i ∘ ψ.symm
  have hy := contDiffOn_roundSpatialChartAmbientWrite ψ
  have hRead := (contDiffOn_roundSpatialChartAmbientRead ψ).fderiv_of_isOpen
    (isOpen_roundSpatialChartAmbientDomain ψ) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hm : MapsTo y ψ.target (roundSpatialChartAmbientDomain ψ) :=
    fun z hz ↦ sphereInclusion_mem_roundSpatialChartAmbientDomain ψ (ψ.map_target hz)
  refine ((hRead.comp hy hm).clm_apply ((spatialAmbientHeightField D a).contDiff.comp_contDiffOn hy)).congr ?_
  intro z hz
  let x := ψ.symm z
  let v := (σ).hamiltonianVectorField (sphereProductHeight a) x
  let R := fderiv ℝ (ψ ∘ ν) (i x)
  let L : TangentSpace Iₛ x →L[ℝ] A := mfderiv Iₛ Iₐ i x
  have hX : spatialAmbientHeightField D a (i x) = L v := spatialAmbientHeightField_eq D a x
  have hR : R (L v) = mfderiv Iₛ I𝓌 ψ x v :=
    roundSpatialChartAmbientRead_derivative ψ (ψ.map_target hz) v
  exact hR.symm.trans (congrArg R hX.symm)

/-- The jointly smooth actual right side of the coordinate equation
`∂s u + J ∂t u = J X_H`. -/
theorem contDiffOn_roundSpatialChartHamiltonianRHS (ψ : Chart)
    (B : StripData (I := Iₛ) σ) (a : A) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × W ↦ roundSpatialChartPrincipal ψ B z (roundSpatialChartHeightField ψ a z.2))
      (univ ×ˢ ψ.target) :=
  (contDiffOn_roundSpatialChartPrincipal ψ B).clm_apply
    ((contDiffOn_roundSpatialChartHeightField ψ a).comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2))

/-- On the genuine target domain the pushed structure is the exact
conjugation by the chart differential, hence its square is minus one. -/
theorem roundSpatialChartPrincipal_sq (ψ : Chart) (B : StripData (I := Iₛ) σ)
    (z : ℝ × W) (hz : z.2 ∈ ψ.target) :
    roundSpatialChartPrincipal ψ B z * roundSpatialChartPrincipal ψ B z = -1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (B.complexStructure.freeze z.1).chartPushforward_apply_chartPushforward_apply
    ψ.toOpenPartialHomeomorph hz (ψ.mdifferentiableAt (by simp) (ψ.map_target hz))
    (ψ.symm.mdifferentiableAt (by simp) hz) v

/-- In the adapted chart at a boundary time, the true coefficient equals
the standard complex structure on the actual zero section. -/
theorem roundSpatialChartPrincipal_adapted_zero {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, F × F) P (F × F) ∞)
    (B : StripData (I := Iₛ) σ) (t : ℝ) {L : Set P}
    (had : IsAdaptedChart (B.complexStructure.freeze t) L ψ.toOpenPartialHomeomorph)
    {z : F × F} (hz : z ∈ ψ.target) (hzero : z.2 = 0) :
    roundSpatialChartPrincipal ψ B (t, z) =
      (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) :=
  had.chartPushforward_of_snd_eq_zero z hz hzero

/-- The actual boundary image in an adapted chart lies in its literal
zero section. -/
theorem roundSpatialChart_adapted_trace {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, F × F) P (F × F) ∞)
    (B : StripData (I := Iₛ) σ) (t : ℝ) {L : Set P}
    (had : IsAdaptedChart (B.complexStructure.freeze t) L ψ.toOpenPartialHomeomorph)
    {y : P} (hy : y ∈ ψ.source) (hL : y ∈ L) : (ψ y).2 = 0 :=
  (had.isImage hy).2 hL

end JainFirst.Floer.V4
