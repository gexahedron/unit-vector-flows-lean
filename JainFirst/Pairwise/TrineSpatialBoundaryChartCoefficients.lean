module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.Data

/-!
# Genuine time-dependent coefficients in a fixed boundary target chart

The true pushed complex structure varies smoothly in time and position.
The true Hamiltonian field is smooth in the same coordinates. The retained
adapted chart at a fixed boundary time gives its exact standard trace.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "P" => TrineProduct
local notation "A" => (Fin 3 → Vec3)
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₐ" => 𝓘(ℝ, A)
local notation "I𝓌" => 𝓘(ℝ, W)
local notation "σ" => trineProductForm
local notation "i" => trineSpatialInclusion
local notation "ν" => trineSpatialNormalize

local notation "Chart" => PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞

private def trineSpatialChartAmbientDomain (ψ : Chart) : Set A :=
  sphereProductAmbientOpen (Fin 3) ∩ ν ⁻¹' ψ.source

private theorem isOpen_trineSpatialChartAmbientDomain (ψ : Chart) : IsOpen (trineSpatialChartAmbientDomain ψ) :=
  (contMDiffOn_trineSpatialNormalize).continuousOn.isOpen_inter_preimage
    (sphereProductAmbientOpen (Fin 3)).isOpen ψ.open_source

private theorem sphereInclusion_mem_trineSpatialChartAmbientDomain (ψ : Chart) {y : P} (hy : y ∈ ψ.source) :
    i y ∈ trineSpatialChartAmbientDomain ψ :=
  ⟨trineSpatialInclusion_mem_ambientOpen y, by
    change ν (i y) ∈ ψ.source
    rwa [trineSpatialNormalize_inclusion]⟩

private theorem contDiffOn_trineSpatialChartAmbientRead (ψ : Chart) :
    ContDiffOn ℝ ∞ (ψ ∘ ν) (trineSpatialChartAmbientDomain ψ) :=
  (ψ.contMDiffOn.comp ((contMDiffOn_trineSpatialNormalize).mono inter_subset_left)
    (fun _ h ↦ h.2)).contDiffOn

private theorem contDiffOn_trineSpatialChartAmbientWrite (ψ : Chart) :
    ContDiffOn ℝ ∞ (i ∘ ψ.symm) ψ.target :=
  ((contMDiff_trineSpatialInclusion).comp_contMDiffOn ψ.symm.contMDiffOn).contDiffOn

private theorem trineSpatialChartAmbientRead_derivative (ψ : Chart) {y : P} (hy : y ∈ ψ.source)
    (v : TangentSpace Iₛ y) :
    fderiv ℝ (ψ ∘ ν) (i y) (mfderiv Iₛ Iₐ i y v) = mfderiv Iₛ I𝓌 ψ y v := by
  have hdom := sphereInclusion_mem_trineSpatialChartAmbientDomain ψ hy
  have hd := (contDiffOn_trineSpatialChartAmbientRead ψ).differentiableOn (by simp) _ hdom
  have hu := (isOpen_trineSpatialChartAmbientDomain ψ).mem_nhds hdom
  have hi := (contMDiff_trineSpatialInclusion).mdifferentiableAt (x := y) (by simp)
  have hc := mfderiv_comp y (hd.differentiableAt hu).mdifferentiableAt hi
  rw [mfderiv_eq_fderiv] at hc
  have hEq : (ψ ∘ ν) ∘ i = ψ := by
    funext z
    simp only [Function.comp_apply, trineSpatialNormalize_inclusion]
  rw [hEq] at hc
  exact (DFunLike.congr_fun hc v).symm

private theorem trineSpatialChartAmbientWrite_derivative (ψ : Chart) {z : W} (hz : z ∈ ψ.target) (v : W) :
    fderiv ℝ (i ∘ ψ.symm) z v =
      mfderiv Iₛ Iₐ i (ψ.symm z) (mfderiv I𝓌 Iₛ ψ.symm z v) := by
  have hs := ((ψ.symm.contMDiffOn z hz).contMDiffAt (ψ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := (contMDiff_trineSpatialInclusion).mdifferentiableAt (x := ψ.symm z) (by simp)
  have h := mfderiv_comp z hi hs
  rw [mfderiv_eq_fderiv] at h
  exact DFunLike.congr_fun h v

/-- The literal target chart pushforward of the actual family at each time. -/
@[expose] def trineSpatialChartPrincipal (ψ : Chart) (B : StripData (I := Iₛ) σ) (z : ℝ × W) : W →L[ℝ] W :=
  (B.complexStructure.freeze z.1).chartPushforward ψ.toOpenPartialHomeomorph z.2

/-- The actual time-dependent Hamiltonian vector field in the same target chart. -/
@[expose] def trineSpatialChartHamiltonian (ψ : Chart) (B : StripData trineProductForm)
    (z : ℝ × W) : W :=
  mfderiv Iₛ I𝓌 ψ (ψ.symm z.2) (chordVectorField B z.1 (ψ.symm z.2))

theorem contDiffOn_trineSpatialChartPrincipal (ψ : Chart) (B : StripData (I := Iₛ) σ) :
    ContDiffOn ℝ ∞ (trineSpatialChartPrincipal ψ B) (univ ×ˢ ψ.target) := by
  let S : Set (ℝ × W) := univ ×ˢ ψ.target
  let y : W → A := i ∘ ψ.symm
  let U := trineSpatialChartAmbientDomain ψ
  have hy := contDiffOn_trineSpatialChartAmbientWrite ψ
  have hRead := (contDiffOn_trineSpatialChartAmbientRead ψ).fderiv_of_isOpen
    (isOpen_trineSpatialChartAmbientDomain ψ) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hWrite := hy.fderiv_of_isOpen ψ.open_target (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hm : MapsTo y ψ.target U :=
    fun z hz ↦ sphereInclusion_mem_trineSpatialChartAmbientDomain ψ (ψ.map_target hz)
  have hp : MapsTo (Prod.snd : ℝ × W → W) S ψ.target := fun _ hz ↦ hz.2
  have hl := (hRead.comp hy hm).comp contDiff_snd.contDiffOn hp
  have hr := hWrite.comp contDiff_snd.contDiffOn hp
  have hProj : ContDiffOn ℝ ∞ (fun z : ℝ × W ↦ (z.1, y z.2)) S :=
    contDiff_fst.contDiffOn.prodMk (hy.comp contDiff_snd.contDiffOn hp)
  have hj := (contDiffOn_trineSpatialAmbientComplex B).comp hProj
    (fun z hz ↦ ⟨mem_univ _, trineSpatialInclusion_mem_ambientOpen (ψ.symm z.2)⟩)
  refine (hl.clm_comp (hj.clm_comp hr)).congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  let x := ψ.symm z.2
  let u : TangentSpace Iₛ x := mfderiv I𝓌 Iₛ ψ.symm z.2 v
  let J := B.complexStructure.tangentEndomorphism (z.1, x)
  let R := fderiv ℝ (ψ ∘ ν) (i x)
  let L : TangentSpace Iₛ x →L[ℝ] A := mfderiv Iₛ Iₐ i x
  let H := trineSpatialAmbientComplex B (z.1, i x)
  have hleft : trineSpatialChartPrincipal ψ B z v = mfderiv Iₛ I𝓌 ψ x (J u) := by
    rw [trineSpatialChartPrincipal, ContMDiffAlmostComplexStructure.chartPushforward_apply]
    exact congrArg (mfderiv Iₛ I𝓌 ψ x) (B.complexStructure.freeze_apply z.1 x u)
  have hwrite : fderiv ℝ (i ∘ ψ.symm) z.2 v = L u :=
    trineSpatialChartAmbientWrite_derivative ψ hz.2 v
  have hinner : H (L u) = L (J u) :=
    trineSpatialAmbientComplex_inclusion B z.1 x u
  have hread : R (L (J u)) = mfderiv Iₛ I𝓌 ψ x (J u) :=
    trineSpatialChartAmbientRead_derivative ψ (ψ.map_target hz.2) (J u)
  change trineSpatialChartPrincipal ψ B z v = R (H (fderiv ℝ (i ∘ ψ.symm) z.2 v))
  exact hleft.trans (hread.symm.trans ((congrArg R hinner.symm).trans (congrArg (R ∘ H) hwrite.symm)))

theorem contDiffOn_trineSpatialChartHamiltonian (ψ : Chart) (B : StripData trineProductForm) :
    ContDiffOn ℝ ∞ (trineSpatialChartHamiltonian ψ B) (univ ×ˢ ψ.target) := by
  let y : W → A := i ∘ ψ.symm
  have hy := contDiffOn_trineSpatialChartAmbientWrite ψ
  have hRead := (contDiffOn_trineSpatialChartAmbientRead ψ).fderiv_of_isOpen
    (isOpen_trineSpatialChartAmbientDomain ψ) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hm : MapsTo y ψ.target (trineSpatialChartAmbientDomain ψ) :=
    fun z hz ↦ sphereInclusion_mem_trineSpatialChartAmbientDomain ψ (ψ.map_target hz)
  have hp : MapsTo (Prod.snd : ℝ × W → W) (univ ×ˢ ψ.target) ψ.target := fun _ hz ↦ hz.2
  have hLeft := (hRead.comp hy hm).comp contDiff_snd.contDiffOn hp
  have hProj : ContDiffOn ℝ ∞ (fun z : ℝ × W ↦ (z.1, y z.2)) (univ ×ˢ ψ.target) :=
    contDiff_fst.contDiffOn.prodMk (hy.comp contDiff_snd.contDiffOn hp)
  have hField := (contDiffOn_trineSpatialAmbientHamiltonian B).comp hProj
    (fun z _ ↦ ⟨mem_univ _, trineSpatialInclusion_mem_ambientOpen (ψ.symm z.2)⟩)
  refine (hLeft.clm_apply hField).congr ?_
  intro z hz
  let x := ψ.symm z.2
  let v := chordVectorField B z.1 x
  let R := fderiv ℝ (ψ ∘ ν) (i x)
  let L : TangentSpace Iₛ x →L[ℝ] A := mfderiv Iₛ Iₐ i x
  have hX : trineSpatialAmbientHamiltonian B (z.1, i x) = L v :=
    trineSpatialAmbientHamiltonian_inclusion B z.1 x
  have hR : R (L v) = mfderiv Iₛ I𝓌 ψ x v :=
    trineSpatialChartAmbientRead_derivative ψ (ψ.map_target hz.2) v
  exact hR.symm.trans (congrArg R hX.symm)

/-- The jointly smooth physical right side of the coordinate equation. -/
theorem contDiffOn_trineSpatialChartHamiltonianRHS (ψ : Chart) (B : StripData trineProductForm) :
    ContDiffOn ℝ ∞
      (fun z : ℝ × W ↦ trineSpatialChartPrincipal ψ B z (trineSpatialChartHamiltonian ψ B z))
      (univ ×ˢ ψ.target) :=
  (contDiffOn_trineSpatialChartPrincipal ψ B).clm_apply
    (contDiffOn_trineSpatialChartHamiltonian ψ B)

/-- Exact conjugation gives the almost-complex identity on the chart domain. -/
theorem trineSpatialChartPrincipal_sq (ψ : Chart) (B : StripData trineProductForm)
    (z : ℝ × W) (hz : z.2 ∈ ψ.target) :
    trineSpatialChartPrincipal ψ B z * trineSpatialChartPrincipal ψ B z = -1 := by
  apply ContinuousLinearMap.ext
  intro v
  exact (B.complexStructure.freeze z.1).chartPushforward_apply_chartPushforward_apply
    ψ.toOpenPartialHomeomorph hz (ψ.mdifferentiableAt (by simp) (ψ.map_target hz))
    (ψ.symm.mdifferentiableAt (by simp) hz) v

/-- The actual native trine and equator have adapted charts for every
frozen compatible structure, at every boundary point. -/
theorem exists_trineSpatialBoundary_adaptedChart (B : StripData trineProductForm)
    (side : Bool) (t : ℝ) (y : P) (hy : y ∈ (trineArcBrane side).support) :
    ∃ ψ : PartialDiffeomorph Iₛ
        𝓘(ℝ, (Fin 3 → ℝ) × (Fin 3 → ℝ)) P ((Fin 3 → ℝ) × (Fin 3 → ℝ)) ∞,
      y ∈ ψ.source ∧ IsAdaptedChart (B.complexStructure.freeze t)
        (trineArcBrane side).support ψ.toOpenPartialHomeomorph := by
  let brane := trineArcBrane side
  let J := B.complexStructure.freeze t
  let : IsManifold brane.model ∞ brane.carrier := trineArcBrane_isManifold side
  let : brane.model.Boundaryless := trineArcBrane_boundaryless side
  have hLag := trineArcBrane_lagrangian side
  have hTR : IsTotallyRealEmbedding brane.model Iₛ ∞ J.almostComplexStructureAt brane.embedding := by
    apply hLag.isTotallyRealEmbedding_of_finrank
      (by simp [trineArcBrane, Module.finrank_prod])
    intro x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    have hF : (J.toEndomorphism (brane.embedding x)).toLinearMap v =
        B.complexStructure.tangentEndomorphism (t, brane.embedding x) v :=
      B.complexStructure.freeze_apply t (brane.embedding x) v
    change (0 : ℝ) < trineProductForm.eval₂ (brane.embedding x) v
      ((J.toEndomorphism (brane.embedding x)).toLinearMap v)
    rw [hF]
    exact B.tame t (brane.embedding x) v hv
  obtain ⟨x, hx⟩ := hy
  obtain ⟨ψ, e, he, ht, hinv, hmem, hsrc, had⟩ :=
    hTR.exists_adaptedChart (by simp) (by simp) x
  let c : PartialDiffeomorph Iₛ 𝓘(ℝ, brane.modelSpace × brane.modelSpace) P
      (brane.modelSpace × brane.modelSpace) ∞ :=
    { ψ with contMDiffOn_toFun := had.contMDiffOn
             contMDiffOn_invFun := had.contMDiffOn_symm }
  exact ⟨c, hx ▸ hmem, had⟩

/-- In the adapted chart at a boundary time, the true coefficient equals
the standard complex structure on the actual zero section. -/
theorem trineSpatialChartPrincipal_adapted_zero {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, F × F) P (F × F) ∞)
    (B : StripData trineProductForm) (t : ℝ) {L : Set P}
    (had : IsAdaptedChart (B.complexStructure.freeze t) L ψ.toOpenPartialHomeomorph)
    {z : F × F} (hz : z ∈ ψ.target) (hzero : z.2 = 0) :
    trineSpatialChartPrincipal ψ B (t, z) =
      (-ContinuousLinearMap.snd ℝ F F).prod (ContinuousLinearMap.fst ℝ F F) :=
  had.chartPushforward_of_snd_eq_zero z hz hzero

/-- The actual boundary image in an adapted chart lies in its literal
zero section. -/
theorem trineSpatialChart_adapted_trace {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, F × F) P (F × F) ∞)
    (B : StripData trineProductForm) (t : ℝ) {L : Set P}
    (had : IsAdaptedChart (B.complexStructure.freeze t) L ψ.toOpenPartialHomeomorph)
    {y : P} (hy : y ∈ ψ.source) (hL : y ∈ L) : (ψ y).2 = 0 :=
  (had.isImage hy).2 hL

end JainFirst.Pairwise.TrineAmbient
