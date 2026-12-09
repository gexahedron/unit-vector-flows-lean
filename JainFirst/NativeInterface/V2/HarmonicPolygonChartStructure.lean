module

public import JainFirst.NativeInterface.V2.HarmonicBlockAmbientTarget
public import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryChartCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryChartCoefficients
import all JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-! The actual source-dependent almost complex structure in a fixed
boundary chart of the sphere product. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2400000

variable {D W O : Type} [Fintype D] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "B" => (Fin (n-2) → ℝ)
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "I𝓌" => 𝓘(ℝ,W)
local notation "Chart" => PartialDiffeomorph Iₛ I𝓌 P W ∞
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ν" => sphereProductNormalize D

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  (pair : O → O → StripData form) (X : Fin (n + 1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel D) (D → UnitSphere)) (hJ : form.Compatible J)

@[expose] def harmonicPolygonChartStructure
    (hn : 2 ≤ n) (d₀ : NormalizedDomain n)
    (pair : O → O → StripData form) (X : Fin (n + 1) → O)
    (J : SmoothAlmostComplexStructure (sphereProductModel D) (D → UnitSphere)) (hJ : form.Compatible J)
    (ψ : Chart) (q : (B × ℂ) × W) : W →L[ℝ] W :=
  (harmonicBlockTransportedStructure hn d₀ pair J hJ X q.1).chartPushforward ψ.toOpenPartialHomeomorph q.2

theorem contDiffOn_harmonicPolygonChartStructure (ψ : Chart) :
    ContDiffOn ℝ ∞ (harmonicPolygonChartStructure hn d₀ pair X J hJ ψ)
      (harmonicBlockCoefficientGuard hn d₀ δ ×ˢ ψ.target) := by
  let S := harmonicBlockCoefficientGuard hn d₀ δ ×ˢ ψ.target
  let y : W → Raw := (ι) ∘ ψ.symm
  let U := roundSpatialChartAmbientDomain ψ
  have hy := contDiffOn_roundSpatialChartAmbientWrite ψ
  have hRead := (contDiffOn_roundSpatialChartAmbientRead ψ).fderiv_of_isOpen
    (isOpen_roundSpatialChartAmbientDomain ψ) (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hWrite := hy.fderiv_of_isOpen ψ.open_target (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
  have hm : MapsTo y ψ.target U := fun z hz ↦ sphereInclusion_mem_roundSpatialChartAmbientDomain ψ (ψ.map_target hz)
  have hp : MapsTo (Prod.snd : (B × ℂ) × W → W) S ψ.target := fun _ h ↦ h.2
  have hL := (hRead.comp hy hm).comp contDiffOn_snd hp
  have hR := hWrite.comp contDiffOn_snd hp
  have hp' : ContDiffOn ℝ ∞ (fun z : (B × ℂ) × W ↦ (z.1,y z.2)) S :=
    contDiffOn_fst.prodMk (hy.comp contDiffOn_snd hp)
  have hA := (harmonicBlockAmbientStructure_contDiffOn D hn d₀ δ pair X J hJ).comp hp'
    (fun q hq ↦ ⟨hq.1,sphereProductInclusion_mem_ambientOpen D (ψ.symm q.2)⟩)
  refine (hL.clm_comp (hA.clm_comp hR)).congr ?_
  intro q hq
  apply ContinuousLinearMap.ext
  intro v
  let x := ψ.symm q.2
  let tangent := mfderiv I𝓌 Iₛ ψ.symm q.2 v
  let j := (harmonicBlockTransportedStructure hn d₀ pair J hJ X q.1).toEndomorphism x
  let R := fderiv ℝ (ψ ∘ (ν)) ((ι) x)
  let L := mfderiv Iₛ Iᵣ (ι) x
  let A := harmonicBlockAmbientStructure D hn d₀ pair X J hJ (q.1,(ι) x)
  have hr : fderiv ℝ y q.2 v = L tangent :=
    roundSpatialChartAmbientWrite_derivative ψ hq.2 v
  have ha : A (L tangent) = L (j tangent) :=
    harmonicBlockAmbientStructure_apply_inclusion D hn d₀ pair X J hJ q.1 x tangent
  have hl : R (L (j tangent)) = mfderiv Iₛ I𝓌 ψ x (j tangent) :=
    roundSpatialChartAmbientRead_derivative ψ (ψ.map_target hq.2) (j tangent)
  change harmonicPolygonChartStructure hn d₀ pair X J hJ ψ q v = R (A (fderiv ℝ y q.2 v))
  rw [hr,ha,hl]
  rfl

end JainFirst.NativeInterface.V2
