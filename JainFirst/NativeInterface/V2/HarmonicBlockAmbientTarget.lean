module

public import JainFirst.NativeInterface.V2.HarmonicBlockResidualFeatures
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure

/-! Literal moving polygon perturbations in the real sphere-product coordinates. -/

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {n : ℕ} (D : Type) [Fintype D] (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "Pₛ" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵣ" => 𝓘(ℝ, Raw)
local notation "S" => ((Fin (n-2) → ℝ) × ℂ)
local notation "W" => (S × Raw)
local notation "V" => ((sphereProductAmbientOpen D : Set Raw))

variable {O : Type} {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  (P : O → O → StripData form) (X : Fin (n+1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel D) (D → UnitSphere)) (hJ : form.Compatible J)

/-- Exact Hamiltonian vector after applying the real inclusion derivative. -/
def harmonicBlockAmbientHamiltonian (partner : Bool) (q : W) : Raw :=
  let x := sphereProductNormalize D q.2
  mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
    (form.hamiltonianVectorField (harmonicDirectionalHamiltonian hn d₀ δ P X partner q.1) x)

theorem harmonicBlockAmbientHamiltonian_at_inclusion (partner : Bool) (q : S) (x : Pₛ) :
    harmonicBlockAmbientHamiltonian D hn d₀ δ P X partner (q,sphereProductInclusion D x) =
      mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
        (form.hamiltonianVectorField (harmonicDirectionalHamiltonian hn d₀ δ P X partner q) x) := by
  unfold harmonicBlockAmbientHamiltonian
  rw [sphereProductNormalize_inclusion]

/-- Exact action of the chosen structure through normalization and inclusion. -/
def harmonicBlockAmbientStructure (q : W) : Raw →L[ℝ] Raw :=
  let x := sphereProductNormalize D q.2
  (mfderiv Iₛ Iᵣ (sphereProductInclusion D) x).comp
    (((harmonicBlockTransportedStructure hn d₀ P J hJ X q.1).toEndomorphism x).comp
      (mfderiv Iᵣ Iₛ (sphereProductNormalize D) q.2))

theorem harmonicBlockAmbientStructure_apply_inclusion (q : S) (x : Pₛ) (v : TangentSpace Iₛ x) :
    harmonicBlockAmbientStructure D hn d₀ P X J hJ (q,sphereProductInclusion D x)
        (mfderiv Iₛ Iᵣ (sphereProductInclusion D) x v) =
      mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
        ((harmonicBlockTransportedStructure hn d₀ P J hJ X q).toEndomorphism x v) := by
  let f := sphereProductInclusion D
  let g := sphereProductNormalize D
  have hd := sphereProductNormalize_mfderiv_inclusion D x v
  let F (y : Pₛ) (w : D → EuclideanSpace ℝ (Fin 2)) := mfderiv Iₛ Iᵣ f y
    ((harmonicBlockTransportedStructure hn d₀ P J hJ X q).toEndomorphism y w)
  change F (g (f x)) (mfderiv Iᵣ Iₛ g (f x) (mfderiv Iₛ Iᵣ f x v)) = F x v
  rw [hd]
  exact congrArg (fun y ↦ F y v) (sphereProductNormalize_inclusion D x)

private theorem harmonicBlockAmbient_read_contMDiffAt {q : W} (hq : q.2 ∈ V) :
    ContMDiffAt 𝓘(ℝ,W) (𝓘(ℝ,S).prod Iₛ) ∞
      (fun w : W ↦ (w.1,sphereProductNormalize D w.2)) q := by
  have hN := ((contMDiffOn_sphereProductNormalize D) q.2 hq).contMDiffAt
    ((sphereProductAmbientOpen D).isOpen.mem_nhds hq)
  exact contDiffAt_fst.contMDiffAt.prodMk (hN.comp q contDiffAt_snd.contMDiffAt)

include hJ in
/-- Joint smoothness of the two actual Hamiltonian vectors in the ambient open model. -/
theorem harmonicBlockAmbientHamiltonian_contDiffOn (partner : Bool) :
    ContDiffOn ℝ ∞ (harmonicBlockAmbientHamiltonian D hn d₀ δ P X partner)
      (harmonicBlockCoefficientGuard hn d₀ δ ×ˢ V) := by
  let O : Set W := harmonicBlockCoefficientGuard hn d₀ δ ×ˢ V
  have hVec : ContMDiffOn 𝓘(ℝ,W) (Iₛ).tangent ∞
      (fun w : W ↦ let x := sphereProductNormalize D w.2
        (⟨x, form.hamiltonianVectorField (harmonicDirectionalHamiltonian hn d₀ δ P X partner w.1) x⟩ :
          TangentBundle Iₛ Pₛ)) O := by
    intro q hq
    exact ((harmonicDirectionalHamiltonianVectorField_contMDiffAt hn d₀ δ P J hJ X partner hq.1
      (sphereProductNormalize D q.2)).comp q (harmonicBlockAmbient_read_contMDiffAt D (q := q) hq.2)).contMDiffWithinAt
  have hOut := ((sphereProductInclusion_contMDiff D).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn hVec
  apply hOut.contDiffOn.congr
  intro q hq
  exact (mvfderiv_apply_eq_mfderiv_apply (sphereProductInclusion D) (sphereProductNormalize D q.2) _).symm

/-- The full ambient structure operator is smooth on the literal open feature domain. -/
theorem harmonicBlockAmbientStructure_contDiffOn :
    ContDiffOn ℝ ∞ (harmonicBlockAmbientStructure D hn d₀ P X J hJ)
      (harmonicBlockCoefficientGuard hn d₀ δ ×ˢ V) := by
  let O : Set W := harmonicBlockCoefficientGuard hn d₀ δ ×ˢ V
  let normTarget := sphereProductNormalize D
  apply contDiffOn_clm_apply.2
  intro v
  let tan (y : Raw) : TangentBundle Iᵣ Raw := ⟨y,v⟩
  have hTan : ContMDiff Iᵣ (Iᵣ).tangent ∞ tan :=
    contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const Iᵣ v ∞
  have hN : ContMDiffOn Iᵣ (Iₛ).tangent ∞
      (fun y : Raw ↦ (⟨normTarget y, mfderiv Iᵣ Iₛ normTarget y v⟩ : TangentBundle Iₛ Pₛ)) V := by
    have h := ((contMDiffOn_sphereProductNormalize D).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
      (sphereProductAmbientOpen D).isOpen.uniqueMDiffOn).comp hTan.contMDiffOn (fun _ hy ↦ hy)
    refine h.congr fun y hy ↦ ?_
    change (⟨normTarget y, mfderiv Iᵣ Iₛ normTarget y v⟩ : TangentBundle Iₛ Pₛ) =
      ⟨normTarget y, mfderivWithin Iᵣ Iₛ normTarget V y v⟩
    rw [mfderivWithin_of_isOpen (sphereProductAmbientOpen D).isOpen hy]
  have hProj : ContMDiffOn 𝓘(ℝ,W) Iᵣ ∞ (Prod.snd : W → Raw) O := contDiff_snd.contDiffOn.contMDiffOn
  have hV := hN.comp hProj (fun _ hq ↦ hq.2)
  have hJs : ContMDiffOn 𝓘(ℝ,W) ((Iₛ).prod 𝓘(ℝ, (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
        (D → EuclideanSpace ℝ (Fin 2)))) ∞
      (fun w : W ↦ TotalSpace.mk' ((D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)))
        (E := fun y : Pₛ ↦ TangentSpace Iₛ y →L[ℝ] TangentSpace Iₛ y)
        (normTarget w.2) ((harmonicBlockTransportedStructure hn d₀ P J hJ X w.1).toEndomorphism (normTarget w.2))) O := by
    intro q hq
    exact ((harmonicBlockTransportedStructure_contMDiffAt hn d₀ δ P J hJ X hq.1 (normTarget q.2)).comp q
      (harmonicBlockAmbient_read_contMDiffAt D (q := q) hq.2)).contMDiffWithinAt
  have hW := hJs.clm_bundle_apply hV
  have hOut := ((sphereProductInclusion_contMDiff D).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn hW
  apply hOut.contDiffOn.congr
  intro q hq
  exact (mvfderiv_apply_eq_mfderiv_apply (sphereProductInclusion D) (normTarget q.2) _).symm

end JainFirst.NativeInterface.V2
