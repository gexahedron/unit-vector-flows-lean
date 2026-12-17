module

public import JainFirst.Pairwise.TrineAmbientField
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Extension
public import JainFirst.PaperFaithful.Pearl2.TrineProductCompatibility
import Mathlib.Topology.Separation.Regular
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic

/-! Extend the constructed native full-circle field over the actual product
of spheres. The open field and its compatibility are proved constructions;
the existing relative extension theorem supplies the global compatible J. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti Bundle Filter Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "E₃" => EuclideanSpace ℝ (Fin 2) ×
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Extend the actual constructed field from any closed region of its
native open image to a compatible structure on all three spheres. -/
theorem exists_globalJ_eq_on_closed {A : Set TrineProduct} (hA : IsClosed A)
    (hAU : A ⊆ fullTarget) :
    ∃ J : SmoothAlmostComplexStructure I₃ TrineProduct,
      trineProductForm.Compatible J ∧
      ∀ (y : TrineProduct) (hy : y ∈ A) (v : TangentSpace I₃ y),
        J y v=fullTargetJ ⟨y,hAU hy⟩ v := by
  let J₀ := Floer.triangleProductStructure
  have hJ₀ : trineProductForm.Compatible J₀ := Floer.triangleProductStructure_compatible
  obtain ⟨J,hJ,hlocal,_,_⟩ := hJ₀.exists_compatible_eqOn
    (fullLocalField J₀) (fullLocalField_compatible J₀ hJ₀)
    fullTarget.isOpen hA hAU (contMDiffOn_fullLocalField J₀)
  refine ⟨J,hJ,?_⟩
  intro y hy v
  have he := hlocal y hy
  rw [fullLocalField_of_mem J₀ (hAU hy)] at he
  convert congrArg (fun K : AlmostComplexStructure (TangentSpace I₃ y) ↦ K v) he using 1 <;> rfl

end JainFirst.Pairwise.TrineAmbient
