module

public import JainFirst.Floer.V4.Cards.Generators2Branes
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.MFDeriv.Basic
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.EquatorRelativeArea
import all JainFirst.TrineDiscArea
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Smooth embedded parameter manifolds for all graph labels

The concrete maps from `Generators2Branes` are immersions as well as topological
embeddings. They are assembled into a dependent family of compact boundaryless smooth
parameter manifolds for the three actual labels. Their dimensions are half the ambient
dimension, using the dart regrouping equivalence. Each parameter manifold carries a
Morse function with finitely many critical points. No neighbourhood extension or
nondegenerate Hamiltonian is inferred from that last assertion.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The vertex map has injective differential in its actual product trine atlas. -/
theorem injective_mfderiv_vertexBraneParam (p : V → TrineLevel) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (sphereProductModel (Dart E)) (vertexBraneParam G φ) p) := by
  intro u w huw
  funext v
  let π : (Dart E → UnitSphere) → TrineProduct :=
    fun q ↦ (q (φ v 0).val, q (φ v 1).val, q (φ v 2).val)
  have hπ : ContMDiff (sphereProductModel (Dart E)) I₃ ∞ π :=
    contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  have hi : ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
    isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  have he : π ∘ vertexBraneParam G φ =
      (Subtype.val : TrineLevel → TrineProduct) ∘ (fun q : V → TrineLevel ↦ q v) := by
    funext q
    simp only [comp_apply, π, vertexBraneParam_apply, trineLevelCoordinate]
    rfl
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (by simp))
    ((contMDiff_vertexBraneParam G φ).mdifferentiableAt (by simp))
  rw [he, mfderiv_comp p (hi.mdifferentiableAt (by simp))
    (contMDiff_apply.mdifferentiableAt (by simp)), mfderiv_apply] at hd
  have hh := congrArg (mfderiv (sphereProductModel (Dart E)) I₃ π
    (vertexBraneParam G φ p)) huw
  have hh' : mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) (p v) (u v) =
      mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) (p v) (w v) := by
    simpa only [← ContinuousLinearMap.comp_apply, ← hd] using hh
  exact isLagrangianEmbedding_trineLevel.isImmersion.mfderiv_injective (by simp) (p v) hh'

/-- The edge map has injective differential, since tail evaluation is a smooth left inverse. -/
theorem injective_mfderiv_edgeBraneParam (p : E → UnitSphere) :
    Injective (mfderiv (sphereProductModel E) (sphereProductModel (Dart E))
      (edgeBraneParam (E := E)) p) := by
  let π : (Dart E → UnitSphere) → E → UnitSphere := fun q e ↦ q (e, false)
  have hπ : ContMDiff (sphereProductModel (Dart E)) (sphereProductModel E) ∞ π :=
    contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply
  exact mfderiv_injective_of_leftInverse (hπ.mdifferentiableAt (by simp))
    (contMDiff_edgeBraneParam.mdifferentiableAt (by simp)) (fun _ ↦ rfl)

/-- The round equator inclusion has injective differential in the actual circle atlas. -/
theorem injective_mfderiv_equatorBraneParam (w : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 2) equatorBraneParam w) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have he : equatorBraneParam = (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘
      (((↑) : ℂ → OnePoint ℂ) ∘ fun z : Circle ↦ (z : ℂ)) := by
    funext z
    exact (roundRiemannSphere_apply ((z : ℂ) : OnePoint ℂ)).symm
  have hfun : (fun z : ℂ ↦ ((1 * z : ℂ) : OnePoint ℂ)) =
      ((↑) : ℂ → OnePoint ℂ) := by simp
  have hcoe := hasMFDerivAt_affineMul 1 (w : ℂ)
  rw [hfun] at hcoe
  have hc : Injective (mfderiv Iℂ Iℂ ((↑) : ℂ → OnePoint ℂ) (w : ℂ)) := by
    rw [hcoe.mfderiv]
    intro a b hab
    simpa using hab
  have hw : Injective (mfderiv (𝓡 1) Iℂ (fun z : Circle ↦ (z : ℂ)) w) := by
    intro a b hab
    apply injective_mvfderiv_subtypeVal_sphere w
    simpa only [mvfderiv_apply_eq_mfderiv_apply] using hab
  rw [he, mfderiv_comp w (roundRiemannSphere.mdifferentiableAt (by simp))
    (hcoe.mdifferentiableAt.comp w (contMDiff_coe_sphere.mdifferentiableAt (by simp))),
    mfderiv_comp w hcoe.mdifferentiableAt (contMDiff_coe_sphere.mdifferentiableAt (by simp))]
  exact (roundRiemannSphere.isImmersion.mfderiv_injective (by simp) _).comp (hc.comp hw)

variable {D : Type} [Fintype D]

/-- Product circle parameters give an immersion of the actual Clifford torus. -/
theorem injective_mfderiv_torusBraneParam (p : D → Circle) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : D ↦ 𝓡 1) (sphereProductModel D)
      (torusBraneParam (D := D)) p) := by
  intro u w huw
  rw [mfderiv_pi (fun _ ↦
    (contMDiff_equatorBraneParam.comp contMDiff_apply).mdifferentiableAt (by simp))] at huw
  funext d
  have hd := mfderiv_comp p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp))
    (contMDiff_apply.mdifferentiableAt (by simp) (x := p) (i := d))
  have hh := congrFun huw d
  simp only [ContinuousLinearMap.pi_apply, hd, mfderiv_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at hh
  exact injective_mfderiv_equatorBraneParam (p d) hh

/-- The actual compact parameter spaces of the three graph labels. -/
def graphBraneSpace : V2.Label → Type
  | .vertex => V → TrineLevel
  | .edge => E → UnitSphere
  | .torus => Dart E → Circle

/-- Model vector spaces for the three compact parameter manifolds. -/
def graphBraneModelSpace : V2.Label → Type
  | .vertex => V → Fin 3 → ℝ
  | .edge => E → EuclideanSpace ℝ (Fin 2)
  | .torus => Dart E → EuclideanSpace ℝ (Fin 1)

/-- The parameter model carries its usual product norm. -/
instance graphBraneModelNormedAddCommGroup (X : V2.Label) :
    NormedAddCommGroup (graphBraneModelSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- Each parameter model is a real normed vector space. -/
instance graphBraneModelNormedSpace (X : V2.Label) :
    NormedSpace ℝ (graphBraneModelSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- Finiteness of the graph makes each parameter model finite-dimensional. -/
instance graphBraneModelFiniteDimensional (X : V2.Label) :
    FiniteDimensional ℝ (graphBraneModelSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- The actual parameter manifolds have their product topologies. -/
instance graphBraneSpaceTopology (X : V2.Label) :
    TopologicalSpace (graphBraneSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- All graph brane parameter manifolds are Hausdorff. -/
instance graphBraneSpaceT2 (X : V2.Label) : T2Space (graphBraneSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- All graph brane parameter manifolds are compact, including empty products. -/
instance graphBraneSpaceCompact (X : V2.Label) :
    CompactSpace (graphBraneSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- Each parameter manifold uses its actual product atlas. -/
instance graphBraneSpaceCharted (X : V2.Label) :
    ChartedSpace (graphBraneModelSpace (V := V) (E := E) X)
    (graphBraneSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- The concrete product models; every one has full vector-space range. -/
def graphBraneModel (X : V2.Label) :
    ModelWithCorners ℝ (graphBraneModelSpace (V := V) (E := E) X)
      (graphBraneModelSpace (V := V) (E := E) X) :=
  match X with
  | .vertex => ModelWithCorners.pi fun _ : V ↦ Iₜ
  | .edge => sphereProductModel E
  | .torus => ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1

/-- The three parameter models are boundaryless. -/
instance graphBraneModelBoundaryless (X : V2.Label) :
    (graphBraneModel (V := V) (E := E) X).Boundaryless := by
  cases X <;> exact inferInstance

/-- The product atlases make the actual parameter manifolds smooth. -/
instance graphBraneSpaceIsManifold (X : V2.Label) :
    IsManifold (graphBraneModel (V := V) (E := E) X) ∞
    (graphBraneSpace (V := V) (E := E) X) := by
  cases X <;> exact inferInstance

/-- The three actual brane inclusions in one dependent family. -/
def graphBraneParam (X : V2.Label) : graphBraneSpace (V := V) (E := E) X →
    (Dart E → UnitSphere) :=
  match X with
  | .vertex => vertexBraneParam G φ
  | .edge => edgeBraneParam
  | .torus => torusBraneParam

/-- Each member of the dependent family is smooth. -/
theorem contMDiff_graphBraneParam (X : V2.Label) :
    ContMDiff (graphBraneModel (V := V) (E := E) X) (sphereProductModel (Dart E)) ∞
      (graphBraneParam G φ X) := by
  cases X
  · exact contMDiff_vertexBraneParam G φ
  · exact contMDiff_edgeBraneParam
  · exact contMDiff_torusBraneParam

omit [Fintype V] in
/-- The family has the literal graph-labelled supports as ranges. -/
theorem range_graphBraneParam (X : V2.Label) :
    range (graphBraneParam G φ X) = V2.graphLabels G X := by
  cases X
  · exact range_vertexBraneParam G φ
  · exact range_edgeBraneParam
  · exact range_torusBraneParam

/-- Every actual graph brane is smoothly embedded by its compact parameter manifold. -/
theorem isSmoothEmbedding_graphBraneParam (X : V2.Label) :
    Manifold.IsSmoothEmbedding (graphBraneModel (V := V) (E := E) X)
      (sphereProductModel (Dart E)) ∞ (graphBraneParam G φ X) := by
  refine ⟨(contMDiff_graphBraneParam G φ X).isImmersion_of_injective_mfderiv (by simp) ?_, ?_⟩
  · cases X
    · exact injective_mfderiv_vertexBraneParam G φ
    · exact injective_mfderiv_edgeBraneParam
    · exact injective_mfderiv_torusBraneParam
  · cases X
    · exact isEmbedding_vertexBraneParam G φ
    · exact isEmbedding_edgeBraneParam
    · exact isEmbedding_torusBraneParam

/-- Dart counting gives the dimension equality for the actual trine product. -/
theorem vertexBrane_dimension : 3 * Fintype.card V = 2 * Fintype.card E := by
  have h := Fintype.card_congr (vertexDartEquiv G φ)
  simpa [Fintype.card_prod, mul_comm] using h

/-- Each parameter manifold has half the dimension of the actual ambient sphere product. -/
theorem graphBrane_half_dimension (X : V2.Label) :
    2 * Module.finrank ℝ (graphBraneModelSpace (V := V) (E := E) X) =
      Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := by
  have h := vertexBrane_dimension G φ
  cases X <;> simp only [graphBraneModelSpace]
  all_goals simp [Module.finrank_pi, Fintype.card_prod] at *
  all_goals omega

/-- Each actual compact brane parameter manifold admits a Morse function with finitely
many critical points. Extending its cotangent Hamiltonian to the ambient remains separate. -/
theorem exists_graphBraneMorse (X : V2.Label) :
    ∃ f : graphBraneSpace (V := V) (E := E) X → ℝ,
      IsMorse (graphBraneModel (V := V) (E := E) X) f ∧
        (criticalPoints (graphBraneModel (V := V) (E := E) X) f).Finite := by
  obtain ⟨f, hf⟩ := exists_isMorse (I := graphBraneModel (V := V) (E := E) X)
    (M := graphBraneSpace (V := V) (E := E) X)
  exact ⟨f, hf, by simpa using hf.finite_criticalPoints_inter isCompact_univ⟩

end JainFirst.Floer.V4
