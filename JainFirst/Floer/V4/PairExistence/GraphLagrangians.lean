module

public import JainFirst.Floer.V4.PairExistence.PairExistence
public import JainFirst.NativeInterface.V2.Application
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Native.BlockF2Branes
import all JainFirst.Native.BlockFTangents
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.TiltedTorusEmbeddings
import all JainFirst.EquatorRelativeArea
import all JainFirst.Floer.SphereProduct
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import all TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-!
# The actual native graph branes are Lagrangian embeddings

Each of the three isotropy calculations groups the actual sphere-product area
summands by the corresponding compact brane factors. The vertex groups are
indexed by the incidence equivalence, and the edge groups by the two darts of
each edge. The ambient and source dimensions are the same ones used in pair selection.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

variable {D A F H : Type} [Fintype D] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace A] [ChartedSpace H A]

private theorem mfderiv_sphereComponent {f : A → D → UnitSphere} {p : A}
    (hf : MDifferentiableAt J (sphereProductModel D) f p) (d : D) (u : TangentSpace J p) :
    mfderiv J (𝓡 2) ((fun x : D → UnitSphere ↦ x d) ∘ f) p u =
      mfderiv J (sphereProductModel D) f p u d := by
  have he := TauCeti.hasMFDerivAt_apply (I := fun _ : D ↦ 𝓡 2) d (f p)
  rw [mfderiv_comp_apply p he.mdifferentiableAt hf, he.mfderiv]
  rfl

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "TorusModel" => ModelWithCorners.pi (fun _ : Dart E ↦ 𝓡 1)
local notation "GraphModel" => sphereProductModel (Dart E)
local notation "GraphSymplectic" =>
  SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

private theorem vertexBraneDerivative_atDart (p : V → TrineLevel)
    (u : TangentSpace VertexModel p) (v : V) (i : Fin 3) :
    mfderiv VertexModel GraphModel (vertexBraneParam G φ) p u (φ v i).val =
      mfderiv Native.Slice.Block.UpperModel (sphereProductModel (Fin 3))
        Native.Slice.Block.upperParam (p v) (u v) i := by
  let eval : (V → TrineLevel) → TrineLevel := fun q ↦ q v
  let block : TrineLevel → Fin 3 → UnitSphere := Native.Slice.Block.upperParam
  let coord : TrineLevel → UnitSphere := (fun q : Fin 3 → UnitSphere ↦ q i) ∘ block
  have he : (fun z : Dart E → UnitSphere ↦ z (φ v i).val) ∘ vertexBraneParam G φ =
      coord ∘ eval := funext fun q ↦ vertexBraneParam_apply G φ q v i
  have hp := TauCeti.hasMFDerivAt_apply (I := fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) v p
  have hb : MDifferentiableAt Native.Slice.Block.UpperModel
      (sphereProductModel (Fin 3)) block (p v) :=
    Native.Slice.Block.contMDiff_upperParam.mdifferentiableAt (by simp)
  have hcoord : MDifferentiableAt Native.Slice.Block.UpperModel (𝓡 2) coord (eval p) :=
    (contMDiff_trineLevelCoordinate i).mdifferentiableAt (by simp)
  rw [← mfderiv_sphereComponent ((contMDiff_vertexBraneParam G φ).mdifferentiableAt
    (by simp)) (φ v i).val u, he]
  rw [mfderiv_comp_apply p hcoord hp.mdifferentiableAt u, hp.mfderiv]
  exact mfderiv_sphereComponent hb i (u v)

private theorem vertexBraneParam_isotropic :
    (GraphSymplectic).IsIsotropicMap VertexModel (vertexBraneParam G φ) := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro p u w
  rw [sphereProductForm_eval, ← Equiv.sum_comp (vertexDartEquiv G φ), Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro v _
  simp only [vertexDartEquiv_apply, vertexBraneDerivative_atDart]
  have h := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1
    Native.Slice.Block.upperParam_lagrangian.isLagrangianMap.isIsotropicMap (p v) (u v) (w v)
  rw [sphereProductForm_eval] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x : UnitSphere ↦ sphereAreaForm.eval₂ x
    (mfderiv Native.Slice.Block.UpperModel (sphereProductModel (Fin 3))
      Native.Slice.Block.upperParam (p v) (u v) i)
    (mfderiv Native.Slice.Block.UpperModel (sphereProductModel (Fin 3))
      Native.Slice.Block.upperParam (p v) (w v) i))
    (vertexBraneParam_apply G φ p v i)

omit [Fintype V] in
private theorem edgeBraneParam_isotropic :
    (GraphSymplectic).IsIsotropicMap (sphereProductModel E) (edgeBraneParam (E := E)) := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro p u w
  rw [sphereProductForm_eval, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro e _
  rw [Fintype.sum_bool]
  let I₂ := (𝓡 2).prod (𝓡 2)
  let q : (Dart E → UnitSphere) → UnitSphere × UnitSphere := fun x ↦ (x (e, false), x (e, true))
  let b : UnitSphere → UnitSphere × UnitSphere := fun x ↦ (x, -x)
  let ev : (E → UnitSphere) → UnitSphere := fun x ↦ x e
  have he : q ∘ (edgeBraneParam (E := E)) = b ∘ ev := rfl
  have hq₀ := TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (e, false)
    (edgeBraneParam p)
  have hq₁ := TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2) (e, true)
    (edgeBraneParam p)
  have hq : HasMFDerivAt GraphModel I₂ q (edgeBraneParam p)
      ((ContinuousLinearMap.proj (e, false)).prod (ContinuousLinearMap.proj (e, true))) :=
    hq₀.prodMk hq₁
  have hE := contMDiff_edgeBraneParam.mdifferentiableAt (by simp) (x := p)
  have hEv := TauCeti.hasMFDerivAt_apply (I := fun _ : E ↦ 𝓡 2) e p
  have hb : MDifferentiableAt (𝓡 2) I₂ b (p e) :=
    isLagrangianEmbedding_antidiagonal.isImmersion.contMDiff.mdifferentiableAt (by simp)
  have hd (a : TangentSpace (sphereProductModel E) p) :
      mfderiv (𝓡 2) I₂ b (p e) (a e) =
        (mfderiv (sphereProductModel E) GraphModel edgeBraneParam p a (e, false),
          mfderiv (sphereProductModel E) GraphModel edgeBraneParam p a (e, true)) := by
    have h := mfderiv_comp_apply p hb hEv.mdifferentiableAt a
    rw [← he, mfderiv_comp_apply p hq.mdifferentiableAt hE a, hq.mfderiv, hEv.mfderiv] at h
    exact h.symm
  have h := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1
    isLagrangianEmbedding_antidiagonal.isLagrangianMap.isIsotropicMap (p e) (u e) (w e)
  change (sphereAreaForm.prod sphereAreaForm).eval₂ (b (p e))
    (mfderiv (𝓡 2) I₂ b (p e) (u e)) (mfderiv (𝓡 2) I₂ b (p e) (w e)) = 0 at h
  rw [hd u, hd w, SmoothTwoForm.eval₂_prod] at h
  rw [add_comm]
  exact h

omit [Fintype V] in
private theorem torusBraneParam_isotropic :
    (GraphSymplectic).IsIsotropicMap TorusModel (torusBraneParam (D := Dart E)) := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro p u w
  rw [sphereProductForm_eval]
  apply Finset.sum_eq_zero
  intro d _
  have hd (a : TangentSpace TorusModel p) :
      mfderiv TorusModel GraphModel torusBraneParam p a d =
        mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p d) (a d) := by
    rw [← mfderiv_sphereComponent (contMDiff_torusBraneParam.mdifferentiableAt
      (by simp)) d a]
    change mfderiv TorusModel (𝓡 2)
      (equatorBraneParam ∘ fun q : Dart E → Circle ↦ q d) p a = _
    have h := TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 1) d p
    rw [mfderiv_comp_apply p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp))
      h.mdifferentiableAt a, h.mfderiv]
    rfl
  rw [hd u, hd w]
  have he := congrArg (fun f ↦ f ![u d, w d]) (congrFun circle_pullback_area (p d))
  change sphereAreaForm.val (equatorBraneParam (p d))
    ![mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p d) (u d),
      mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p d) (w d)] = 0
  rw [mpullback_apply] at he
  have hu : (fun j : Fin 2 ↦
      mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion (p d) (![u d, w d] j)) =
      ![mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion (p d) (u d),
        mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion (p d) (w d)] := by
    funext j
    fin_cases j <;> rfl
  simpa [hu, equatorBraneParam] using he

/-- The existing native graph-brane presentations satisfy their stated Lagrangian obligation. -/
theorem graphLagrangianObligation :
    NativeInterface.V2.GraphLagrangianObligation G φ := by
  intro X
  have hEmbed := (NativeInterface.V2.graphBranes_embedded G φ X).2.1
  have hdim := decoratedBraneParam_half_dimension G φ X
  cases X
  · exact (vertexBraneParam_isotropic G φ).isLagrangianEmbedding_of_finrank
      ⟨(contMDiff_vertexBraneParam G φ).isImmersion_of_injective_mfderiv (by simp)
        (TiltedTorus.vertexParam_injective_derivative G φ), hEmbed⟩ hdim
  · exact edgeBraneParam_isotropic.isLagrangianEmbedding_of_finrank
      ⟨contMDiff_edgeBraneParam.isImmersion_of_injective_mfderiv (by simp)
        TiltedTorus.edgeParam_injective_derivative, hEmbed⟩ hdim
  · exact torusBraneParam_isotropic.isLagrangianEmbedding_of_finrank
      ⟨contMDiff_torusBraneParam.isImmersion_of_injective_mfderiv (by simp)
        TiltedTorus.torusParam_injective_derivative, hEmbed⟩ hdim

/-- The same three native presentations are valid compact graph branes. -/
theorem graphBranes_valid :
    ∀ X, (NativeInterface.V2.graphBranes G φ X).Valid GraphSymplectic :=
  NativeInterface.V2.graphBranes_valid G φ (graphLagrangianObligation G φ)

end JainFirst.Floer.V4
