module

public import JainFirst.Floer.AffineFibrePairCollars
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.NativeInterface.V2.AffineTreeCuts

/-! Package the actual glued fields and common inherited collars as polygon data. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}

/-- Exact cut pullbacks and their exclusive end germs give one actual sewn polygon datum
with both selected pair profiles and their literal boundary restrictions. -/
theorem AffineCutFamily.exists_polygonData_of_pairPullbacks (C : AffineCutFamily A)
    (hI : C.ExclusiveInputGerms) (hO : C.ExclusiveOutputGerms) (w : Fin (A.contraction.tree.edges + 1))
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (P : O × O → StripData form) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (J : ℂ → SmoothAlmostComplexStructure I M)
    (hK : ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val → ∀ x τ,
      K ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z τ) =
        (D v.val).hamiltonianForm z x τ)
    (hJ : ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val →
      J ((A.gauge v.val).toFun z) = (D v.val).complexStructure z)
    (hD : ∀ v i, let S := endHalfStrip (decide (i = 0))
      let G := (D v).endChart i
      let Q := P (T.punctureLabels v i)
      ∀ q ∈ S, ∀ x,
        (∀ τ, (D v).hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun S q τ) =
          τ.2 * Q.hamiltonian (q.2, x)) ∧
        ((D v).complexStructure (G.toFun q)).toEndomorphism x = Q.complexStructure.tangentEndomorphism (q.2, x))
    (hSide : ∀ v z, z ∈ (T.domain v).surface → z ∈ discBoundary →
      (D v).complexStructure z = J₀ ∧ ∀ x, (D v).hamiltonianForm z x (Complex.I * z) = 0) :
    let d := A.contraction.tree.domain w
    (∀ τ, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ K q.1 q.2 τ) (d.surface ×ˢ univ)) →
    (ContMDiffOn (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
      (d.surface ×ˢ univ)) →
    (∀ z ∈ d.surface, form.Compatible (J z)) →
    ∃ (F : PolygonData d form) (B : ∀ j, AffineFibreEnd C w j),
      (∀ z x, F.hamiltonianForm z x = K z x) ∧ F.complexStructure = J ∧
      (∀ j, let U := endHalfStrip (decide (j = 0))
        let G := F.endChart j
        let Q := P (A.contraction.tree.punctureLabels w j)
        G = (B j).chart ∧ G.toFun '' U ⊆ C.exclusiveImage (B j).vertex ∧
        (∀ q ∈ U, ∀ x,
          (∀ τ, F.hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun U q τ) = τ.2 * Q.hamiltonian (q.2, x)) ∧
          (F.complexStructure (G.toFun q)).toEndomorphism x = Q.complexStructure.tangentEndomorphism (q.2, x))) ∧
      ∀ z ∈ d.surface, z ∈ discBoundary → F.complexStructure z = J₀ ∧
        ∀ x, F.hamiltonianForm z x (Complex.I * z) = 0 := by
  intro d hKs hJs hC
  obtain ⟨B,hsep,hB⟩ := C.exists_prescribedPairCollars_of_pullbacks hI hO w D P K J hK hJ hD
  let F : PolygonData d form :=
    { hamiltonianReal := fun z x ↦ K z x 1
      hamiltonianImag := fun z x ↦ K z x Complex.I
      smoothReal := hKs 1
      smoothImag := hKs Complex.I
      complexStructure := J
      smoothStructure := hJs
      compatible := hC
      endChart := fun j ↦ (B j).chart
      separatedEnds := hsep }
  have hForm (z : ℂ) (x : M) : F.hamiltonianForm z x = K z x := by
    ext τ
    rw [PolygonData.hamiltonianForm_apply]
    have h : τ.re • (1 : ℂ) + τ.im • Complex.I = τ := by
      apply Complex.ext <;> simp [Complex.real_smul]
    change τ.re * K z x 1 + τ.im * K z x Complex.I = K z x τ
    conv_rhs => rw [← h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨F,B,hForm,rfl,?_,?_⟩
  · intro j
    obtain ⟨_,hNear,r,hr,_,hEnd⟩ := hB j
    refine ⟨rfl,hNear,?_⟩
    intro q hq x
    have h := hEnd q hq x
    refine ⟨fun τ ↦ ?_, h.2⟩
    rw [hForm]
    exact h.1 τ
  · intro y hyS hyB
    obtain ⟨v,hv,z,hz,he⟩ := C.covers w y hyS
    subst y
    let g := A.gauge v
    have hzS := C.region_subset_surface v hz
    have hInv : g.invFun (g.toFun z) = z := g.inverse.1 hzS.1
    have hzB := g.boundary_inv hyB
    rw [hInv] at hzB
    obtain ⟨hJ₀,hK₀⟩ := hSide v z hzS hzB
    refine ⟨(hJ ⟨v,hv⟩ z hz).trans hJ₀,fun x ↦ ?_⟩
    rw [hForm]
    let τ := Complex.I * g.toFun z
    have hInvD := inverse_differential g.symm hyS.1 τ
    change fderivWithin ℝ g.toFun closedDisc (g.invFun (g.toFun z))
      (fderivWithin ℝ g.invFun closedDisc (g.toFun z) τ) = τ at hInvD
    rw [hInv] at hInvD
    have hP := hK ⟨v,hv⟩ z hz x (fderivWithin ℝ g.invFun closedDisc (g.toFun z) τ)
    change K (g.toFun z) x (fderivWithin ℝ g.toFun closedDisc z
      (fderivWithin ℝ g.invFun closedDisc (g.toFun z) τ)) = _ at hP
    change K (g.toFun z) x τ = 0
    rw [← hInvD, hP]
    obtain ⟨r,hTan⟩ := g.symm.fderivWithin_boundary_tangent hyB
    change fderivWithin ℝ g.invFun closedDisc (g.toFun z) τ =
      r • (Complex.I * g.invFun (g.toFun z)) at hTan
    change (D v).hamiltonianForm z x (fderivWithin ℝ g.invFun closedDisc (g.toFun z) τ) = 0
    rw [hTan,hInv,map_smul,hK₀ x,smul_zero]

end JainFirst.NativeInterface.V2.DomainTree

