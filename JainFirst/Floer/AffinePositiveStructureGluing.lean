module

public import JainFirst.Floer.CompatibleStructureGluing
public import JainFirst.Floer.AffineMarginHamiltonianTreeSmooth
import all JainFirst.Floer.AffineMarginHamiltonianTreeSmooth
import all JainFirst.Floer.AffinePositiveHamiltonianSmooth
import all JainFirst.NativeInterface.V2.AffineTreeMarks
import all JainFirst.NativeInterface.V2.AffineTreePatches

/-! Local inverse gauges transport and glue compatible structures on positive affine trees. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The moving actual inverse gauge takes the punctured positive parent to the original component. -/
theorem affinePathInverse_mapsTo_surface (v : Fin (T.edges + 1)) :
    MapsTo (T.affinePathInverse hT v) (T.affinePositiveSurface hT b) (T.domain v).surface := by
  rintro ⟨p,y⟩ ⟨hp,hy⟩
  let hn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := T.affineContract hT p hn
  change T.affinePathInverse hT v (p,y) ∈ (T.domain v).surface
  rw [T.affinePathInverse_eq_actual hT p hp v hy]
  apply T.affineContract_inverse_maps_surface hT p hn v
  have hv : A.contraction.vertex v = 0 := affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex v)
  rw [hv, ← affineParentDomain_surface T hT p hp]
  exact hy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The full source-parameter and target dependence of a pulled-back component structure is smooth. -/
theorem affinePositiveLocalStructure_smooth (v : Fin (T.edges + 1))
    (D : PolygonData (T.domain v) form) :
    ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : (SewingParameters T.edges b × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 ((D.complexStructure (T.affinePathInverse hT v q.1)).toEndomorphism q.2))
      (T.affinePositiveSurface hT b ×ˢ univ) := by
  let P := SewingParameters T.edges b
  let S := T.affinePositiveSurface hT b ×ˢ (univ : Set M)
  let φ (q : (P × ℂ) × M) := (T.affinePathInverse hT v q.1, q.2)
  have hφ : ContMDiffOn (𝓘(ℝ, P × ℂ).prod I) (𝓘(ℝ, ℂ).prod I) ∞ φ S := by
    rintro ⟨⟨p,y⟩,x⟩ ⟨⟨hp,hy⟩,_⟩
    have hf₁ : ContMDiffAt (𝓘(ℝ, P × ℂ).prod I) 𝓘(ℝ, ℂ) ∞
      (fun q : (P × ℂ) × M ↦ T.affinePathInverse hT v q.1) ((p,y),x) :=
      (T.affinePathInverse_contDiffAt hT p hp v hy).contMDiffAt.comp ((p,y),x) contMDiffAt_fst
    have hf₂ : ContMDiffAt (𝓘(ℝ, P × ℂ).prod I) I ∞ Prod.snd ((p,y),x) := contMDiffAt_snd
    exact (hf₁.prodMk hf₂).contMDiffWithinAt
  have hm : MapsTo φ S ((T.domain v).surface ×ˢ univ) := fun _ hq ↦
    ⟨T.affinePathInverse_mapsTo_surface hT v hq.1, hq.2⟩
  exact D.smoothStructure.comp hφ hm

/-- An actual positive affine image cover with matching local structures gives a jointly
smooth compatible family agreeing exactly with every transported component. -/
theorem affinePositiveStructure_exists_of_cover
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form) (h₀ : form.Compatible J₀)
    {S : Set (SewingParameters T.edges b × ℂ)} (hS : S ⊆ T.affinePositiveSurface hT b)
    (U : Fin (T.edges + 1) → Set (SewingParameters T.edges b × ℂ))
    (hsub : ∀ v, U v ⊆ S) (hopen : ∀ v, IsOpen {q : S | q.val ∈ U v}) (hcover : S ⊆ ⋃ v, U v)
    (hmatch : ∀ v w q, q ∈ U v → q ∈ U w →
      (D v).complexStructure (T.affinePathInverse hT v q) =
        (D w).complexStructure (T.affinePathInverse hT w q)) :
    ∃ J : (SewingParameters T.edges b × ℂ) → SmoothAlmostComplexStructure I M,
      (∀ q, form.Compatible (J q)) ∧
      ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : (SewingParameters T.edges b × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          q.2 ((J q.1).toEndomorphism q.2)) (S ×ˢ univ) ∧
      ∀ v, EqOn J ((D v).complexStructure ∘ T.affinePathInverse hT v) (U v) := by
  let L (v : Fin (T.edges + 1)) := (D v).complexStructure ∘ T.affinePathInverse hT (b := b) v
  have hc (v : Fin (T.edges + 1)) (q : SewingParameters T.edges b × ℂ) (hq : q ∈ U v) :
      form.Compatible (L v q) :=
    (D v).compatible _ (T.affinePathInverse_mapsTo_surface hT v (hS (hsub v hq)))
  exact glueCompatibleStructureFamily U hsub hopen hcover h₀ L hc
    (fun v ↦ (T.affinePositiveLocalStructure_smooth hT v (D v)).mono
      (prod_mono ((hsub v).trans hS) subset_rfl)) hmatch

/-- Exact structure gluing on the existing recursive strict-margin positive cuts. -/
theorem affineMarginPositiveStructure_exists
    (D : ∀ v : Fin (T.edges + 1), PolygonData (T.domain v) form) (h₀ : form.Compatible J₀)
    (hmatch : ∀ (p : SewingParameters T.edges b) (hp : SewingPositive p),
      let hn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
      let A := T.affineContract hT p hn
      let C := T.affineMarginCutFamily hT p hn
      ∀ u v : Fin (T.edges + 1), u ≠ v → ∀ z : ℂ,
        let f := (A.gauge u).trans (A.gauge v).symm
        z ∈ C.thin u → f.toFun z ∈ C.thin v → (D u).complexStructure z = (D v).complexStructure (f.toFun z)) :
    ∃ J : (SewingParameters T.edges b × ℂ) → SmoothAlmostComplexStructure I M,
      (∀ q, form.Compatible (J q)) ∧
      ContMDiffOn (𝓘(ℝ, SewingParameters T.edges b × ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : (SewingParameters T.edges b × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
          q.2 ((J q.1).toEndomorphism q.2)) (T.affinePositiveSurface hT b ×ˢ univ) ∧
      ∀ (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (z : ℂ),
        let hn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
        let g := (T.affineContract hT p hn).gauge v
        z ∈ (T.affineMarginCutFamily hT p hn).region v → J (p, g.toFun z) = (D v).complexStructure z := by
  have hlocal (u v : Fin (T.edges + 1)) (q : SewingParameters T.edges b × ℂ)
      (hu : q ∈ T.marginImageCut hT u) (hv : q ∈ T.marginImageCut hT v) :
      (D u).complexStructure (T.affinePathInverse hT u q) =
        (D v).complexStructure (T.affinePathInverse hT v q) := by
    by_cases hne : u = v
    · subst v
      rfl
    obtain ⟨hp, hy⟩ := hu.1
    let hn : ∀ e, 0 ≤ q.1.1 e := fun e ↦ (hp e).le
    let A := T.affineContract hT q.1 hn
    let C := T.affineMarginCutFamily hT q.1 hn
    let G := A.gauge u
    let F := A.gauge v
    let f := G.trans F.symm
    have hU : G.invFun q.2 ∈ C.region u := by
      rw [← T.affinePathInverse_eq_actual hT q.1 hp u hy]
      exact hu.2.choose_spec
    have hV : F.invFun q.2 ∈ C.region v := by
      rw [← T.affinePathInverse_eq_actual hT q.1 hp v hy]
      exact hv.2.choose_spec
    have he : G.toFun (G.invFun q.2) = F.toFun (F.invFun q.2) := (G.inverse.2 hy.1).trans (F.inverse.2 hy.1).symm
    have hver : A.contraction.vertex u = A.contraction.vertex v :=
      (affinePositiveVertex_eq_zero T hT q.1 hp _).trans (affinePositiveVertex_eq_zero T hT q.1 hp _).symm
    obtain ⟨ht₁, ht₂⟩ := C.overlap_thin hne hver hU hV he
    have hef : f.toFun (G.invFun q.2) = F.invFun q.2 := by
      change F.invFun (G.toFun (G.invFun q.2)) = _
      rw [G.inverse.2 hy.1]
    rw [T.affinePathInverse_eq_actual hT q.1 hp u hy, T.affinePathInverse_eq_actual hT q.1 hp v hy]
    have h := hmatch q.1 hp u v hne (G.invFun q.2) ht₁ (hef.symm ▸ ht₂)
    rwa [hef] at h
  obtain ⟨J, hc, hs, he⟩ := T.affinePositiveStructure_exists_of_cover hT D h₀ Subset.rfl
    (fun v ↦ T.marginImageCut hT v) (fun _ _ hq ↦ hq.1)
    (T.marginImageCut_open hT) (T.marginImageCut_cover hT).ge hlocal
  refine ⟨J, hc, hs, ?_⟩
  intro p hp v z
  dsimp only
  intro hz
  let hn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := T.affineContract hT p hn
  let C := T.affineMarginCutFamily hT p hn
  let g := A.gauge v
  let y := g.toFun z
  have hy : y ∈ (T.affineParentDomain hT p hp).surface := by
    rw [affineParentDomain_surface T hT p hp, ← affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex v)]
    exact C.mapsTo v hz
  have hInv : T.affinePathInverse hT v (p,y) = z := by
    rw [T.affinePathInverse_eq_actual hT p hp v hy]
    exact g.inverse.1 (C.region_subset_surface v hz).1
  have hq : (p,y) ∈ T.marginImageCut hT v := by
    refine ⟨⟨hp,hy⟩, hp, ?_⟩
    change T.affinePathInverse hT v (p,y) ∈ C.region v
    rwa [hInv]
  have h := he v hq
  change J (p,y) = (D v).complexStructure (T.affinePathInverse hT v (p,y)) at h
  rwa [hInv] at h

end JainFirst.NativeInterface.V2.DomainTree

