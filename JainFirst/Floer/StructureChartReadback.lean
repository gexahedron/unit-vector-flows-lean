module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family.Chart

/-! Read jointly smooth tangent endomorphisms in one fixed target chart. -/

open Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {A E H M : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A source family smooth within any source set remains smooth when its actual tangent field
is read in one fixed extended target chart. -/
theorem structureFamily_contDiffOn_inTangentCoordinates (J : A → SmoothAlmostComplexStructure I M) (S : Set A)
    (hJ : ContMDiffOn (𝓘(ℝ,A).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : A × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
        ((J p.1).toEndomorphism p.2)) (S ×ˢ univ)) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun p : A × E ↦ inTangentCoordinates I I id id
        ((J p.1).toEndomorphism) x₀ ((extChartAt I x₀).symm p.2)) (S ×ˢ (extChartAt I x₀).target) := by
  let e := trivializationAt E (TangentSpace I) x₀
  let eh := trivializationAt (E →L[ℝ] E)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀
  let read (p : A × E) := (p.1, (extChartAt I x₀).symm p.2)
  let W := S ×ˢ (extChartAt I x₀).target
  let V := S ×ˢ e.baseSet
  have hSnd : ContMDiffOn 𝓘(ℝ,A × E) 𝓘(ℝ,E) ∞ (@Prod.snd A E) W :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hread : ContMDiffOn 𝓘(ℝ,A × E) (𝓘(ℝ,A).prod I) ∞ read W :=
    contDiff_fst.contDiffOn.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp hSnd (fun _ hp ↦ hp.2))
  have hmap : MapsTo read W V := fun _ hp ↦
    ⟨hp.1, TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.2⟩
  have hG := (eh.contMDiffOn_iff (IM := 𝓘(ℝ,A).prod I) (n := ∞)
    (f := fun p : A × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2))
    (s := V) (fun _ hp ↦ eh.mem_source.2 ⟨hp.2, hp.2⟩)).1
    (hJ.mono (prod_mono Subset.rfl (subset_univ _)))
  exact (hG.2.comp hread hmap).contDiffOn

end JainFirst.Floer

