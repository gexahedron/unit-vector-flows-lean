module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.FixedPhysicalGraphEnergy
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLift
public import JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import all JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-! Interior removal in the actual continuation graph. The compact image,
not the whole cylindrical target, determines the tame product form. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)

/-- A finite-area puncture of the literal continuation graph is smoothly
removable. Tameness is constructed only on a neighborhood of its compact
image. No limiting value or continuity at the puncture is a premise. -/
theorem exists_interior_graph_filling
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → Y} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,Y) ∞ e)
    {K : Set (R2 × M)} (hK : IsCompact K)
    {w : ℂ → R2 × M} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : ContMDiffOn IC IG 3 w (ball z₀ r \ {z₀}))
    (hwK : MapsTo w (ball z₀ r \ {z₀}) K)
    (hEq : ∀ z ∈ ball z₀ r \ {z₀}, mfderiv IC IG w z Complex.I =
      continuationPhysicalGraphACS hω.2 D (w z) (mfderiv IC IG w z (1 : ℂ)))
    (hArea : ∀ (C : ℝ) (hC : C ≠ 0), IntegrableOn
      (boundaryAreaDensity ((graphPlaneForm C hC).prod form) w univ) (ball z₀ r \ {z₀})) :
    ∃ q ∈ K, Tendsto w (𝓝[≠] z₀) (𝓝 q) ∧
      ContMDiffOn IC IG ∞ (Function.update w z₀ q) (ball z₀ r) ∧
      ∀ z ∈ ball z₀ r, mfderiv IC IG (Function.update w z₀ q) z Complex.I =
        continuationPhysicalGraphACS hω.2 D (Function.update w z₀ q z)
          (mfderiv IC IG (Function.update w z₀ q) z (1 : ℂ)) := by
  classical
  let J := continuationPhysicalGraphACS hω.2 D
  let K' := K ∪ {w z₀}
  have hK' : IsCompact K' := hK.union isCompact_singleton
  obtain ⟨C,hC,U,hKU,hTame⟩ :=
    exists_tame_open_neighborhood_of_confined_graph form J
      (physicalGraph_horizontal hω.2 D) (physicalGraph_vertical_tame hω.2 D) hK'
  let Ω := (graphPlaneForm C hC.ne').prod form
  have hΩ : Ω.IsSymplectic :=
    (SymplecticForm.isSymplectic_constSmooth _).prod hω
  let ΩU : SmoothTwoForm IG U :=
    SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hJU : ΩU.Tames JU :=
    restrictGraphStructure_tame U (fun p hp a ha ↦ hTame p hp a ha)
  let base : U := ⟨w z₀,hKU (Or.inr (mem_singleton _))⟩
  let W : ℂ → U := fun z ↦ if h : w z ∈ U then ⟨w z,h⟩ else base
  let S := ball z₀ r \ {z₀}
  have hS : IsOpen S := isOpen_ball.sdiff isClosed_singleton
  have hWU (z : ℂ) (hz : z ∈ S) : (W z : R2 × M) = w z := by
    change ↑(if h : w z ∈ U then (⟨w z,h⟩ : U) else base) = w z
    split_ifs with h
    · rfl
    · exact (h (hKU (Or.inl (hwK hz)))).elim
  have hWS : ContMDiffOn IC IG 3 W S := by
    apply (ContMDiffOn.subtypeVal_comp_iff U _ S).mp
    exact hw.congr hWU
  let KU : Set U := Subtype.val ⁻¹' K
  have hKUeq : Subtype.val '' KU = K := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩; exact hq
    · intro hp; exact ⟨⟨p,hKU (Or.inl hp)⟩,hp,rfl⟩
  have hKUc : IsCompact KU := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hKUeq ▸ hK)
  have hWK : MapsTo W S KU := fun z hz ↦ by change (W z : R2 × M) ∈ K; rw [hWU z hz]; exact hwK hz
  have hRec (z : ℂ) (hz : z ∈ S) : (Subtype.val : U → R2 × M) ∘ W =ᶠ[𝓝 z] w :=
    Filter.mem_of_superset (hS.mem_nhds hz) (fun q hq ↦ hWU q hq)
  have hD (z : ℂ) (hz : z ∈ S) (a : ℂ) :
      mfderiv IC IG W z a = mfderiv IC IG w z a := by
    have h := DFunLike.congr_fun ((hRec z hz).mfderiv_eq (I := IC) (I' := IG)) a
    erw [Manifold.mfderiv_subtype_val_comp_apply] at h
    exact h
  have hJEq (z : ℂ) (hz : z ∈ S) : mfderiv IC IG W z Complex.I =
      JU (W z) (mfderiv IC IG W z (1 : ℂ)) := by
    have hJ (a : TangentSpace IG (W z)) : JU (W z) a = J (W z : R2 × M) a := by
      change restrictGraphStructure J U (W z) a = _
      rw [restrictGraphStructure,ContMDiffAlmostComplexStructure.toSmooth_apply,
        ContMDiffAlmostComplexStructure.restrictOpen_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply]
      erw [Manifold.tangentSpaceOpenEquiv_apply,Manifold.tangentSpaceOpenEquiv_symm_apply]
    rw [hJ,hD z hz,hD z hz,hWU z hz]
    exact hEq z hz
  have hAreaU : IntegrableOn (boundaryAreaDensity ΩU W univ) S := by
    refine (hArea C hC.ne').congr_fun (fun z hz ↦ ?_) hS.measurableSet
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ,
      SmoothForm.eval₂_mpullback,Manifold.mfderiv_subtype_val]
    erw [Manifold.tangentSpaceOpenEquiv_apply,Manifold.tangentSpaceOpenEquiv_apply,
      hD z hz,hD z hz,hWU z hz]
  have heU : IsEmbedding (e ∘ (Subtype.val : U → R2 × M)) :=
    he.comp Topology.IsEmbedding.subtypeVal
  have heUS : ContMDiff IG 𝓘(ℝ,Y) ∞ (e ∘ (Subtype.val : U → R2 × M)) :=
    heS.comp contMDiff_subtype_val
  obtain ⟨q,hq,hlim,hSmooth,hCR⟩ :=
    CrossBlock.Confined.exists_contMDiffOn_update_of_finite_area_confined heU heUS hKUc
      (hΩ.mpullback_subtype_val U) hJU hr hWS hJEq hAreaU hWK
  let F := Function.update W z₀ q
  let f := Function.update w z₀ (q : R2 × M)
  have hCo (z : ℂ) (hz : z ∈ ball z₀ r) : (F z : R2 × M) = f z := by
    by_cases hzz : z = z₀
    · subst z; simp [F,f]
    · simp only [F,f,Function.update_of_ne hzz]
      exact hWU z ⟨hz,hzz⟩
  have hlim' : Tendsto w (𝓝[≠] z₀) (𝓝 (q : R2 × M)) := by
    refine (continuous_subtype_val.continuousAt.tendsto.comp hlim).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ball_mem_nhds z₀ hr)] with z hz hzB
    exact hWU z ⟨hzB,hz⟩
  have hSmooth' : ContMDiffOn IC IG ∞ f (ball z₀ r) :=
    (contMDiff_subtype_val.comp_contMDiffOn hSmooth).congr (fun z hz ↦ (hCo z hz).symm)
  have hReadD (z : ℂ) (hz : z ∈ ball z₀ r) (a : ℂ) :
      mfderiv IC IG F z a = mfderiv IC IG f z a := by
    have hRec' : (Subtype.val : U → R2 × M) ∘ F =ᶠ[𝓝 z] f :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun y hy ↦ hCo y hy)
    have h := DFunLike.congr_fun (hRec'.mfderiv_eq (I := IC) (I' := IG)) a
    erw [Manifold.mfderiv_subtype_val_comp_apply] at h
    exact h
  refine ⟨(q : R2 × M),hq,hlim',hSmooth',fun z hz ↦ ?_⟩
  have h := hCR z hz
  have hJ (a : TangentSpace IG (F z)) : JU (F z) a = J (F z : R2 × M) a := by
    change restrictGraphStructure J U (F z) a = _
    rw [restrictGraphStructure,ContMDiffAlmostComplexStructure.toSmooth_apply,
      ContMDiffAlmostComplexStructure.restrictOpen_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    erw [Manifold.tangentSpaceOpenEquiv_apply,Manifold.tangentSpaceOpenEquiv_symm_apply]
  change mfderiv IC IG F z Complex.I = JU (F z) (mfderiv IC IG F z (1 : ℂ)) at h
  rw [hJ,hReadD z hz,hReadD z hz,hCo z hz] at h
  exact h

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.exists_interior_graph_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.exists_interior_graph_filling
