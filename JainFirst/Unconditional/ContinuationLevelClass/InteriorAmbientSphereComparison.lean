module

public import JainFirst.Floer.SignedSquareCloseHomotopy
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Abel

/-! Uniformly close maps on a genuine compact carrier are ambiently
homotopic by the installed retraction, fixing every exactly shared marked
value. There is no boundary condition here: these are closed spheres. -/

@[expose] public noncomputable section

open Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem exists_uniform_ambient_homotopy_on_compact
    {M F X : Type} [MetricSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] {lo hi K : Set M} (ret : SquareNeighborhoodRetracts M F lo hi)
    (hK : IsCompact K) :
    ∃ ε > 0, ∀ f g : C(X,M), range f ⊆ K → range g ⊆ K →
      (∀ z, dist (f z) (g z) < ε) →
      ∃ H : f.Homotopy g, ∀ z, f z = g z → ∀ t : ChordInterval, H (t,z) = f z := by
  obtain ⟨δ,hδ,hThick⟩ := (hK.image ret.embedding.continuous).exists_thickening_subset_open
    ret.ambientOpen (by rintro _ ⟨x,_,rfl⟩; exact ret.ambient_mem x)
  obtain ⟨ε,hε,hEmb⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous ret.embedding.continuous.continuousOn) δ hδ
  refine ⟨ε,hε,fun f g hf hg hFg ↦ ?_⟩
  let A (q : ChordInterval × X) : F :=
    ret.embedding (f q.2)+(q.1:ℝ) • (ret.embedding (g q.2)-ret.embedding (f q.2))
  have ht : Continuous (fun q : ChordInterval × X ↦ (q.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hF : Continuous (fun q : ChordInterval × X ↦ ret.embedding (f q.2)) :=
    ret.embedding.continuous.comp (f.continuous.comp continuous_snd)
  have hG : Continuous (fun q : ChordInterval × X ↦ ret.embedding (g q.2)) :=
    ret.embedding.continuous.comp (g.continuous.comp continuous_snd)
  have hAc : Continuous A := hF.add (ht.smul (hG.sub hF))
  have hA (q : ChordInterval × X) : A q ∈ ret.ambientDomain := by
    apply hThick
    refine mem_thickening_iff.2 ⟨ret.embedding (f q.2),mem_image_of_mem _ (hf (mem_range_self _)),?_⟩
    have he : A q-ret.embedding (f q.2) =
        (q.1:ℝ) • (ret.embedding (g q.2)-ret.embedding (f q.2)) := by
      dsimp only [A]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg q.1.property.1,← dist_eq_norm,dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg q.1.property.2).trans_lt
      (hEmb (f q.2) (hf (mem_range_self _)) (g q.2) (hg (mem_range_self _)) (hFg q.2))
  let F₀ : C(ChordInterval × X,M) :=
    ret.ambient.comp ⟨fun q ↦ ⟨A q,hA q⟩,hAc.subtype_mk _⟩
  have hF₀ (q : ChordInterval × X) (y : M) (h : A q = ret.embedding y) : F₀ q = y := by
    change ret.ambient ⟨A q,hA q⟩ = y
    rw [show (⟨A q,hA q⟩ : ret.ambientDomain) = ⟨ret.embedding y,ret.ambient_mem y⟩
      from Subtype.ext h, ret.ambient_fix]
  let H : f.Homotopy g :=
    { toContinuousMap := F₀
      map_zero_left := fun z ↦ hF₀ (0,z) (f z) (by simp [A])
      map_one_left := fun z ↦ hF₀ (1,z) (g z) (by
        simp only [A,Icc.coe_one,one_smul]
        abel) }
  refine ⟨H,fun z h t ↦ hF₀ (t,z) (f z) ?_⟩
  simp [A,h]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_uniform_ambient_homotopy_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_uniform_ambient_homotopy_on_compact
