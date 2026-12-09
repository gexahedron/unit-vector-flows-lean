module

public import JainFirst.Pairwise.CobordismFixedBoundaryFamilyCommonEndJets

/-! A finite protected chord carrier supplies one physical end-readout
rate for all parameters, ordered ends and actual strips. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}

/-- A common closed support disjoint from the complete time graphs of
finitely many transverse intersections leaves open target neighborhoods
for the whole width. These neighborhoods give a common jet rate. -/
theorem exists_cobordismFixedBoundary_family_finiteEnd_uniformReadoutJets
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {Λ D : Type} [Finite D] (family : Λ → StripData form)
    (hZero : ∀ k t y, (family k).hamiltonian (t,y) = 0)
    (p : D → N₀) (q : D → N₁) (hx : ∀ d, j₀ (p d) = j₁ (q d))
    (hTrans : ∀ d, IsCompl (LinearMap.range (mfderiv I₀ I j₀ (p d)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ (q d)).toLinearMap))
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ d t, t ∈ Width → (t,j₀ (p d)) ∉ K)
    (hFrozen : ∀ k z, z ∉ K →
      (family k).complexStructure.tangentEndomorphism z = A.complexStructure.tangentEndomorphism z) :
    ∃ γ > (0 : ℝ), ∀ k (d : D) (out : Bool)
      {input output : HamiltonianChord (family k) (range j₀) (range j₁)}
      (u : Strip (family k) input output)
      (_h₀ : j₀ (p d) = (if out then output else input).val chordStart),
      CobordismFixedBoundaryEndReadoutJets I (stripMap u.map)
        ((if out then output else input).val chordStart) out γ := by
  classical
  have hN (d : D) : ∃ V : Set M, IsOpen V ∧ j₀ (p d) ∈ V ∧ Width ×ˢ V ⊆ Kᶜ := by
    have hProd : Width ×ˢ ({j₀ (p d)} : Set M) ⊆ Kᶜ := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change y = j₀ (p d) at hy
      subst y
      exact hEnd d t ht
    obtain ⟨U,V,_,hV,hU,hxV,hUV⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hK.isOpen_compl hProd
    exact ⟨V,hV,hxV (mem_singleton _),(prod_mono hU (Subset.rfl : V ⊆ V)).trans hUV⟩
  choose V hV hv hVK using hN
  choose r hr hDecay using fun (i : D × Bool) ↦
    exists_cobordismFixedBoundary_family_common_actualEndReadoutJets hω hJ₀ hL₀ hL₁
      family hZero i.2 (hx i.1) (hV i.1) (hv i.1)
      (fun k t y ht hy ↦ hFrozen k (t,y) (hVK i.1 ⟨ht,hy⟩)) (hTrans i.1)
  let : Fintype D := Fintype.ofFinite D
  by_cases h : (Finset.univ : Finset (D × Bool)).Nonempty
  · let γ := Finset.univ.inf' h r
    refine ⟨γ,(Finset.lt_inf'_iff h).2 (fun i _ ↦ hr i),?_⟩
    intro k d out input output u h₀
    exact (hDecay (d,out) k u h₀).of_le (Finset.inf'_le r (Finset.mem_univ (d,out)))
  · exact ⟨1,one_pos,fun _ d out ↦ (h ⟨(d,out),Finset.mem_univ _⟩).elim⟩

end JainFirst.Pairwise
