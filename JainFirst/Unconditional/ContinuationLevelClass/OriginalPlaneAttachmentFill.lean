module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalInteriorUnrepresentedWholeMark
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalWholeMarkConvergence

/-! Restore the original values at unrepresented finite plane attachments.
The actual plane shape makes every site interior. The existing original
interior estimate and finite-exception gluing retain the packing's clock;
the actual nearest-source forest then gives whole-domain leaf convergence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage ContinuationCentralSmallEnergy
  ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "IG" => ModelWithCorners.prod IR I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Actual original plane rescalings converge locally uniformly after
removing only sites carrying a represented smaller old chart. The
existing interior estimate fills all other finite exceptions. -/
theorem frozen_actual_plane_values_away_from_represented_sites
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hEdge : (hActual.shapes.shape parent).edge = none) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent))
      (P.map parent) atTop
      (P.domain parent \ {site | site ∈ P.attachment parent ∧
        ∃ child : Fin N, child ≠ parent ∧
          Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
            atTop (𝓝 site) ∧
          Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)}) := by
  have hDomain : P.domain parent = univ := by
    simpa only [hEdge,compactRootDomain] using (hActual.shapes.shape parent).domain_eq
  let S := P.domain parent \ {site | site ∈ P.attachment parent ∧
    ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 site) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)}
  change TendstoLocallyUniformlyOn
    (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent))
    (P.map parent) atTop S
  refine ContinuationLevelClass.original_whole_mark_neighbourhoods_restore_unpunctured_locally_uniform
    (S := S) (F := (P.attachment parent : Set ℂ)) (P.attachment parent).finite_toSet.isClosed
    ((Q.terminal parent).continuousOn_affine.mono sdiff_subset) ?_ ?_
  · exact (hActual.maps parent).values.mono (fun _ hz ↦ ⟨hz.1.1,hz.2⟩)
  · intro site hsite Vmark hMark
    have hInterior : site ∈ interior (P.domain parent) := by
      rw [hDomain,interior_univ]
      exact mem_univ site
    obtain ⟨r,hr,_,hImage⟩ := frozen_actual_interior_whole_mark_of_no_old_descendant
      hf gap Q R hMax hActual parent hsite.2 hInterior G he₀ he₀' he he' hReadS hLag₀ hLag₁
      hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB
      (fun h ↦ hsite.1.2 ⟨hsite.2,h⟩) Vmark hMark
    refine ⟨S ∩ ball site r,inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)),?_⟩
    filter_upwards [hImage] with n hn y hy
    exact hn hy.2

/-- A graph leaf of the actual nearest-source forest has whole-domain
locally uniform original plane values. No minimality of the stored
attachment set is required or inferred from a weak forest. -/
theorem frozen_actual_plane_graph_leaf_values_locally_uniform
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hEdge : (hActual.shapes.shape parent).edge = none)
    {ρ : Type} {roots : ρ → NativeBubbleRootDatum form}
    (F : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows F)
    (hLeaf : ∀ child : Fin N, ∀ site : ℂ, F.parent child ≠ some (parent,site)) :
    TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center parent) (P.scale parent))
      (P.map parent) atTop (P.domain parent) := by
  have hAway := frozen_actual_plane_values_away_from_represented_sites
    hf gap Q R hMax hActual parent G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB hEdge
  have hEmpty : {site | site ∈ P.attachment parent ∧
      ∃ child : Fin N, child ≠ parent ∧
        Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
          atTop (𝓝 site) ∧
        Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0)} =
      (∅ : Set ℂ) := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro site ⟨hSite,child,_,hAt,hSmall⟩
    obtain ⟨direct,hDirect⟩ := hNearest.exists_direct_child_at_represented_puncture
      parent hSite child hAt hSmall
    exact hLeaf direct site hDirect
  simpa only [hEmpty,sdiff_empty] using hAway

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_plane_values_away_from_represented_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_plane_values_away_from_represented_sites

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_plane_graph_leaf_values_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_plane_graph_leaf_values_locally_uniform
