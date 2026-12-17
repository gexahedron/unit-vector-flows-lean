module

public import JainFirst.Floer.ConsecutiveBlockSeedFamily
public import JainFirst.Floer.AffineHarmonicBlockSeedNodal
public import JainFirst.Floer.AffineHarmonicBlockHamiltonianNodal
public import JainFirst.Floer.AffineHarmonicBlockSeedThin
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! Finite effective arity sums on the true positive and nodal cut of the same atlas. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFamilyFloerGeometry η hη (Base)
local notation "Single" => fun r ↦ blockSeedFloerGeometry r (η r) (hη r) (Base)

private def evaluateSlots (v w : ℂ) : (ℂ →L[ℝ] ℝ) →+ ℝ × ℝ where
  toFun K := (K v,K w)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem sewingPositiveHamiltonians_seedFamily_sum {q b n m N : ℕ}
    (hn : 2 ≤ n) (hN : n ≤ N) (C : SewingPatch O q b n m)
    (a : SewingParameters q b × ℂ) (x : M) :
    sewingPositiveHamiltonians (D) C a x = sewingPositiveHamiltonians (Base) C a x +
      ∑ r ∈ Finset.Icc 2 N, (sewingPositiveHamiltonians ((Single) r) C a x -
        sewingPositiveHamiltonians (Base) C a x) := by
  let f := fderivWithin ℝ (C.embed a.1) (C.componentDomain a.1).surface a.2
  have h := congrArg (evaluateSlots (f 1) (f Complex.I))
    (blockSeedFamilyFloerGeometry_form_sum_sub η hη (Base) hn hN C.parentLabels
      (C.parentDomain a.1) (C.embed a.1 a.2) x)
  simp only [map_add,map_sub,map_sum] at h
  simp only [sewingPositiveHamiltonians,sewingPullback,oneForm,← PolygonData.hamiltonianForm_apply]
  exact h

private theorem sewingNodalHamiltonians_seedFamily_sum {q b n m N : ℕ}
    (hm : 2 ≤ m) (hN : m ≤ N) (C : SewingPatch O q b n m)
    (a : SewingParameters q b × ℂ) (x : M) :
    sewingNodalHamiltonians (D) C a x = sewingNodalHamiltonians (Base) C a x +
      ∑ r ∈ Finset.Icc 2 N, (sewingNodalHamiltonians ((Single) r) C a x -
        sewingNodalHamiltonians (Base) C a x) := by
  have h := congrArg (evaluateSlots 1 Complex.I)
    (blockSeedFamilyFloerGeometry_form_sum_sub η hη (Base) hm hN C.componentLabels
      (C.componentDomain a.1) a.2 x)
  simp only [map_add,map_sub,map_sum] at h
  have hSlots (G : FloerGeometry (form := form) L) :
      evaluateSlots 1 Complex.I
        ((G.polygonData m C.componentLabels (C.componentDomain a.1)).hamiltonianForm a.2 x) =
        sewingNodalHamiltonians G C a x := by
    change (_,_) = _
    simp only [sewingNodalHamiltonians,PolygonData.hamiltonianForm_apply,one_re,one_im,I_re,I_im,
      one_mul,zero_mul,add_zero,zero_add]
  simpa only [hSlots] using h

set_option maxHeartbeats 3400000 in
/-- The finite effective sum of the genuine signed coefficient germs has both exact readbacks. -/
theorem DomainTree.affineHarmonicBlockSeedFamily_signed_germ
    (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1))
    (p : SewingParameters T.edges T.bodyCount) (z : ℂ)
    (hp : ∀ e, 0 ≤ p.1 e) (hz : (p,z) ∈ (T.affineNormalizedCenteredSewingPatch hT v).region) :
    let C := T.affineNormalizedCenteredSewingPatch hT v
    let Source := SewingParameters T.edges T.bodyCount × ℂ
    ∃ (V : Set Source) (K : Source → M → ℝ × ℝ), IsOpen V ∧ (p,z) ∈ V ∧
      ContMDiffOn (𝓘(ℝ,Source).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun q : Source × M ↦ K q.1 q.2) ((V ∩ C.region) ×ˢ univ) ∧
      (∀ q ∈ V ∩ C.region, SewingPositive q.1 → K q = sewingPositiveHamiltonians (D) C q) ∧
      (SewingNodal p → K (p,z) = sewingNodalHamiltonians (D) C (p,z)) := by
  intro C Source
  let n := T.sewnArity
  let m := T.arity v
  let R := Finset.Icc 2 (max n m)
  obtain ⟨V₀,K₀,hV₀,hM₀,hS₀,hP₀,hN₀⟩ :=
    T.affineHarmonicBlockHamiltonian_signed_germ hT P J hJ degree v p z hp hz
  have hSeed (r : ℕ) :=
    T.affineHarmonicBlockSeedHamiltonian_signed_germ hT P J hJ degree r (η r) (hη r) v p z hp hz
  choose V K hV hM hS hP hN using hSeed
  let W := V₀ ∩ ⋂ r ∈ R, V r
  let F (q : Source) (x : M) := K₀ q x + ∑ r ∈ R, (K r q x - K₀ q x)
  have hW : IsOpen W := hV₀.inter (isOpen_biInter_finset fun r _ ↦ hV r)
  have hMW : (p,z) ∈ W := ⟨hM₀,mem_iInter₂.mpr fun r _ ↦ hM r⟩
  have hVsub (r : ℕ) (hr : r ∈ R) : W ⊆ V r := fun _ h ↦ mem_iInter₂.mp h.2 r hr
  let S := (W ∩ C.region) ×ˢ (univ : Set M)
  have hSub₀ : S ⊆ (V₀ ∩ C.region) ×ˢ univ := fun _ h ↦ ⟨⟨h.1.1.1,h.1.2⟩,h.2⟩
  have hSub (r : ℕ) (hr : r ∈ R) : S ⊆ (V r ∩ C.region) ×ˢ univ :=
    fun _ h ↦ ⟨⟨hVsub r hr h.1.1,h.1.2⟩,h.2⟩
  have hSsub₀ := hS₀.mono hSub₀
  have hSsub (r : ℕ) (hr : r ∈ R) := (hS r).mono (hSub r hr)
  have hTotal : ContMDiffOn (𝓘(ℝ,Source).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun q : Source × M ↦ F q.1 q.2) S := by
    refine (hSsub₀.add (contMDiffOn_finsetSum fun r hr ↦ (hSsub r hr).sub hSsub₀)).congr ?_
    intro a _
    rfl
  refine ⟨W,F,hW,hMW,hTotal,?_ ,?_⟩
  · intro q hq hpos
    funext x
    change K₀ q x + ∑ r ∈ R, (K r q x - K₀ q x) = _
    rw [congrFun (hP₀ q ⟨hq.1.1,hq.2⟩ hpos) x,
      sewingPositiveHamiltonians_seedFamily_sum P J hJ degree η hη (T.sewnArity_stable hT)
        (Nat.le_max_left n m) C q x]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [congrFun (hP r q ⟨hVsub r hr hq.1,hq.2⟩ hpos) x]
  · intro hnodal
    funext x
    change K₀ (p,z) x + ∑ r ∈ R, (K r (p,z) x - K₀ (p,z) x) = _
    rw [congrFun (hN₀ hnodal) x,sewingNodalHamiltonians_seedFamily_sum P J hJ degree η hη
      (hT.1 v) (Nat.le_max_right n m) C (p,z) x]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [congrFun (hN r hnodal) x]

set_option maxHeartbeats 2700000 in
theorem blockSeedFamilyFloerGeometry_harmonicAtlas_thinAgreement :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      ∀ p z, (p,z) ∈ C.thin → SewingPositive p →
        let Q := (D).polygonData m C.componentLabels (C.componentDomain p)
        (∀ w x, sewingPullback D C p z w x = oneForm Q z w x) ∧
          ((D).polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z) =
            Q.complexStructure z := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v p z hz hp
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let n := T.sewnArity
  let m := T.arity v
  have hMem : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount n m :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  have hBase := blockFloerGeometry_harmonicAtlas_thinAgreement P J hJ degree _ _ _ _ C hMem p z hz hp
  have hSeed (r : ℕ) := blockSeedFloerGeometry_harmonicAtlas_thinAgreement P J hJ degree r (η r) (hη r)
    _ _ _ _ C hMem p z hz hp
  refine ⟨fun w x ↦ ?_,?_⟩
  · have hB := hBase.1 w x
    simp only [sewingPullback,oneForm,← PolygonData.hamiltonianForm_apply] at hB ⊢
    rw [blockSeedFamilyFloerGeometry_form_sum_sub η hη (Base) (T.sewnArity_stable hT) (Nat.le_max_left n m),
      blockSeedFamilyFloerGeometry_form_sum_sub η hη (Base) (hT.1 v) (Nat.le_max_right n m)]
    simp only [add_apply,sum_apply,sub_apply]
    rw [hB]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    have he := (hSeed r).1 w x
    simp only [sewingPullback,oneForm,← PolygonData.hamiltonianForm_apply] at he
    rw [he]
  · simpa only [blockSeedFamilyFloerGeometry_structure] using hBase.2

end JainFirst.NativeInterface.V2
