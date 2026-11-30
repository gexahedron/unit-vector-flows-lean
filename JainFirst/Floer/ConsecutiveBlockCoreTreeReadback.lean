module

public import JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
public import JainFirst.Floer.ConsecutiveBlockBodyProjective
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
import all JainFirst.Floer.ConsecutiveBlockPlateaus
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterReadback
import all JainFirst.NativeInterface.V2.AffineEdgeRelative

/-! The same limiting mark layout controls both the angular and interior variations. -/

public noncomputable section

open Complex Filter Function Set
open scoped Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {O : Type} {n m : ℕ}

/-- The projective model of a literal stable component and its parent marks. -/
structure ProjectiveCoreComponentLayout (ds : ℕ → PolygonDomain n) (d : PolygonDomain m)
    (φ : ℕ → DiscAutomorphism) where
  block : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n
  marks : Fin n → ℂ
  marks_tendsto : ∀ j, Tendsto (fun k ↦ (outputFrame d).toFun ((φ k).invFun ((ds k).puncture j.succ)))
    atTop (𝓝 (marks j))
  angular_mask : ∀ (B : ConsecutiveMarkBlock m) (w : ℂ), w ≠ (finiteCoordinate d B.first : ℂ) →
    projectiveBlockMask marks (block B) w = blockMask (finiteCoordinate d) B w
  body_weight : ∀ (B : ConsecutiveMarkBlock m) (w : ℂ),
    projectiveBlockBodyWeight marks (block B) w = blockBodyWeight (finiteCoordinate d) B w
  core_coordinate : ∀ (B : ConsecutiveMarkBlock m) (w : ℂ),
    projectiveBlockCoreCoordinate marks (block B) w = blockCoreCoordinate (finiteCoordinate d) B w
  regular : ∀ w, (∀ i, w ≠ (finiteCoordinate d i : ℂ)) →
    BlockCoreProjectiveRegular (A := ℝ) block (fun _ ↦ marks) Prod.snd (0,w)
  angular_discard : ∀ B ∉ range block, ∀ w, (∀ i, w ≠ (finiteCoordinate d i : ℂ)) →
    ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 (marks,w),
      ∀ x : Fin n → ℝ, StrictMono x → (∀ j, q.1 j = realBoundaryPoint (x j)) →
        q.2 ≠ (x B.first : ℂ) → blockMask x B q.2 = 0
  body_discard : ∀ B ∉ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map block,
    ∀ w, (∀ i, w ≠ (finiteCoordinate d i : ℂ)) →
      ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 (marks,w),
        ∀ x : Fin n → ℝ, StrictMono x → (∀ j, q.1 j = realBoundaryPoint (x j)) → blockBodyWeight x B q.2 = 0

namespace ProjectiveCoreComponentLayout

variable {ds : ℕ → PolygonDomain n} {d : PolygonDomain m} {φ : ℕ → DiscAutomorphism}
  (L : ProjectiveCoreComponentLayout ds d φ)

/-- Only blocks with distinct limiting endpoints enter the interior sum. -/
def bodyBlock : {B : ConsecutiveMarkBlock m // B.first ≠ B.last} ↪ ConsecutiveMarkBlock n :=
  ⟨fun B ↦ L.block B.val, fun _ _ h ↦ Subtype.ext (L.block.injective h)⟩

theorem bodyBlock_mem_range_iff {B : ConsecutiveMarkBlock n} :
    B ∈ range L.bodyBlock ↔ B ∈ (Finset.univ.filter (fun C : ConsecutiveMarkBlock m ↦ C.first ≠ C.last)).map L.block := by
  constructor
  · rintro ⟨C,rfl⟩
    exact Finset.mem_map.mpr ⟨C.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.property⟩,rfl⟩
  · intro h
    obtain ⟨C,hC,rfl⟩ := Finset.mem_map.mp h
    exact ⟨⟨C,(Finset.mem_filter.mp hC).2⟩,rfl⟩

theorem body_discard_of_not_mem_range {B : ConsecutiveMarkBlock n} (hB : B ∉ range L.bodyBlock)
    (w : ℂ) (hw : ∀ i, w ≠ (finiteCoordinate d i : ℂ)) :
    ∀ᶠ q : (Fin n → ℂ) × ℂ in 𝓝 (L.marks,w),
      ∀ x : Fin n → ℝ, StrictMono x → (∀ j, q.1 j = realBoundaryPoint (x j)) → blockBodyWeight x B q.2 = 0 :=
  L.body_discard B (fun h ↦ hB (L.bodyBlock_mem_range_iff.mpr h)) w hw

end ProjectiveCoreComponentLayout

variable {X : Fin (n+1) → O} {Y : Fin (m+1) → O}
  {ds : ℕ → PolygonDomain n} {d : PolygonDomain m} {φ : ℕ → DiscAutomorphism}

section Component

variable {r s : ℕ} {X' : Fin (r+2) → O} {Y' : Fin (s+2) → O}
  {ds' : ℕ → PolygonDomain (r+1)} {d' : PolygonDomain (s+1)}
  {π : Fin (r+2) → Fin (s+2)} (hs : 1 ≤ s) (hφ : V4.ComponentLimit X' Y' ds' d' φ π)

set_option maxHeartbeats 1100000 in
/-- The exact shared projective layout of one observed stable component. -/
def componentLimit_projectiveBlockCoreLayout : ProjectiveCoreComponentLayout ds' d' φ := by
  let L := componentLimit_blockLayout hs hφ
  let e : ConsecutiveMarkBlock (s+1) ↪ ConsecutiveMarkBlock (r+1) := ⟨L.expandBlock,L.expandBlock_injective⟩
  refine ⟨e,componentProjectiveMarks d' π,?_,componentLimit_projectiveBlockMask_eq hs hφ,
    componentLimit_projectiveBlockBodyWeight_eq hs hφ,componentLimit_projectiveBlockCoreCoordinate_eq hs hφ,
    ?_,componentLimit_unexpandedMask_eventually_eq_zero hs hφ,?_⟩
  · intro j
    exact (DomainTree.outputFrame_toFun_continuous d').continuousAt.tendsto.comp (hφ.2.2.1 j.succ)
  · intro w hw
    refine ⟨fun B ↦ (componentLimit_projectiveBlockMask_guards hs hφ B w (hw B.first)).1,
      fun B ↦ (componentLimit_projectiveBlockMask_guards hs hφ B w (hw B.first)).2.1,
      fun B ↦ (componentLimit_projectiveBlockMask_guards hs hφ B w (hw B.first)).2.2,
      fun B hB ↦ (componentLimit_projectiveBlockBody_guards hs hφ B hB w (hw B.first)).1⟩
  · intro B hB w hw
    by_cases hR : B ∈ range e
    · obtain ⟨C,rfl⟩ := hR
      have hEq : C.first = C.last := by
        by_contra hNe
        exact hB (Finset.mem_map.mpr ⟨C,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hNe⟩,rfl⟩)
      have hC : C = ConsecutiveMarkBlock.singleton C.first :=
        Subtype.ext (Prod.ext rfl hEq.symm)
      rw [hC]
      exact componentLimit_expandedSingletonBodyWeight_eventually_eq_zero hs hφ C.first w (hw C.first)
    · exact componentLimit_unexpandedBodyWeight_eventually_eq_zero hs hφ B hR w hw

theorem componentLimit_projectiveBlockCoreLayout_marks :
    (componentLimit_projectiveBlockCoreLayout hs hφ).marks = componentProjectiveMarks d' π := by
  rfl

theorem componentLimit_projectiveBlockCoreLayout_first (B : ConsecutiveMarkBlock (s+1)) :
    let L := componentLimit_projectiveBlockCoreLayout hs hφ
    L.marks (L.block B).first = realBoundaryPoint (finiteCoordinate d' B.first) :=
  componentLimit_expandedBlock_first_mark hs hφ B

theorem componentLimit_projectiveBlockCoreLayout_labels (B : ConsecutiveMarkBlock (s+1)) :
    let L := componentLimit_projectiveBlockCoreLayout hs hφ
    (X' (L.block B).first.castSucc,X' (L.block B).last.succ) = (Y' B.first.castSucc,Y' B.last.succ) :=
  componentLimit_expandBlock_labels hs hφ B

end Component

/-- A single layout retains the actual ordered angular labels and the interior body terms. -/
theorem exists_projectiveBlockCoreLayout_withLabels_of_componentArity (hm : 2 ≤ m)
    (h : ∃ (r s : ℕ) (hn : n = r+1) (hm : m = s+1),
      ∃ π : Fin (r+2) → Fin (s+2),
        V4.ComponentLimit
          (fun i ↦ X (Fin.cast (congrArg (·+1) hn.symm) i))
          (fun i ↦ Y (Fin.cast (congrArg (·+1) hm.symm) i))
          (fun k ↦ hn ▸ ds k) (hm ▸ d) φ π) :
    ∃ L : ProjectiveCoreComponentLayout ds d φ,
      (∀ B, L.marks (L.block B).first = realBoundaryPoint (finiteCoordinate d B.first)) ∧
      (∀ B, (X (L.block B).first.castSucc,X (L.block B).last.succ) = (Y B.first.castSucc,Y B.last.succ)) := by
  obtain ⟨r,s,rfl,rfl,π,hφ⟩ := h
  have hs : 1 ≤ s := by omega
  have hφ' : V4.ComponentLimit X Y ds d φ π := by simpa only [Fin.cast_refl,id_eq] using hφ
  exact ⟨componentLimit_projectiveBlockCoreLayout hs hφ',componentLimit_projectiveBlockCoreLayout_first hs hφ',
    componentLimit_projectiveBlockCoreLayout_labels hs hφ'⟩

/-- Pass from an actual indexed component witness to the arity-independent projective model. -/
theorem exists_projectiveBlockCoreLayout_of_componentArity (hm : 2 ≤ m)
    (h : ∃ (r s : ℕ) (hn : n = r+1) (hm : m = s+1),
      ∃ π : Fin (r+2) → Fin (s+2),
        V4.ComponentLimit
          (fun i ↦ X (Fin.cast (congrArg (·+1) hn.symm) i))
          (fun i ↦ Y (Fin.cast (congrArg (·+1) hm.symm) i))
          (fun k ↦ hn ▸ ds k) (hm ▸ d) φ π) :
    Nonempty (ProjectiveCoreComponentLayout ds d φ) := by
  obtain ⟨L,_,_⟩ := exists_projectiveBlockCoreLayout_withLabels_of_componentArity hm h
  exact ⟨L⟩

end JainFirst.NativeInterface.V2
