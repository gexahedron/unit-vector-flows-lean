module

public import JainFirst.Floer.ConsecutiveBlockSeedClusters
public import JainFirst.Floer.ConsecutiveBlockSeedCovectorModels
public import JainFirst.Floer.ConsecutiveBlockCoreTreeReadback
import all JainFirst.Floer.ConsecutiveBlockCoreTreeReadback
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! The signed arity selector uses the same actual limiting block layout. -/

public noncomputable section

open Complex Function Set

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)} {φ : ℕ → DiscAutomorphism}
  {π : Fin (n+2) → Fin (m+2)} (hm : 1 ≤ m) (hφ : V4.ComponentLimit X Y ds d φ π)

local notation "L" => componentLimit_projectiveBlockCoreLayout hm hφ

theorem componentLimit_projectiveSeedRegular (B : ConsecutiveMarkBlock (m+1)) (hB : B.first ≠ B.last) :
    BlockSeedProjectiveRegular ((L).block B) (L).marks := by
  refine ⟨componentLimit_seed_blockMarks_finite hm hφ B,?_⟩
  change _root_.JainFirst.NativeInterface.V2.ConsecutiveMarkBlock.width
      ((componentLimit_blockLayout hm hφ).expandBlock B)
      (projectiveBlockSeedCoordinates ((componentLimit_blockLayout hm hφ).expandBlock B)
        (componentProjectiveMarks d π)) ≠ 0
  rw [componentLimit_seed_blockWidth hm hφ B,ConsecutiveMarkBlock.width]
  exact sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne (Ne.symm hB))

theorem componentLimit_projectiveSeedSelector_layout (r : ℕ) (B : ConsecutiveMarkBlock (m+1)) :
    projectiveBlockSeedSelector r ((L).block B) (L).marks = blockSeedSelector r (finiteCoordinate d) B :=
  componentLimit_projectiveBlockSeedSelector_eq hm hφ r B

variable {n' m' : ℕ} {X' : Fin (n'+1) → O} {Y' : Fin (m'+1) → O}
  {ds' : ℕ → PolygonDomain n'} {d' : PolygonDomain m'}

/-- The same arity-neutral layout has exact seed values and all needed finite marks. -/
theorem exists_projectiveSeedLayout_of_componentArity (r : ℕ) (hm' : 2 ≤ m')
    (h : ∃ (a b : ℕ) (hn : n' = a+1) (hm : m' = b+1),
      ∃ π : Fin (a+2) → Fin (b+2),
        V4.ComponentLimit
          (fun i ↦ X' (Fin.cast (congrArg (·+1) hn.symm) i))
          (fun i ↦ Y' (Fin.cast (congrArg (·+1) hm.symm) i))
          (fun k ↦ hn ▸ ds' k) (hm ▸ d') φ π) :
    ∃ ℒ : ProjectiveCoreComponentLayout ds' d' φ,
      (∀ B, B.first ≠ B.last → BlockSeedProjectiveRegular (ℒ.block B) ℒ.marks) ∧
      (∀ B, projectiveBlockSeedSelector r (ℒ.block B) ℒ.marks = blockSeedSelector r (finiteCoordinate d') B) := by
  obtain ⟨a,b,rfl,rfl,π,hφ⟩ := h
  have hb : 1 ≤ b := by omega
  have hφ' : V4.ComponentLimit X' Y' ds' d' φ π := by simpa only [Fin.cast_refl,id_eq] using hφ
  exact ⟨componentLimit_projectiveBlockCoreLayout hb hφ',componentLimit_projectiveSeedRegular hb hφ',
    componentLimit_projectiveSeedSelector_layout hb hφ' r⟩

end JainFirst.NativeInterface.V2
