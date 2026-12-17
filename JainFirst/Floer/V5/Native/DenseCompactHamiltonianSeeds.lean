module

public import JainFirst.Floer.V5.Native.CompactHamiltonianSeedFamilies
public import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Bases

/-! A countable family of smooth seeds is dense among the smooth fields in
the actual compact-source (C^1) topology. Every arity receives every seed. -/

open Function Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H] [LocallyCompactSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]

local notation "P" => HamiltonianSeedParameters
local notation "Field" k => C^k⟮I, M; 𝓘(ℝ,F), F⟯

/-- The actual (C^1) field underlying a smooth compact-source seed. -/
def hamiltonianSeedToC1 (f : Field ∞) : Field 1 :=
  ⟨f, f.contMDiff.of_le (by simp)⟩

set_option maxHeartbeats 1300000 in
/-- A countable smooth family contains arbitrary smooth seeds in its (C^1)
closure. The actual positive singleton directions are indexed by arity and seed. -/
theorem exists_denseCompactHamiltonianSeedFamily :
    ∃ (f : ℕ → Field ∞) (w : ℕ → ℝ) (A : ℕ → M → P →L[ℝ] F),
      (∀ j, 0 < w j) ∧
      (∀ r, ContMDiff I 𝓘(ℝ,P →L[ℝ] F) ∞ (A r)) ∧
      (∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f))) ∧
      ∀ r s j x, A r x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
        if s = r then w (Nat.pair s j) • f j x else 0 := by
  classical
  let : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let : SecondCountableTopology (Field 1) :=
    ContMDiffMap.secondCountableTopology_manifoldWeakWhitney_of_sigmaCompact
  let S : Set (Field 1) := {g | ContMDiff I 𝓘(ℝ,F) ∞ g}
  let : SecondCountableTopology S := Subtype.secondCountableTopology S
  have : Nonempty S := ⟨⟨0,contMDiff_const⟩⟩
  let g (j : ℕ) : S := denseSeq S j
  let f (j : ℕ) : Field ∞ := ⟨(g j).1,(g j).2⟩
  have hDense (u : Field ∞) : hamiltonianSeedToC1 u ∈ closure (range (hamiltonianSeedToC1 ∘ f)) := by
    let v : S := ⟨hamiltonianSeedToC1 u,u.contMDiff⟩
    have hv : v ∈ closure (range g) := denseRange_denseSeq S v
    change v.val ∈ closure (range (hamiltonianSeedToC1 ∘ f))
    exact map_mem_closure (f := (Subtype.val : S → (Field 1))) continuous_subtype_val hv
      (by rintro _ ⟨j,rfl⟩; exact ⟨j,rfl⟩)
  obtain ⟨w,A,hw,hA,_,hRead⟩ :=
    exists_compactHamiltonianSeedFamily (fun j ↦ (Nat.unpair j).1) (fun j ↦ f (Nat.unpair j).2)
  exact ⟨f,w,A,hw,hA,hDense,fun r s j x ↦ by rw [hRead,Nat.unpair_pair]⟩

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [LocallyCompactSpace E] [LocallyCompactSpace H] [I.Boundaryless] [CompactSpace M]
  [CompleteSpace F] [SecondCountableTopology F] in
/-- Positive exact singleton actions and actual continuity of the underlying
(C^1) action place every smooth test action in the native parameter range closure. -/
theorem mem_closure_range_of_hamiltonianSeed_singletons
    (f : ℕ → Field ∞) (g : Field ∞)
    (hg : hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (C : P →L[ℝ] B) (T : (Field 1) → B) (hT : Continuous T)
    (r : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hRead : ∀ j, C (lp.single (1 : ℝ≥0∞) (Nat.pair r j) 1) =
      w (Nat.pair r j) • T (hamiltonianSeedToC1 (f j))) :
    T (hamiltonianSeedToC1 g) ∈ closure (range C) := by
  apply map_mem_closure hT hg
  rintro _ ⟨j,rfl⟩
  have hj := (hw (Nat.pair r j)).ne'
  refine ⟨(w (Nat.pair r j))⁻¹ • lp.single (1 : ℝ≥0∞) (Nat.pair r j) 1,?_⟩
  rw [map_smul,hRead,smul_smul,inv_mul_cancel₀ hj,one_smul]
  rfl

end JainFirst.Floer.V5.Native

