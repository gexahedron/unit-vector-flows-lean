module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.Escape.Main

/-!
# Assembly of `cylindrical-test-curves--image-end-residual-regularity` from the package statements (agent `ier`)

Machine-checked plan (`research/agents/cyl_end_data/image_end/survey/PLAN.md`): the package statements of
`Interfaces.lean`, taken as **explicit hypotheses**, imply the action and the image part of the weight cap; the only
other inputs are proved theorems (package CT `exists_finalStrip_of_endStrip`, `escapeNeighbourhood`). Nothing about
the open packages is proved here.

* `imageChordTransport`: package CT (proved).
* `imageEndResidualRegularity_of_packages`: JC, RR, FT ⟹ `ImageEndResidualRegularity`. The family is the literal
  `p ↦ Q.data p (insert edge s, true)`, in its exact final frame `imageFinal Q s p`; a new selection inside `Q`.
* `imageEndWeightCap_of_sections`: SA ⟹ `ImageEndWeightCap` (the cap is the minimum of the windows of the finitely
  many stages; it depends on the height and the collar only).
* `imageEndRegular_allStages`: one residual set for all stages.
* `imageEnd_hypotheses_at_height`: at **every** height with the compact end hypotheses of all indices (in particular
  the retained one, without a new selection), the escape neighbourhood of `escapeNeighbourhood` supplies, for every
  collar inside it and every end family over it, the image-end visits that the action takes.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalEndData.Escape

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Λ" => HilbertParameters
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "P" => originalHeightData hJ₀ (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

/-- **Package CT (proved).** -/
theorem imageChordTransport : ImageChordTransport G φ edge hR := by
  intro a s A hH x y u
  exact exists_finalStrip_of_endStrip G φ hR edge s hH u

/-- **The plan, machine-checked.** The packages JC, RR, FT (and the proved CT) imply the action. -/
theorem imageEndResidualRegularity_of_packages (hJC : ImageJointCentres G φ edge hR)
    (hRR : ImageFinalResidual G φ edge hR) (hFT : ImageFrameTransport G φ edge hR) :
    ImageEndResidualRegularity G φ edge hR := by
  intro a hEnd hFinite U hU Q hVis δ hW s
  obtain ⟨hδ, hWs⟩ := hW
  obtain ⟨r, η, hδη, hηr, hSec⟩ := hWs s
  have hRes := hRR a hFinite U hU Q s δ r η hδ hδη hηr hSec (by
    intro p x y v F T C hC0 hC1 hFred hns
    exact hJC a U hU Q s p (hVis p s) δ hδ v F T C hC0 hC1 hFred hns)
  filter_upwards [hRes] with p hp
  intro x y u hu
  have hH : (Q.data p (imageIndex edge s)).hamiltonian = (P a (imageIndex edge s)).hamiltonian :=
    Q.sameHamiltonian p (imageIndex edge s)
  obtain ⟨x', y', v, hv, hns⟩ := imageChordTransport G φ edge hR a s _ hH u
  exact hFT a s _ hH δ u ⟨x', y', v, hv, hp v (hns hu)⟩

/-- **The image part of the weight cap from package SA.** The cap is the minimum of the stage windows. -/
theorem imageEndWeightCap_of_sections (hSA : ImageUniformSections G φ edge hR) :
    ImageEndWeightCap G φ edge hR := by
  intro a hEnd hFinite U hU
  choose r hr η hη hηr hSec using hSA a hEnd hFinite U hU
  have hS : (Finset.univ : Finset (Finset E)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hS η, (Finset.lt_inf'_iff hS).2 fun s _ ↦ hη s,
    fun Q δ hδ hδε ↦ ⟨hδ, fun s ↦ ?_⟩⟩
  refine ⟨r s, η s, hδε.trans_le (Finset.inf'_le η (Finset.mem_univ s)), hηr s, ?_⟩
  intro p x y v
  exact hSec s Q p v

/-- One residual set for all stages at once (finitely many stages). -/
theorem imageEndRegular_allStages (h : ImageEndResidualRegularity G φ edge hR) (a : D → Vec3)
    (hEnd : ∀ s : Finset E,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel (imageIndex edge s).1)
        (P a (imageIndex edge s)) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge (imageIndex edge s)))
    (hFinite : ∀ s : Finset E, Finite (EndChord G edge hR (P a (imageIndex edge s)) (imageIndex edge s)))
    (U : Set Pt) (hU : EndCollar G edge hJ₀ Up hUp hR a U) (Q : EndFamily hJ₀ Up hUp a U)
    (hVis : ∀ (p : Λ) (s : Finset E),
      EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s))
    (δ : ℝ) (hW : ImageEndWeight G φ edge hR a U Q δ) :
    ∀ᶠ p in residual Λ, ∀ s : Finset E, ImageEndRegular G φ edge hR a U Q p s δ :=
  Filter.eventually_all.2 fun s ↦ h a hEnd hFinite U hU Q hVis δ hW s

/-- **Hypothesis tracing at a given height (no selection).** At every height with the compact end hypotheses of
all indices — in particular the one retained height — the escape neighbourhood `N` of `escapeNeighbourhood`
(node `end-escape-collar`) has: for every collar `U ⊆ N` and every end family `Q` over `U`, the image-end visits
taken by the action, and the image parts of `hEnd`, `hFinite`. -/
theorem imageEnd_hypotheses_at_height (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) :
    ∃ N : Set Pt, N ∈ 𝓝ˢ (endChordStarts G edge hJ₀ Up hUp hR a) ∧
      ∀ U ⊆ N, EndCollar G edge hJ₀ Up hUp hR a U → ∀ Q : EndFamily hJ₀ Up hUp a U,
        (∀ (p : Λ) (s : Finset E),
          EndVisits G edge hJ₀ Up hUp hR a U (Q.data p (imageIndex edge s)) (imageIndex edge s)) := by
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hJ₀ Up hUp hR a hEnd hFinite
  exact ⟨N, hN, fun U hUN hU Q p s ↦ (hEsc U hUN hU Q p (imageIndex edge s)).2⟩

/-- **The plan at a given height.** With the packages, at every height with the compact end hypotheses, for every
collar inside the escape neighbourhood, every end family over it and every weight with `ImageEndWeight`, every stage
has residually many regular parameters; and below the cap of SA every positive weight is such a weight. -/
theorem imageEnd_at_height_of_packages (hSA : ImageUniformSections G φ edge hR)
    (hJC : ImageJointCentres G φ edge hR) (hRR : ImageFinalResidual G φ edge hR)
    (hFT : ImageFrameTransport G φ edge hR) (a : D → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1) (P a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i)) :
    ∃ N : Set Pt, N ∈ 𝓝ˢ (endChordStarts G edge hJ₀ Up hUp hR a) ∧
      ∀ U ⊆ N, EndCollar G edge hJ₀ Up hUp hR a U →
        (∃ ε > (0 : ℝ), ∀ (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ), 0 < δ → δ < ε →
          ImageEndWeight G φ edge hR a U Q δ) ∧
        ∀ (Q : EndFamily hJ₀ Up hUp a U) (δ : ℝ), ImageEndWeight G φ edge hR a U Q δ →
          ∀ᶠ p in residual Λ, ∀ s : Finset E, ImageEndRegular G φ edge hR a U Q p s δ := by
  obtain ⟨N, hN, hVis⟩ := imageEnd_hypotheses_at_height G φ edge hR a hEnd hFinite
  refine ⟨N, hN, fun U hUN hU ↦ ⟨?_, fun Q δ hW ↦ ?_⟩⟩
  · exact imageEndWeightCap_of_sections G φ edge hR hSA a (fun s ↦ hEnd _) (fun s ↦ hFinite _) U hU
  · exact imageEndRegular_allStages G φ edge hR
      (imageEndResidualRegularity_of_packages G φ edge hR hJC hRR hFT) a (fun s ↦ hEnd _)
      (fun s ↦ hFinite _) U hU Q (hVis U hUN hU Q) δ hW

end JainFirst.Unconditional.CylindricalEndData.ImageEnd
