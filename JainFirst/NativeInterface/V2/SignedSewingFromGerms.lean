module

public import JainFirst.NativeInterface.V2.SignedCompatibleStructureExtension
public import JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.V2.SignedCompatibleStructureExtension

/-! Local signed coefficient germs yield the full signed extension required
by sewing compatibility, with exact readback on the actual nonnegative trace. -/

open Set TauCeti
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {q b m n : ℕ}

def sewingNonnegativeTrace (q b : ℕ) : Set (SewingParameters q b × ℂ) :=
  {w | ∀ e, 0 ≤ w.1.1 e}

theorem isClosed_sewingNonnegativeTrace (q b : ℕ) :
    IsClosed (sewingNonnegativeTrace q b) := by
  rw [show sewingNonnegativeTrace q b =
      ⋂ e : Fin q, {w : SewingParameters q b × ℂ | 0 ≤ w.1.1 e} by
    ext w
    simp only [sewingNonnegativeTrace,mem_iInter,mem_ofPred_eq]]
  exact isClosed_iInter fun e ↦ isClosed_le continuous_const
    ((continuous_apply e).comp (continuous_fst.comp continuous_fst))

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {J₀ : SmoothAlmostComplexStructure I M}

local notation "Source" => (SewingParameters q b × ℂ)

/-- Local smooth representatives over the actual nonnegative trace suffice
for the signed extension in sewing compatibility. The common positive,
nodal, and thin data are the literal values on the prescribed patch. -/
theorem sewingCompatible_of_signedGerms (h₀ : form.Compatible J₀)
    (D : Geometry (form := form) L) (C : SewingPatch O q b n m)
    (K : Source → M → ℝ × ℝ) (J : Source → SmoothAlmostComplexStructure I M)
    (hK : ∀ a ∈ C.region ∩ sewingNonnegativeTrace q b, ∃ (W : Set Source) (R : Source → M → ℝ × ℝ),
      IsOpen W ∧ a ∈ W ∧
      ContMDiffOn ((𝓘(ℝ,Source)).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun p : Source × M ↦ R p.1 p.2) ((W ∩ C.region) ×ˢ univ) ∧
      ∀ p ∈ W ∩ (C.region ∩ sewingNonnegativeTrace q b), ∀ x, R p x = K p x)
    (hJ : ∀ a ∈ C.region ∩ sewingNonnegativeTrace q b,
      ∃ (W : Set Source) (R : Source → SmoothAlmostComplexStructure I M),
        IsOpen W ∧ a ∈ W ∧ (∀ p ∈ W ∩ C.region, form.Compatible (R p)) ∧
        SignedSourcePartition.SmoothSignedStructures R (W ∩ C.region) ∧
        ∀ p ∈ W ∩ (C.region ∩ sewingNonnegativeTrace q b), R p = J p)
    (hPositive : ∀ p z, (p,z) ∈ C.region → SewingPositive p →
      (∀ x, (K (p,z) x).1 = sewingPullback D C p z 1 x ∧
        (K (p,z) x).2 = sewingPullback D C p z Complex.I x) ∧
      J (p,z) = (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z))
    (hNodal : ∀ p z, (p,z) ∈ C.region → SewingNodal p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ x, (K (p,z) x).1 = Q.hamiltonianReal z x ∧
        (K (p,z) x).2 = Q.hamiltonianImag z x) ∧ J (p,z) = Q.complexStructure z)
    (hThin : ∀ p z, (p,z) ∈ C.thin → SewingPositive p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ v x, sewingPullback D C p z v x = oneForm Q z v x) ∧
      (D.polygonData n C.parentLabels (C.parentDomain p)).complexStructure
        (C.embed p z) = Q.complexStructure z) : SewingCompatible D C := by
  obtain ⟨A,hAS,hA⟩ := exists_smoothSignedCoefficient (isClosed_sewingNonnegativeTrace q b) K hK
  obtain ⟨B,_,hBS,hB⟩ := exists_smoothSignedCompatibleStructure h₀
    (isClosed_sewingNonnegativeTrace q b) J hJ
  have hFst : ContMDiff 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.mpr contDiff_fst
  have hSnd : ContMDiff 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contMDiff_iff_contDiff.mpr contDiff_snd
  refine ⟨fun p x ↦ (A p x).1,fun p x ↦ (A p x).2,B,
    hFst.comp_contMDiffOn hAS,hSnd.comp_contMDiffOn hAS,hBS,?_,?_,hThin⟩
  · intro p z hr hp
    have ht : (p,z) ∈ C.region ∩ sewingNonnegativeTrace q b := ⟨hr,fun e ↦ (hp e).le⟩
    obtain ⟨hS,hP⟩ := hPositive p z hr hp
    refine ⟨fun x ↦ ?_,(hB _ ht).trans hP⟩
    change (A (p,z) x).1 = _ ∧ (A (p,z) x).2 = _
    rw [hA _ ht x]
    exact hS x
  · intro p z hr hp
    have ht : (p,z) ∈ C.region ∩ sewingNonnegativeTrace q b :=
      ⟨hr,fun e ↦ le_of_eq (hp e).symm⟩
    obtain ⟨hS,hP⟩ := hNodal p z hr hp
    refine ⟨fun x ↦ ?_,(hB _ ht).trans hP⟩
    change (A (p,z) x).1 = _ ∧ (A (p,z) x).2 = _
    rw [hA _ ht x]
    exact hS x

end JainFirst.NativeInterface.V2
