module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedParameters
public import JainFirst.Pairwise.NativeRelativeContinuationCompact
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Actual smooth families for the uniform compact-parameter estimate

Both the affine one-way members and the fixed-relative-parameter round
trip are packaged as jointly smooth families with their literal original
frozen data.  A fixed source translation keeps the same parameter and
has an exact pointwise readback; it does not select new data.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

section Affine

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (b c : Λ)

/-- The same affine original members, packaged before any real parameter
is chosen. -/
def affineSmoothFamily : SmoothFamily form where
  hamiltonian := ⟨fun q ↦ (affineMember F b c q.1.1).hamiltonian (q.1.2,q.2),
    affineMember_jointSmooth_hamiltonian F b c⟩
  complexStructure := (SmoothFamily.constant D₀).complexStructure
  tame := (SmoothFamily.constant D₀).tame
  invariant := (SmoothFamily.constant D₀).invariant

/-- Freezing the smooth package returns exactly the original member. -/
theorem affineSmoothFamily_data (a : ℝ) :
    (affineSmoothFamily F b c).data a = affineMember F b c a := by
  apply data_eq_of_agreesAt
  intro z
  constructor
  · intro x
    rfl
  · intro x
    change ((SmoothFamily.constant D₀).data a).complexStructure.tangentEndomorphism (z,x) = _
    exact ((SmoothFamily.constant_agrees D₀ a z).2 x).trans
      (congrArg (fun J ↦ J.tangentEndomorphism (z,x))
        (affineMember_sameComplexStructure F b c a)).symm

end Affine

section Moving

variable {A : StripData form} {O K : Set M}
  (Kfirst Ksecond : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bfirst bsecond : Λ) (c : Λ × Λ)

/-- The relative parameter pair is fixed while the geometric neck varies. -/
theorem translatedData_fixedDirection_jointSmooth :
    ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦
        (translatedData Kfirst Ksecond bfirst bsecond q.1.1 c).hamiltonian
          (q.1.2,q.2)) := by
  have hT : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (ℝ × R2) × M ↦ q.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have hz : ContMDiff ((𝓘(ℝ).prod S).prod I) S ∞
      (fun q : (ℝ × R2) × M ↦ q.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hc : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ, Λ × Λ) ∞
      (fun _ : (ℝ × R2) × M ↦ c) := contMDiff_const
  have hTc : ContMDiff ((𝓘(ℝ).prod S).prod I) 𝓘(ℝ, ℝ × (Λ × Λ)) ∞
      (fun q : (ℝ × R2) × M ↦ (q.1.1,c)) := hT.prodMk_space hc
  have hsource : ContMDiff ((𝓘(ℝ).prod S).prod I)
      (𝓘(ℝ, ℝ × (Λ × Λ)).prod S) ∞
      (fun q : (ℝ × R2) × M ↦ ((q.1.1,c),q.1.2)) := hTc.prodMk hz
  have hfull : ContMDiff ((𝓘(ℝ).prod S).prod I)
      ((𝓘(ℝ, ℝ × (Λ × Λ)).prod S).prod I) ∞
      (fun q : (ℝ × R2) × M ↦ (((q.1.1,c),q.1.2),q.2)) :=
    hsource.prodMk contMDiff_snd
  have h := (translatedData_jointSmooth_hamiltonian Kfirst Ksecond bfirst bsecond).comp hfull
  exact h

/-- The actual translated relative round trip, not a separately selected
or parameterwise approximated continuation family. -/
def translatedMovingSmoothFamily : SmoothFamily form where
  hamiltonian := ⟨fun q ↦
    (translatedData Kfirst Ksecond bfirst bsecond q.1.1 c).hamiltonian (q.1.2,q.2),
    translatedData_fixedDirection_jointSmooth Kfirst Ksecond bfirst bsecond c⟩
  complexStructure := (SmoothFamily.constant (ContinuationData.ofStripData A)).complexStructure
  tame := (SmoothFamily.constant (ContinuationData.ofStripData A)).tame
  invariant := (SmoothFamily.constant (ContinuationData.ofStripData A)).invariant

/-- The whole frozen datum, including its original structure, is literal. -/
theorem translatedMovingSmoothFamily_data (T : ℝ) :
    (translatedMovingSmoothFamily Kfirst Ksecond bfirst bsecond c).data T =
      translatedData Kfirst Ksecond bfirst bsecond T c := by
  apply data_eq_of_agreesAt
  intro z
  constructor
  · intro x
    rfl
  · intro x
    change ((SmoothFamily.constant (ContinuationData.ofStripData A)).data T).complexStructure.tangentEndomorphism
      (z,x) = _
    exact ((SmoothFamily.constant_agrees (ContinuationData.ofStripData A) T z).2 x).trans
      (congrArg (fun J ↦ J.tangentEndomorphism (z,x))
        (translatedData_sameComplexStructure Kfirst Ksecond bfirst bsecond T c)).symm

end Moving

/-- Translate only the source coordinate of an already supplied smooth
family.  The family parameter is retained independently of the shift. -/
def sourceShiftSmoothFamily (F : SmoothFamily form) (k : ℝ) : SmoothFamily form := by
  let shift : ℝ × R2 → ℝ × R2 := fun q ↦ (q.1,(q.2.1+k,q.2.2))
  have hs : ContMDiff (𝓘(ℝ).prod S) 𝓘(ℝ) ∞
      (fun q : ℝ × R2 ↦ q.2.1) :=
    contDiff_fst.contMDiff.comp contMDiff_snd
  have ht : ContMDiff (𝓘(ℝ).prod S) 𝓘(ℝ) ∞
      (fun q : ℝ × R2 ↦ q.2.2) :=
    contDiff_snd.contMDiff.comp contMDiff_snd
  have hshift : ContMDiff (𝓘(ℝ).prod S) (𝓘(ℝ).prod S) ∞ shift :=
    contMDiff_fst.prodMk ((hs.add contMDiff_const).prodMk_space ht)
  exact
    { hamiltonian := ⟨fun q ↦ F.hamiltonian (shift q.1,q.2),
        F.hamiltonian.contMDiff.comp
          ((hshift.comp contMDiff_fst).prodMk contMDiff_snd)⟩
      complexStructure := F.complexStructure.comp ⟨shift,hshift⟩
      tame q x v hv := by
        simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
          ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply,
          ContMDiffMap.coeFn_mk] using F.tame (shift q) x v hv
      invariant q x v w := by
        simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
          ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply,
          ContMDiffMap.coeFn_mk] using F.invariant (shift q) x v w }

/-- Exact source-shifted coefficients in the same frozen member. -/
theorem sourceShiftSmoothFamily_agrees (F : SmoothFamily form) (k a : ℝ) (z : R2) :
    AgreesAt ((sourceShiftSmoothFamily F k).data a) (F.data a) z (z.1+k,z.2) := by
  constructor
  · intro x
    rfl
  · intro x
    rw [SmoothFamily.data_structure,SmoothFamily.data_structure]
    simp only [sourceShiftSmoothFamily,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply,
      ContMDiffMap.coeFn_mk]

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
