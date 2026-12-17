module

public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Unconditional.ContinuationData.PerturbationCore

/-! The exact full Hilbert Hamiltonian field in ambient physical coordinates.

The retained family gives smoothness of the entire Hamiltonian on the product
of its Hilbert parameter, both strip coordinates, and the original manifold.
Differentiating in the target variable and applying the original symplectic
form gives a jointly smooth ambient coefficient, no finite-mode approximation. -/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "Clock" => (Λ × Point)

variable (i : M → A) (normalize : A → M)
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)

/-- The genuine Hamiltonian vector field of the supplied original member,
including both real source coordinates and every admissible parameter. -/
def selectedContinuationAmbientHamiltonian (q : Clock × A) : A :=
  continuationSpatialAmbientHamiltonian (form := form) i normalize
    (family.data q.1.1).hamiltonian (q.1.2, q.2)

/-- The coefficient is actual on included points. It does not choose a new
chart or new Hamiltonian near the continuation ends. -/
theorem selectedContinuationAmbientHamiltonian_apply_inclusion
    (hleft : LeftInverse normalize i) (a : Λ) (z : Point) (x : M) :
    selectedContinuationAmbientHamiltonian i normalize family ((a, z), i x) =
      mfderiv I 𝓘(ℝ, A) i x
        (form.hamiltonianVectorField (fun y ↦ (family.data a).hamiltonian (z, y)) x) :=
  continuationSpatialAmbientHamiltonian_apply_inclusion (form := form) i normalize
    (family.data a).hamiltonian hleft z x

/-- Smoothness is simultaneous in the Hilbert parameter, the genuine source
pair, and the displaced target. Only nondegeneracy of the actual form and the
smooth original ambient inclusion/retraction are needed. -/
theorem contDiffOn_selectedContinuationAmbientHamiltonian [FiniteDimensional ℝ E]
    {U : Set A} (hω : form.IsNondegenerate) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) :
    ContDiffOn ℝ ∞ (selectedContinuationAmbientHamiltonian i normalize family) (univ ×ˢ U) := by
  let X (q : Clock × M) : TangentBundle I M := ⟨q.2,
    form.hamiltonianVectorField (fun p ↦ (family.data q.1.1).hamiltonian (q.1.2, p)) q.2⟩
  let V : Set (Clock × A) := univ ×ˢ U
  have hK : ContMDiff ((𝓘(ℝ, Clock)).prod I) 𝓘(ℝ) (∞ + 1)
      (Function.uncurry (fun (t : Clock) (x : M) ↦ (family.data t.1).hamiltonian (t.2, x))) := by
    have hClock : ContMDiff 𝓘(ℝ, Clock) (𝓘(ℝ, Λ).prod 𝓘(ℝ, Point)) ∞
        (id : Clock → Clock) :=
      contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff
    have hMap : ContMDiff ((𝓘(ℝ, Clock)).prod I) ((𝓘(ℝ, Λ).prod 𝓘(ℝ, Point)).prod I) ∞
        (id : Clock × M → Clock × M) :=
      (hClock.comp contMDiff_fst).prodMk contMDiff_snd
    exact (family.jointSmooth_hamiltonian.comp hMap).of_le (by simp)
  have hX : ContMDiff ((𝓘(ℝ, Clock)).prod I) I.tangent ∞ X :=
    hω.contMDiff_hamiltonianVectorField_uncurry (J := 𝓘(ℝ, Clock)) (n := ∞) (by simp) hK
  have ht : ContMDiffOn 𝓘(ℝ, Clock × A) 𝓘(ℝ, Clock) ∞ (Prod.fst : Clock × A → Clock) V :=
    contDiff_fst.contDiffOn.contMDiffOn
  have hy : ContMDiffOn 𝓘(ℝ, Clock × A) 𝓘(ℝ, A) ∞ (Prod.snd : Clock × A → A) V :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hn := hN.comp hy (fun _ hz ↦ hz.2)
  have he := (hi.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp_contMDiffOn
    (hX.comp_contMDiffOn (ht.prodMk hn))
  refine he.contDiffOn.congr fun q _ ↦ ?_
  exact (mvfderiv_apply_eq_mfderiv_apply i (normalize q.2)
    (form.hamiltonianVectorField
      (fun p ↦ (family.data q.1.1).hamiltonian (q.1.2, p)) (normalize q.2))).symm

end JainFirst.Floer.V4

/-- info: 'JainFirst.Floer.V4.contDiffOn_selectedContinuationAmbientHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_selectedContinuationAmbientHamiltonian
