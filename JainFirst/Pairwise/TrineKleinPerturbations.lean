module

public import JainFirst.Native.NativeKleinCayleyFamily
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Pairwise.TrineArcFibre
import all JainFirst.Pairwise.TrineAmbientOtherCircle
import all JainFirst.Pairwise.TrineAntipodalGeometry
import all JainFirst.Native.CompatibleCayleyTangentCoordinates

/-!
# Actual symmetric perturbations of the trine height datum

The two symmetries are the actual simultaneous antipode and the actual
permutation of the last sphere factors. A native four-companion Cayley field
produces genuine compatible strip data preserving both symmetries, the
Hamiltonian, and all target-time points at which the variation vanishes.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Time" => ℝ × TrineProduct
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate

/-- The native antipode has sign `-1` for both the symplectic form and the
round reference structure. -/
def trineAntipodalCayleyInvolution : NativeCompatibleInvolution trineProductForm J₀ where
  map := ambientAntipodeDiffeomorph
  involutive := ambientAntipode_twice
  sign := -1
  sign_ne_zero := by norm_num
  form := by
    intro p v w
    change (trineProductForm.eval₂ (ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) (mfderiv I₃ I₃ ambientAntipode p w) : ℝ) =
        (-1 : ℝ) * (trineProductForm.eval₂ p v w : ℝ)
    rw [neg_one_mul]
    exact ambientAntipode_antiForm p v w
  complex := by
    intro p v
    change (J₀).toEndomorphism (ambientAntipode p) (mfderiv I₃ I₃ ambientAntipode p v) =
      (-1 : ℝ) • mfderiv I₃ I₃ ambientAntipode p ((J₀).toEndomorphism p v)
    rw [neg_one_smul]
    exact triangleProductStructure_antipode p v

/-- The native factor permutation has sign `1` for both structures. -/
def trineSwapCayleyInvolution : NativeCompatibleInvolution trineProductForm J₀ where
  map := swapLast
  involutive := swapLast_twice
  sign := 1
  sign_ne_zero := one_ne_zero
  form := by
    intro p v w
    simpa only [one_mul] using swapLast_area p v w
  complex := by
    intro p v
    simpa only [one_smul] using triangleProductStructure_swapLast p v

/-- The actual four-companion field on the product of three spheres. -/
def trineKleinCayleySum (C : ∀ q : Time, EndAt q.2) : ∀ q : Time, EndAt q.2 :=
  nativeKleinSum ambientAntipodeDiffeomorph swapLast C

private theorem trineCayleyInvolutions_commute :
    Function.Commute (ambientAntipodeDiffeomorph : TrineProduct → TrineProduct)
      (swapLast : TrineProduct → TrineProduct) := by
  intro p
  rfl

/-- One actual perturbation family, retaining the exact base and native
four-companion coefficient. The final field records its genuine parameter
derivative, with one common scalar normalization. -/
structure TrineKleinPerturbation
    (base : StripData trineProductForm) (C₀ C : ∀ q : Time, EndAt q.2) where
  radius : ℝ
  radius_pos : 0 < radius
  data : ℝ → StripData trineProductForm
  sameHamiltonian : ∀ b, (data b).hamiltonian = base.hamiltonian
  smooth : JointStripComplexSmooth (fun b ↦ (data b).complexStructure)
  coefficient : ∀ (b : ℝ) (q : Time),
    (data b).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2)
        (C₀ q + ((OpenPartialHomeomorph.univBall (0 : ℝ) radius) b) • trineKleinCayleySum C q)
  zero : ∀ q : Time,
    (data 0).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q
  antipodal : ∀ (b t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    (data b).complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p ((data b).complexStructure.tangentEndomorphism (t, p) v)
  swap : ∀ (b t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    (data b).complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p ((data b).complexStructure.tangentEndomorphism (t, p) v)
  frozen : ∀ (b : ℝ) (q : Time), trineKleinCayleySum C q = 0 →
    (data b).complexStructure.tangentEndomorphism q = base.complexStructure.tangentEndomorphism q
  direction : ℝ
  derivative : ∀ q : Time,
    DifferentiableAt ℝ (fun b ↦ (show End from (data b).complexStructure.tangentEndomorphism q)) 0 ∧
      fderiv ℝ (fun b ↦ (show End from (data b).complexStructure.tangentEndomorphism q)) 0 direction =
        fderiv ℝ (compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2)) (C₀ q)
          (trineKleinCayleySum C q)

/-- Construct the actual symmetric native family at any valid invariant
Cayley base. No regularity or universal-surjectivity hypothesis is used. -/
theorem exists_trineKleinPerturbation
    (base : StripData trineProductForm) (C₀ C : ∀ q : Time, EndAt q.2)
    (hC₀ : ∀ q, (C₀ q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2))
    (hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C₀ q)))
    (hBase : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) (C₀ q))
    (hC₀ρ : nativeEndPullback ambientAntipodeDiffeomorph C₀ = C₀)
    (hC₀P : nativeEndPullback swapLast C₀ = C₀)
    (hC : ∀ q, (C q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleTangentSpace ((J₀).almostComplexStructureAt q.2))
    (hSmooth : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C q)))
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → C q = 0) :
    Nonempty (TrineKleinPerturbation base C₀ C) := by
  let X := trineKleinCayleySum C
  have hX (q : Time) : (X q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleTangentSpace ((J₀).almostComplexStructureAt q.2) :=
    nativeKleinSum_mem_compatible hσ trineAntipodalCayleyInvolution trineSwapCayleyInvolution C hC q
  have hXs := contMDiff_nativeKleinSum ambientAntipodeDiffeomorph swapLast C hSmooth
  have hXoff (q : Time) (hq : q.1 ∉ Icc (0 : ℝ) 1) : X q = 0 := by
    rw [show X q = nativeKleinSum ambientAntipodeDiffeomorph swapLast C q from rfl,
      nativeKleinSum_eq_of_companion_zero _ _ C q
        (hOff _ hq) (hOff _ hq) (hOff _ hq)]
    exact hOff q hq
  obtain ⟨r, hr, pair, hH, hJs, hCoeff⟩ :=
    exists_nativeCayleyDirectionFamily hσ triangleProductStructure_compatible.compatibleAt
      base C₀ X hC₀ hSmooth₀ hX hXs hXoff
  obtain ⟨d, hd⟩ := surjective_fderiv_univBall (P := ℝ) hr (0 : ℝ) 1
  have hEq (b : ℝ) (q : Time) : (pair b).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2)
        (C₀ q + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X q) :=
    (hCoeff b q).2
  have hInvρ (b : ℝ) :
      nativeEndPullback ambientAntipodeDiffeomorph
        (C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X) =
      C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X := by
    rw [nativeEndPullback_add, nativeEndPullback_smul, hC₀ρ]
    congr 1
    exact congrArg (fun Z ↦ ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • Z)
      (nativeKleinSum_invariant_left ambientAntipodeDiffeomorph swapLast ambientAntipode_twice C)
  have hInvP (b : ℝ) :
      nativeEndPullback swapLast (C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X) =
      C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X := by
    rw [nativeEndPullback_add, nativeEndPullback_smul, hC₀P]
    congr 1
    exact congrArg (fun Z ↦ ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • Z)
      (nativeKleinSum_invariant_right ambientAntipodeDiffeomorph swapLast swapLast_twice
        trineCayleyInvolutions_commute C)
  refine ⟨{
    radius := r
    radius_pos := hr
    data := pair
    sameHamiltonian := hH
    smooth := hJs
    coefficient := hEq
    zero := ?_
    antipodal := ?_
    swap := ?_
    frozen := ?_
    direction := d
    derivative := ?_ }⟩
  · intro q
    rw [hEq, OpenPartialHomeomorph.univBall_apply_zero, zero_smul, add_zero, hBase]
  · intro b t p v
    rw [hEq, hEq]
    change (show TrineArcFibre from _) = (show TrineArcFibre from _)
    have hh := nativeCayleyFormula_symmetry (E := TrineArcFibre) trineAntipodalCayleyInvolution
      (C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X) (hInvρ b) (t, p) v
    simp only [trineAntipodalCayleyInvolution, Pi.add_apply, Pi.smul_apply, neg_one_smul] at hh
    convert hh using 1 <;> rfl
  · intro b t p v
    rw [hEq, hEq]
    change (show TrineArcFibre from _) = (show TrineArcFibre from _)
    have hh := nativeCayleyFormula_symmetry (E := TrineArcFibre) trineSwapCayleyInvolution
      (C₀ + ((OpenPartialHomeomorph.univBall (0 : ℝ) r) b) • X) (hInvP b) (t, p) v
    simp only [trineSwapCayleyInvolution, Pi.add_apply, Pi.smul_apply, one_smul] at hh
    convert hh using 1
  · intro b q hq
    rw [hEq, show X q = 0 from hq, smul_zero, add_zero, hBase]
  · intro q
    exact fderiv_nativeCayleyDirection_family hσ q (C₀ q) (X q) (hC₀ q) d hd pair
      (fun b ↦ hEq b q)

/-- In particular, the actual first-height datum admits these symmetric
variations without any pre-existing perturbation or chart witness. -/
theorem exists_heightDataKleinPerturbation (ε : ℝ)
    (C : ∀ q : Time, EndAt q.2)
    (hC : ∀ q, (C q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleTangentSpace ((J₀).almostComplexStructureAt q.2))
    (hSmooth : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2 (C q)))
    (hOff : ∀ q : Time, q.1 ∉ Icc (0 : ℝ) 1 → C q = 0) :
    Nonempty (TrineKleinPerturbation (heightData ε) 0 C) := by
  apply exists_trineKleinPerturbation (heightData ε) 0 C
  · intro q
    exact (triangleProductStructure_compatible.compatibleAt q.2).tames.zero_mem_compatibleCayleyBall
  · exact (contMDiff_zeroSection ℝ (fun x : TrineProduct ↦ EndAt x)).comp contMDiff_snd
  · intro q
    ext v
    simp only [Pi.zero_apply, compatibleCayleyFormula, add_zero, sub_zero, Ring.inverse_one,
      mul_one]
    exact heightData_structure ε q.1 q.2 v
  · exact nativeEndPullback_zero _
  · exact nativeEndPullback_zero _
  · exact hC
  · exact hSmooth
  · exact hOff

end JainFirst.Pairwise.TrineAmbient
