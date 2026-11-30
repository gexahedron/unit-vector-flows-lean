module

public import JainFirst.Floer.V5.Cards.Morse3Pi
public import JainFirst.PaperFaithful.Pearl2.MorseTransport
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod
public import JainFirst.PaperFaithful.Pearl2.CliffordCircle
import all JainFirst.Floer.V5.Cards.Morse3Pi
import all JainFirst.Floer.V5.Cards.Morse3Models
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Zero actual Morse boundary on finite products

Only unconditional generic Morse geometry is imported from the `V5/Cards/Morse3*`
files: smooth changes of models, actual flow conjugacy, and the actual finite-product
atlas. No hybrid Floer object or V5 count premise is used.

The actual product Morse boundary is zero if its factor boundaries are zero. An
actual diffeomorphism identifies the full trajectory slices, so this statement
transports to the canonical finite-product atlas, including the empty product.
Applied to the actual circle height function this proves the pure-Morse term for
every number of Clifford factors. Native empty-disc identification remains separate.
-/

public noncomputable section

open Function Metric Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Product

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : M → ℝ} {g : N → ℝ}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y}

attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

/-- AD04/AD08, adaptation. The actual binary product Morse boundary vanishes when
both actual factor boundaries vanish, using the proved counted tensor identity. -/
theorem morseBoundary_product_zero (hf : IsMorse 𝓘(ℝ, E) f)
    (hg : IsMorse 𝓘(ℝ, F) g) (hX : IsAdaptedPseudoGradient f X)
    (hY : IsAdaptedPseudoGradient g Y) (hsX : hX.IsMorseSmale) (hsY : hY.IsMorseSmale)
    (hzeroX : hsX.morseBoundary hf = 0) (hzeroY : hsY.morseBoundary hg = 0) :
    (hsX.prod hsY).morseBoundary (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) = 0 := by
  let e := morseChainProdEquiv f g (ZMod 2)
    hX.mdifferentiable hY.mdifferentiable
  have h := hsX.morseChainProdEquiv_comp_morseBoundary hsY hf hg
  rw [hzeroX, hzeroY] at h
  have hz : e.toLinearMap ∘ₗ
      (hsX.prod hsY).morseBoundary (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) = 0 := by
    simpa only [LinearMap.rTensor_zero, LinearMap.lTensor_zero, add_zero,
      LinearMap.zero_comp] using h
  apply LinearMap.ext
  intro c
  apply e.injective
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] using
    LinearMap.congr_fun hz c

end Product


section FiniteProducts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (p : M) → TangentSpace 𝓘(ℝ, E) p}

local instance {ι : Type*} [Fintype ι] : CompactSpace (PiSpace E M ι) :=
  (BoundarylessModel.homeomorph (piModel E ι) (ι → M)).compactSpace

local instance {ι : Type*} [Fintype ι] : T2Space (PiSpace E M ι) :=
  (BoundarylessModel.homeomorph (piModel E ι) (ι → M)).t2Space

attribute [local instance low] chartedSpaceProd
attribute [local instance] isManifold_chartedSpaceProd

/-- CE04, construction-existence; AD04/AD08, adaptation. Every actual finite product
has a Morse--Smale adapted field with zero actual Morse boundary if its factor does.
The canonical product atlas is preserved, and the empty product is included. -/
theorem exists_finProduct_morseBoundary_zero (hf : IsMorse 𝓘(ℝ, E) f)
    (hX : IsAdaptedPseudoGradient f X) (hs : hX.IsMorseSmale)
    (hzero : hs.morseBoundary hf = 0) (n : ℕ) :
    ∃ Y : (p : PiSpace E M (Fin n)) → TangentSpace 𝓘(ℝ, Fin n → E) p,
      ∃ hfY : IsMorse 𝓘(ℝ, Fin n → E) (piFunction (ι := Fin n) (E := E) f),
        ∃ hY : IsAdaptedPseudoGradient (piFunction (ι := Fin n) (E := E) f) Y,
          ∃ hsY : hY.IsMorseSmale, hsY.morseBoundary hfY = 0 ∧
            ∀ t p j, (hY.flow t p : Fin n → M) j = hX.flow t ((p : Fin n → M) j) := by
  induction n with
  | zero =>
    have hf0 : IsMorse 𝓘(ℝ, Fin 0 → E) (piFunction (ι := Fin 0) (E := E) f) :=
      isMorse_of_subsingleton
    obtain ⟨Y, hY⟩ := hf0.exists_isAdaptedPseudoGradient
    have hi (p : PiSpace E M (Fin 0)) :
        manifoldMorseIndex 𝓘(ℝ, Fin 0 → E) (piFunction (ι := Fin 0) (E := E) f) p = 0 := by
      have h := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ, Fin 0 → E))
        (f := piFunction (ι := Fin 0) (E := E) f) (x := p)
      have hd : Module.finrank ℝ (Fin 0 → E) = 0 :=
        Module.finrank_zero_iff.mpr inferInstance
      omega
    let hsY : hY.IsMorseSmale :=
      IsAdaptedPseudoGradient.IsMorseSmale.of_manifoldMorseIndex_eq_zero_or_eq_finrank
      hf0 (fun p _ ↦ Or.inl (hi p))
    refine ⟨Y, hf0, hY, hsY, ?_, fun _ _ j ↦ j.elim0⟩
    have hc (p q : criticalPoints 𝓘(ℝ, Fin 0 → E)
        (piFunction (ι := Fin 0) (E := E) f)) : hsY.morseBoundaryCoeff hf0 p q = 0 :=
      hsY.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hf0 (by rw [hi, hi]; omega)
    ext p q
    simp [hc]
  | succ n ih =>
    obtain ⟨Y, hfY, hY, hsY, hzeroY, hflowY⟩ := ih
    let e := splitPi (E := E) (M := M) n
    let hZ := adapted_mpullback_models (hY.prod hX) e
    rw [← splitPi_function f n]
    refine ⟨_, isMorse_comp_models (hfY.comp_fst_add_comp_snd_chartedSpaceProd hf) e,
      hZ, morseSmale_mpullback_models (hY.prod hX) e (hsY.prod hs), ?_, ?_⟩
    · exact morseBoundary_pullback_zero (hY.prod hX) e
        (hfY.comp_fst_add_comp_snd_chartedSpaceProd hf) (hsY.prod hs)
        (morseBoundary_product_zero hfY hf hY hX hsY hs hzeroY hzero)
    · intro t p j
      have hflow := flow_apply_models hZ (hY.prod hX) e
        (e.mfderiv_apply_mpullback (by simp) _) t p
      rw [IsAdaptedPseudoGradient.flow_prod_apply] at hflow
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have hlast := congrArg Prod.snd hflow
        change hX.flow t ((p : Fin (n + 1) → M) (Fin.last n)) =
          (hZ.flow t p : Fin (n + 1) → M) (Fin.last n) at hlast
        exact hlast.symm
      · have hinit := congrArg (fun z : PiSpace E M (Fin n) × M ↦
          (z.1 : Fin n → M) k) hflow
        change (hY.flow t (e p).1 : Fin n → M) k =
          (hZ.flow t p : Fin (n + 1) → M) k.castSucc at hinit
        rw [hflowY] at hinit
        change hX.flow t ((p : Fin (n + 1) → M) k.castSucc) =
          (hZ.flow t p : Fin (n + 1) → M) k.castSucc at hinit
        exact hinit.symm

end FiniteProducts

attribute [local instance] cliffordCircleFinrankFact cliffordCircleCharts
  cliffordCircleManifold

/-- CE04, construction-existence; AD08, adaptation. The actual Clifford product
height Morse model has a Morse--Smale adapted field and zero mod-two Morse boundary
for every finite number of circle factors, including zero. -/
theorem exists_cliffordProduct_morseBoundary_zero (maximum : Circle) (n : ℕ) :
    ∃ A : (p : Circle) → TangentSpace (𝓡 1) p,
      ∃ hA : IsAdaptedPseudoGradient (sphereHeight maximum) A,
        ∃ Y : (p : PiSpace (EuclideanSpace ℝ (Fin 1)) Circle (Fin n)) →
          TangentSpace 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 1)) p,
      ∃ hfY : IsMorse 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin 1))
          (piFunction (ι := Fin n) (E := EuclideanSpace ℝ (Fin 1)) (sphereHeight maximum)),
        ∃ hY : IsAdaptedPseudoGradient
            (piFunction (ι := Fin n) (E := EuclideanSpace ℝ (Fin 1)) (sphereHeight maximum)) Y,
          ∃ hsY : hY.IsMorseSmale, hsY.morseBoundary hfY = 0 ∧
            ∀ t p j, (hY.flow t p : Fin n → Circle) j =
              hA.flow t ((p : Fin n → Circle) j) := by
  let hf := isMorse_sphereHeight (n := 1) maximum
  obtain ⟨A, hA⟩ := hf.exists_isAdaptedPseudoGradient
  exact ⟨A, hA, exists_finProduct_morseBoundary_zero hf hA hA.isMorseSmale_sphereHeight
    (hA.isMorseSmale_sphereHeight.morseBoundary_sphereHeight hf) n⟩

end JainFirst.PaperFaithful.Pearl2
