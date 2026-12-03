module

public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
public import JainFirst.Pairwise.TrineHeightRelativeChainIndex
public import JainFirst.Pairwise.TrineHeightChainEnergy

/-!
# Actual strip indices in a class decomposition with boundary discs

The original source and matched strip chain may differ by finitely many
original integral disc classes on the two physical labels. The actual
full weighted index then equals the sum of the strip indices and the
geometric disc Maslov indices. The class decomposition is an explicit
geometric input; no index identity, energy identity or gluing operator is
assumed in its place.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex TiltedTorus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "A" => TopCat.of TrineProduct
local notation "L" => stripLabels globalTrine globalEquators
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Labelled class conservation with actual boundary-disc classes gives
the corresponding exact energy defect. The Hamiltonian end integrals
cancel at the actual matched chords. -/
theorem prescribedHeight_bubbledChain_energy
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
    (v : ∀ i, Strip D (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input)
    {ι : Type} [Fintype ι] (side : ι → Bool)
    (B : ∀ j, DiscClass (if side j then globalEquators else globalTrine))
    (hClass : u.polygonClass = (∑ i, (v i).polygonClass) +
      ∑ j, (trineNativeBoundaryClosedClass (side j) (B j)).val) :
    u.energy - (∑ i, (v i).energy) =
      Real.pi * ((∑ j, trineNativeBoundaryMaslov (side j) (B j) : ℤ) : ℝ) := by
  classical
  have hAreaSource : trineNativeClassArea u.polygonClass =
      u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
    obtain ⟨oi, bi, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
    obtain ⟨oo, bo, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
    exact trineNativeClassArea_eq_energy_sub_hamiltonian u ho hi
  have hAreaDisc (j : ι) :
      trineNativeClassArea (trineNativeBoundaryClosedClass (side j) (B j)).val =
        Real.pi * (trineNativeBoundaryMaslov (side j) (B j) : ℝ) :=
    trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov
      (trineNativeBoundaryClosedClass (side j) (B j))
  have hArea := congrArg trineNativeClassArea hClass
  rw [hAreaSource, map_add,
    prescribedHeight_stripChain_area_eq_energy_sub_ends ε D hH hε hπ inputs outputs v hMatch,
    hIn, ← hOut, map_sum] at hArea
  simp_rw [hAreaDisc] at hArea
  rw [← Finset.mul_sum, ← Int.cast_sum] at hArea
  linarith

/-- One before-datum weight interval identifies the full completed spatial
indices in every genuine labelled class decomposition with boundary discs.
Stationary strip levels, empty disc families and arbitrary finite disc
families are all allowed. -/
theorem exists_trineHeight_family_uniform_bubbledChain_index
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ c : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint c.1 c.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output)
        (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ),
        (∀ j, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) →
        TrineSpatialSectionHasIndex u T δ m →
        ∀ (N : ℕ) (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
          (v : ∀ i, Strip D (inputs i) (outputs i))
          (S : ∀ i, StripProductTransport (trineSpatialIndexedMap (v i).map))
          (index : Fin (N + 1) → ℤ),
          (∀ i j, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix) →
          (∀ i, TrineSpatialSectionHasIndex (v i) (S i) δ (index i)) →
          output = outputs 0 →
          (∀ i : Fin N, inputs i.castSucc = outputs i.succ) →
          inputs (Fin.last N) = input →
          ∀ (ι : Type) [Fintype ι] (side : ι → Bool)
            (B : ∀ j, DiscClass (if side j then globalEquators else globalTrine)),
            u.polygonClass = (∑ i, (v i).polygonClass) +
              ∑ j, (trineNativeBoundaryClosedClass (side j) (B j)).val →
            m = (∑ i, index i) + ∑ j, trineNativeBoundaryMaslov (side j) (B j) := by
  classical
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  refine ⟨κ, hκ, ?_⟩
  intro D hH hRound δ hδ hδκ input output u T m hCert hIndex
    N inputs outputs v S index hCerts hIndices hOut hMatch hIn ι _ side B hClass
  have hRelativeEnergy := hRelative D hH hRound δ hδ hδκ input output u T m hCert hIndex
    N inputs outputs v S index hCerts hIndices hOut hMatch hIn
  have hDiscEnergy := prescribedHeight_bubbledChain_energy ε D hH hε hπ
    u inputs outputs v hOut hMatch hIn side B hClass
  have hr : ((m - ∑ i, index i : ℤ) : ℝ) =
      ((∑ j, trineNativeBoundaryMaslov (side j) (B j) : ℤ) : ℝ) := by
    nlinarith [Real.pi_pos]
  have hz : m - ∑ i, index i = ∑ j, trineNativeBoundaryMaslov (side j) (B j) := by
    exact_mod_cast hr
  omega

end JainFirst.Pairwise.TrineAmbient
