module

public import JainFirst.Pairwise.NativeBaseStageLimitingSection
public import JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

/-!
# The limiting index on the same retained base product

The universal local relative-chain law compares every certified native
index witness at the fixed weight. Applying it to a strip and the one-term
chain consisting of that identical strip removes the dependence of the
integer on the certified transport. This is stronger than the relative
energy field of a particular `LocalIndexSystem`, which only mentions its
own retained indices.

Attach this equality to the exact factor derivatives of the caller's
`RetainedBaseProductChoice`. Their existing product-index theorem then
identifies `baseIndex` with that same chart's full derivative index. The
comparison preserves the datum, Hamiltonian, weight, strips, charts,
centres and radii. It asserts an index equality, not chart equality or
an unproved change of coordinates.

The universal relative-chain law is an explicit hypothesis here. Its
proved uniform cap must be included before the original local selection;
this module neither shrinks an already retained weight nor derives the
universal law from `LocalIndexSystem.relative_energy`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 TrineAmbient NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage NativeBaseStage
open NativeBaseStageRelativeEnergyMaslov NativeBaseStageRelativeRetainedProduct
open NativeBaseStageRelativeRetainedPacket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance baseLimitingRetainedIndexExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace NativeBaseStageRelativeEnergyMaslov

/-- At the same retained weight, the universal one-strip relative energy
identity compares arbitrary certified transports of the identical strip.
No regularity, isolation or class-conservation premise is needed. -/
theorem LocalRelativeChainEnergyIndexAt.nativeIndex_unique
    {D : StripData trineProductForm} {δ : ℝ}
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o)
    (T U : StripProductTransport (trineSpatialIndexedMap u.map))
    (hT : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    (hU : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (U.coords j).matrix)
    {m n : ℤ} (hm : TrineSpatialSectionHasIndex u T δ m)
    (hn : TrineSpatialSectionHasIndex u U δ n) : m = n := by
  have hOne := hRelative i o u T m hT hm 0
    (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ o) (fun _ : Fin 1 ↦ u)
    (fun _ : Fin 1 ↦ U) (fun _ : Fin 1 ↦ n)
    (fun _ : Fin 1 ↦ hU) (fun _ : Fin 1 ↦ hn)
    rfl (fun k : Fin 0 ↦ k.elim0) rfl
  have hZero : (0 : ℝ) = Real.pi * ((m - n : ℤ) : ℝ) := by
    change u.energy - (∑ _i : Fin 1, u.energy) =
      Real.pi * ((m - ∑ _i : Fin 1, n : ℤ) : ℝ) at hOne
    rw [Fin.sum_univ_one, Fin.sum_univ_one, sub_self] at hOne
    exact hOne
  have hReal : ((m - n : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hZero.symm).resolve_left Real.pi_ne_zero
  have hInt : m - n = 0 := by exact_mod_cast hReal
  exact sub_eq_zero.mp hInt

end NativeBaseStageRelativeEnergyMaslov

namespace NativeBaseStageLimiting

/-- Compare the system's retained native index with any certified native
witness of the same original strip and weight. Only the universal law,
the two certifications and their actual native index witnesses are used. -/
theorem LocalIndexSystem.index_eq_nativeIndex
    {D : StripData trineProductForm} {δ : ℝ}
    (S : LocalIndexSystem D δ) (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix)
    {n : ℤ} (hNative : TrineSpatialSectionHasIndex u T δ n) : S.index u = n :=
  hRelative.nativeIndex_unique u (S.transport u) T (S.certified u) hCert (S.hasIndex u) hNative

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (S : LocalIndexSystem (F.data aL) δ)

local notation "D" => (F.data aL)
local notation "Chord" => mixedStageChord G (P.data ∅) ∅

/-- The limiting base integer is the full derivative index at the exact
chart and centre supplied by Q. Its factor-native witnesses certify those
same factor operators; no new local or product chart is selected. -/
theorem baseIndex_eq_retainedProductChoice_index
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (hLocal : ∀ v, NativeIndexAtRetainedFactor (localBaseStrip G φ F aL P v u)
      (Q.localChart v) (Q.localCenter v)) :
    baseIndex G φ P S u = (fderiv ℝ Q.chart.sectionMap Q.center).index := by
  classical
  calc
    baseIndex G φ P S u =
        ∑ v, (fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)).index := by
      unfold baseIndex
      apply Finset.sum_congr rfl
      intro v _
      obtain ⟨T, hCert, hNative⟩ := (hLocal v).2
      exact S.index_eq_nativeIndex hRelative (localBaseStrip G φ F aL P v u) T hCert hNative
    _ = (fderiv ℝ Q.chart.sectionMap Q.center).index :=
      (retainedProductChoice_fredholm_index G φ F aL P Q hLocal).2.symm

/-- The original packet already supplies the native factor witnesses for
the caller's exact retained product. The universal relative-chain law is
at the same previously selected local datum and weight. -/
theorem baseIndex_eq_retainedProductChoice_index_of_originalLocalPacket
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) :
    baseIndex G φ P S u = (fderiv ℝ Q.chart.sectionMap Q.center).index :=
  baseIndex_eq_retainedProductChoice_index G φ P S hRelative Q
    (retainedProductChoice_nativeIndices_of_originalLocalPacket G φ F aL P hPacket hRelative Q)

/-- The indexed section constructed from S and the caller's retained
regular product have equal full indices. No equality of their sections,
coordinate systems or centres is asserted. -/
theorem selectedBaseSection_index_eq_retainedProductChoice_index
    (hδ : 0 < δ) (hRelative : LocalRelativeChainEnergyIndexAt D δ)
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (hLocal : ∀ v, NativeIndexAtRetainedFactor (localBaseStrip G φ F aL P v u)
      (Q.localChart v) (Q.localCenter v)) :
    (fderiv ℝ (selectedBaseSection G φ P S hδ u).chart.sectionMap
      (selectedBaseSection G φ P S hδ u).center).index =
        (fderiv ℝ Q.chart.sectionMap Q.center).index :=
  (selectedBaseSection_index G φ P S hδ u).trans
    (baseIndex_eq_retainedProductChoice_index G φ P S hRelative Q hLocal)

end NativeBaseStageLimiting

end JainFirst.Pairwise
