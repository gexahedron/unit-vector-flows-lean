module

public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips
public import JainFirst.Floer.IsolatedStripCore
public import Mathlib.Topology.Homeomorph.Quotient
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-!
# Constant-fibre transport on the original native strip quotients

The explicit insertion and projection preserve the compact-open topology,
nonstationarity, and the same translation parameter. They induce homeomorphisms
on the original quotient spaces and on their actual isolated points. The
all-strip fibre confinement is discharged for the constructed cylindrical
curves by the actual consumers in `NativeCylindricalDiagonalFibreActual`.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped Topology Manifold ContDiff BigOperators

namespace JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre

open Floer Floer.SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

local notation "M" => CobordismFixedBoundaryAmbient N
local notation "C" => (Pair × N)

variable {R : ℝ} (hR : 0 < R) (σ : ℝ → ℝ) (x : ℝ)
  (P' : Set (Pair × N)) (rest : Set N)
  {formN : SmoothTwoForm I N} (A : StripData (ambientForm formN)) (B : StripData (compactForm formN))
  (hA : ∀ t p, A.hamiltonian (t, p) = 0)
  (hB : ∀ t p, B.hamiltonian (t, p) = 0)
  (hJ : ∀ (t : ℝ) (p : Pair × N) (v : TangentSpace (ModelWithCorners.prod Iₚ I) p),
    A.complexStructure.tangentEndomorphism (t, compactInsertion (cobordismFixedPlanarParam σ x) p)
      ((0, v.1), v.2) =
      ((0, (B.complexStructure.tangentEndomorphism (t, p) v).1),
        (B.complexStructure.tangentEndomorphism (t, p) v).2))
  {a b : HamiltonianChord B P' (compactUpper hR rest (cobordismFixedPlanarParam σ x))}
  (hc : ∀ u : Strip A (insertChord hR σ x P' rest A B hA hB a)
      (insertChord hR σ x P' rest A B hA hB b),
    ∀ p, (u.map p).1.1 = cobordismFixedPlanarParam σ x)

local notation "c" => cobordismFixedPlanarParam σ x
local notation "ia" => insertChord hR σ x P' rest A B hA hB a
local notation "ib" => insertChord hR σ x P' rest A B hA hB b

/-- The native compact-open strip topologies agree under the actual
constant-fibre projection and insertion. -/
def stripHomeomorph : Strip B a b ≃ₜ Strip A ia ib where
  toEquiv := stripEquiv hR σ x P' rest A B hA hB hJ hc
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp
      (⟨compactInsertion c, (continuous_const.prodMk continuous_fst).prodMk continuous_snd⟩ : C(C, M))).comp
        continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp
      (⟨compactProjection, (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩ : C(M, C))).comp
        continuous_induced_dom

/-- Restriction to the complete nonstationary native carriers. -/
def movingStripHomeomorph : {u : Strip B a b // u.Nonstationary} ≃ₜ
    {u : Strip A ia ib // u.Nonstationary} :=
  (stripHomeomorph hR σ x P' rest A B hA hB hJ hc).subtype
    (fun u ↦ (insertStrip_nonstationary_iff hR σ x P' rest A B hA hB hJ u).symm)

theorem insertStrip_translation_iff (u v : Strip B a b) (r : ℝ) :
    (∀ s t, (insertStrip hR σ x P' rest A B hA hB hJ u).map (stripParameter s, t) =
      (insertStrip hR σ x P' rest A B hA hB hJ v).map (stripParameter (s + r), t)) ↔
    (∀ s t, u.map (stripParameter s, t) = v.map (stripParameter (s + r), t)) := by
  constructor
  · intro h s t
    exact congrArg compactProjection (h s t)
  · intro h s t
    exact congrArg (compactInsertion c) (h s t)

theorem movingStrip_translation_iff (u v : {u : Strip B a b // u.Nonstationary}) :
    (stripTranslation a b).r u v ↔
      (stripTranslation ia ib).r
        (movingStripHomeomorph hR σ x P' rest A B hA hB hJ hc u)
        (movingStripHomeomorph hR σ x P' rest A B hA hB hJ hc v) := by
  change (∃ r : ℝ, ∀ s t, u.val.map (stripParameter s, t) =
    v.val.map (stripParameter (s + r), t)) ↔
    (∃ r : ℝ, ∀ s t, (insertStrip hR σ x P' rest A B hA hB hJ u.val).map (stripParameter s, t) =
      (insertStrip hR σ x P' rest A B hA hB hJ v.val).map (stripParameter (s + r), t))
  exact exists_congr fun r ↦ (insertStrip_translation_iff hR σ x P' rest A B hA hB hJ u.val v.val r).symm

/-- A homeomorphism of the genuine native translation quotients. -/
def moduliHomeomorph : StripModuli a b ≃ₜ StripModuli ia ib where
  toEquiv := Quotient.congr (movingStripHomeomorph hR σ x P' rest A B hA hB hJ hc).toEquiv
    (movingStrip_translation_iff hR σ x P' rest A B hA hB hJ hc)
  continuous_toFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint B a b).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint A ia ib).continuous.comp
      (movingStripHomeomorph hR σ x P' rest A B hA hB hJ hc).continuous
  continuous_invFun := by
    apply (NativeInterface.V2.isQuotientMap_stripPoint A ia ib).continuous_iff.2
    exact (NativeInterface.V2.isQuotientMap_stripPoint B a b).continuous.comp
      (movingStripHomeomorph hR σ x P' rest A B hA hB hJ hc).symm.continuous

@[simp] theorem moduliHomeomorph_mk (u : {u : Strip B a b // u.Nonstationary}) :
    moduliHomeomorph hR σ x P' rest A B hA hB hJ hc (Quotient.mk _ u) =
      Quotient.mk _ (movingStripHomeomorph hR σ x P' rest A B hA hB hJ hc u) := rfl

theorem moduliHomeomorph_isolated_iff (q : StripModuli a b) :
    IsOpen ({moduliHomeomorph hR σ x P' rest A B hA hB hJ hc q} : Set (StripModuli ia ib)) ↔
      IsOpen ({q} : Set (StripModuli a b)) := by
  simpa only [Set.image_singleton] using
    ((moduliHomeomorph hR σ x P' rest A B hA hB hJ hc).isOpen_image (s := {q}))

/-- The actual isolated fibres of the native quotient spaces are
homeomorphic, with no artificial rigid-strip carrier introduced. -/
def isolatedStripHomeomorph : IsolatedStrip a b ≃ₜ IsolatedStrip ia ib :=
  (moduliHomeomorph hR σ x P' rest A B hA hB hJ hc).subtype
    (fun q ↦ (moduliHomeomorph_isolated_iff hR σ x P' rest A B hA hB hJ hc q).symm)

include hJ hc in
theorem finite_isolatedStrip_iff : Finite (IsolatedStrip a b) ↔ Finite (IsolatedStrip ia ib) :=
  (isolatedStripHomeomorph hR σ x P' rest A B hA hB hJ hc).toEquiv.finite_iff

end JainFirst.Pairwise.NativeCylindricalDiagonal.Fibre
