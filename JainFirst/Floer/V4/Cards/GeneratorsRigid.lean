module

public import JainFirst.Floer.V4.Regularity
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Data.Fintype.EquivFin
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.GeometricCounts

/-!
# Compactness obligations for positive rigid finiteness

The isolated locus of the frozen quotient moduli is always discrete. It need not be
closed: compactness of an ambient moduli space alone does not prove its finiteness.
The theorems below separate compactness of its closure from isolation of every limit.
An alternative formulation uses a topological embedding into an actual compactification,
with the precise requirement that every limit of rigid orbits is another isolated
unbroken orbit. Both formulations retain all classes and the whole rigid locus.

These are conditional implications for one fixed `D`. Neither minimal-area disc
compactness nor local strip estimates currently supply the required compactification
of all positive polygon fibres, uniform energy bounds, or exclusion of broken and
bubbled limits in quotient dimension zero. Those obligations are not hidden in a data
structure or inferred from regularity. The regularity hypothesis is used separately
to identify the frozen rigid locus with the regular index-zero locus of V4.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The full isolated locus of the actual quotient, before imposing regularity. -/
def rigidLocus : Set (D.Moduli X x z) :=
  {q | IsOpen ({q} : Set (D.Moduli X x z))}

/-- The underlying quotient point of a frozen rigid orbit. Keeping this projection
named makes sequence statements independent of the frozen subtype's reducibility. -/
def rigidPoint (q : D.Rigid X x z) : D.Moduli X x z := q.val

/-- The whole frozen rigid locus is discrete, directly from its singleton-open definition. -/
theorem isDiscrete_rigidLocus : IsDiscrete (rigidLocus D X x z) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro q hq
  refine ⟨{q}, hq, inter_eq_left.mpr ?_⟩
  exact singleton_subset_iff.mpr hq

/-- Compactness of the actual isolated locus implies finiteness of precisely the
frozen fibre counted by V3. No nullary or classwise replacement is made. -/
theorem finite_rigid_of_isCompact
    (hcompact : IsCompact (rigidLocus D X x z)) : Finite (D.Rigid X x z) := by
  exact (hcompact.finite (isDiscrete_rigidLocus D X x z)).to_subtype

/-- Precompactness and isolation of every limit imply finiteness of the full rigid fibre.
The second hypothesis explicitly excludes nonisolated, broken or bubbled limits from
being needed to compactify this locus. -/
theorem finite_rigid_of_compact_closure
    (hcompact : IsCompact (closure (rigidLocus D X x z)))
    (hlimits : ∀ q ∈ closure (rigidLocus D X x z),
      IsOpen ({q} : Set (D.Moduli X x z))) : Finite (D.Rigid X x z) := by
  have heq : closure (rigidLocus D X x z) = rigidLocus D X x z :=
    subset_antisymm hlimits subset_closure
  rw [heq] at hcompact
  exact finite_rigid_of_isCompact D X x z hcompact

/-- An embedding into an actual compactification proves finiteness once every limit
of rigid orbits is the image of an isolated unbroken orbit. The compactification and
the no-boundary assertion are explicit hypotheses on the actual quotient topology. -/
theorem finite_rigid_of_compactification {K : Type} [TopologicalSpace K] [CompactSpace K]
    (ι : D.Moduli X x z → K) (hι : Topology.IsEmbedding ι)
    (hlimits : ∀ p ∈ closure (ι '' rigidLocus D X x z),
      ∃ q : D.Moduli X x z, IsOpen ({q} : Set (D.Moduli X x z)) ∧ ι q = p) :
    Finite (D.Rigid X x z) := by
  have hclosed : IsClosed (ι '' rigidLocus D X x z) := by
    apply isClosed_of_closure_subset
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hlimits p hp
    exact mem_image_of_mem ι hq
  exact finite_rigid_of_isCompact D X x z (hι.isCompact_iff.mpr hclosed.isCompact)

/-- A sequence-extraction formulation of rigid finiteness, requiring no metrizability
or first-countability of the quotient. Every sequence must have a subsequence converging
in the actual quotient to an isolated unbroken orbit; classwise extraction is insufficient. -/
theorem finite_rigid_of_subsequence_limits
    (hextract : ∀ u : ℕ → D.Rigid X x z,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : D.Moduli X x z,
        Tendsto (fun k ↦ rigidPoint D X x z (u (σ k))) atTop (𝓝 q) ∧
          IsOpen ({q} : Set (D.Moduli X x z))) : Finite (D.Rigid X x z) := by
  classical
  by_contra hfinite
  let : Infinite (D.Rigid X x z) := not_finite_iff_infinite.mp hfinite
  let e := Infinite.natEmbedding (D.Rigid X x z)
  obtain ⟨σ, hσ, q, hlim, hq⟩ := hextract e
  have hevent : ∀ᶠ k in atTop, rigidPoint D X x z (e (σ k)) = q := by
    exact hlim.eventually (hq.mem_nhds (by simp))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  have heq : e (σ N) = e (σ (N + 1)) :=
    Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm)
  have hbad := hσ.injective (e.injective heq)
  omega

variable {X x z}

/-- Under the separate regularity card, finiteness of the full isolated fibre also
makes the regular index-zero fibre finite. The same nonlinear analytic family is used. -/
theorem finite_regularRigid_of_finite (A : AnalyticData D) (hreg : Regularity D A)
    (m : ℕ) (Y : Fin (m + 2) → O)
    (y : ∀ i : Fin (m + 1), D.Generators (Y i.castSucc) (Y i.succ))
    (w : D.Generators (Y 0) (Y (Fin.last (m + 1))))
    [Finite (D.Rigid Y y w)] : Finite (Rigid D A (X := Y) (x := y) (z := w)) :=
  Finite.of_equiv (D.Rigid Y y w) (rigidEquiv D A hreg m Y y w).symm

/-- The exact global positive-arity finiteness card follows from compact closures and
isolation of every limit, for each actual fibre of this same datum. -/
theorem positiveRigidFiniteness_of_compact_closure
    (hcompact : ∀ (m : ℕ) (Y : Fin (m + 2) → O)
      (y : ∀ i : Fin (m + 1), D.Generators (Y i.castSucc) (Y i.succ))
      (w : D.Generators (Y 0) (Y (Fin.last (m + 1)))),
      IsCompact (closure (rigidLocus D Y y w)))
    (hlimits : ∀ (m : ℕ) (Y : Fin (m + 2) → O)
      (y : ∀ i : Fin (m + 1), D.Generators (Y i.castSucc) (Y i.succ))
      (w : D.Generators (Y 0) (Y (Fin.last (m + 1)))),
      ∀ q ∈ closure (rigidLocus D Y y w), IsOpen ({q} : Set (D.Moduli Y y w))) :
    V3.PositiveRigidFiniteness D := by
  intro m Y y w
  exact finite_rigid_of_compact_closure D Y y w (hcompact m Y y w) (hlimits m Y y w)

/-- Actual subsequence extraction with isolated unbroken limits for every positive
fibre gives precisely the root's finiteness witness, with no nullary requirement. -/
theorem positiveRigidFiniteness_of_subsequence_limits
    (hextract : ∀ (m : ℕ) (Y : Fin (m + 2) → O)
      (y : ∀ i : Fin (m + 1), D.Generators (Y i.castSucc) (Y i.succ))
      (w : D.Generators (Y 0) (Y (Fin.last (m + 1)))) (u : ℕ → D.Rigid Y y w),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : D.Moduli Y y w,
        Tendsto (fun k ↦ rigidPoint D Y y w (u (σ k))) atTop (𝓝 q) ∧
          IsOpen ({q} : Set (D.Moduli Y y w))) : V3.PositiveRigidFiniteness D := by
  intro m Y y w
  exact finite_rigid_of_subsequence_limits D Y y w (hextract m Y y w)

/-- With regularity supplied independently, the V3 finiteness card is equivalent to
finiteness of all the V4 regular index-zero rigid fibres. This does not prove compactness. -/
theorem positiveRigidFiniteness_iff_finite_regular (A : AnalyticData D)
    (hreg : Regularity D A) :
    V3.PositiveRigidFiniteness D ↔
      ∀ (m : ℕ) (Y : Fin (m + 2) → O)
        (y : ∀ i : Fin (m + 1), D.Generators (Y i.castSucc) (Y i.succ))
        (w : D.Generators (Y 0) (Y (Fin.last (m + 1)))),
        Finite (Rigid D A (X := Y) (x := y) (z := w)) := by
  constructor
  · intro hfinite m Y y w
    let := hfinite m Y y w
    exact finite_regularRigid_of_finite D A hreg m Y y w
  · intro hfinite m Y y w
    let := hfinite m Y y w
    exact Finite.of_equiv (Rigid D A (X := Y) (x := y) (z := w))
      (rigidEquiv D A hreg m Y y w)

end JainFirst.Floer.V4
