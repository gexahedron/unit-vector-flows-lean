module

public import JainFirst.Unconditional.Polygon.Chart.OrbitParity
public import JainFirst.Floer.V4.Cards.Algebra3PullbackCounts
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Unconditional.Polygon.Chart.Slice
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData

/-!
# Degree laws at isolated orbits, and the three count parities (endpoint row M2)

`CountParity` is a statement about mod-two counts; it does not pass through the count
pushforward along a relabelling (`positiveClassCounts_pullback` may cancel). The orbit-level
degree law does pass, orbit by orbit, through `pullbackModuliHomeomorph`.

* `StableOrbitLaw D`, `UnaryOrbitLaw D`: the degree law of `RespectsParity` at every isolated
  orbit of arity `≥ 2`, resp. `= 1`.
* `countParity_of_orbitLaws`: the two laws give `CountParity D fR` (any finiteness witness).
* `stableOrbitLaw_of_polygonRegularityAcceptance`: native regularity acceptance at every stable
  arity gives the stable law (`degree_parity_of_realized`).
* `stableOrbitLaw_pullback`, `unaryOrbitLaw_pullback`: both laws pass to every relabelling
  `V2.pullbackGeometry D j`.
* `directCountParities_of_orbitLaws`: the three parities of endpoint row M2 (`D`, the source
  pullback `S` and the torus pullback `T`) from the two laws for `D`.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Chart

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)

/-- **Stable orbit law**: the degree law at every isolated orbit of arity at least two. -/
def StableOrbitLaw : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 3) → O)
    (x : ∀ i : Fin (n + 2), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 2)))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) →
      D.degree _ _ z = (∑ i, D.degree _ _ (x i)) + (2 - ((n + 2 : ℕ) : ZMod 2))

/-- **Unary orbit law**: the degree law at every isolated orbit of arity one (strips). -/
def UnaryOrbitLaw : Prop :=
  ∀ (X : Fin 2 → O) (x : ∀ k : Fin 1, D.Generators (X k.castSucc) (X k.succ))
    (z : D.Generators (X 0) (X (Fin.last 1))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) →
      D.degree _ _ z = (∑ k, D.degree _ _ (x k)) + (2 - 1 : ZMod 2)

/-- The orbit laws give the count parity. -/
theorem countParity_of_orbitLaws (fR : PositiveRigidFiniteness D) (hU : UnaryOrbitLaw D)
    (hS : StableOrbitLaw D) : CountParity D fR := by
  intro n X x z hz
  match n, X, x, z, hz with
  | 0, _, _, _, hz => exact (hz rfl).elim
  | 1, X, x, z, hz =>
    let := fR 0 X x z
    have hne : Nonempty (D.Rigid X x z) := by
      by_contra hn
      let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
      exact hz (by simp [positiveClassCounts, modTwoClassCount])
    obtain ⟨q, hq⟩ := hne
    have h := hU X x z q hq
    push_cast at h ⊢
    exact h
  | n + 2, X, x, z, hz =>
    let := fR (n + 1) X x z
    have hne : Nonempty (D.Rigid X x z) := by
      by_contra hn
      let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
      exact hz (by simp [positiveClassCounts, modTwoClassCount])
    obtain ⟨q, hq⟩ := hne
    exact hS n X x z q hq

/-- The unary orbit law gives the unary count law. -/
theorem unaryCountParity_of_unaryOrbitLaw (fR : PositiveRigidFiniteness D)
    (hU : UnaryOrbitLaw D) : UnaryCountParity D fR := by
  intro X x z hz
  let := fR 0 X x z
  have hne : Nonempty (D.Rigid X x z) := by
    by_contra hn
    let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
    exact hz (by simp [positiveClassCounts, modTwoClassCount])
  obtain ⟨q, hq⟩ := hne
  exact hU X x z q hq

open JainFirst.NativeInterface JainFirst.NativeInterface.V2 in
/-- Native regularity acceptance at every stable arity gives the stable orbit law. -/
theorem stableOrbitLaw_of_polygonRegularityAcceptance [CompleteSpace E]
    (hacc : ∀ (n : ℕ) (hn : 2 ≤ n + 2) (X : Fin (n + 3) → O)
      (x : ∀ i : Fin (n + 2), D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last (n + 2)))),
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (branes : O → BraneData I M) (δ : ℝ)
        (gap : Fin (n + 3) → ℝ), PolygonRegularityAcceptance D X x z p hn branes δ gap) :
    StableOrbitLaw D := by
  intro n X x z q hq
  obtain ⟨p, hp, branes, δ, gap, -, -, -, charts, hcharts, hcover⟩ := hacc n (by omega) X x z
  obtain ⟨c, hcmem, hqc⟩ := hcover q
  exact degree_parity_of_realized D (by omega) c (hcharts c hcmem) q hq hqc

variable {P : Type} (j : P → O)

/-- Isolated orbits correspond under the pullback homeomorphism. -/
theorem isOpen_singleton_pullback {n : ℕ} {X : Fin (n + 1) → P}
    {x : ∀ i : Fin n, (V2.pullbackGeometry D j).Generators (X i.castSucc) (X i.succ)}
    {z : (V2.pullbackGeometry D j).Generators (X 0) (X (Fin.last n))}
    {q : (V2.pullbackGeometry D j).Moduli X x z} (hq : IsOpen ({q} : Set _)) :
    IsOpen ({V4.AlgebraFunctor.pullbackModuliHomeomorph D j X x z q} : Set (D.Moduli (j ∘ X) x z)) := by
  rw [← image_singleton]
  exact (V4.AlgebraFunctor.pullbackModuliHomeomorph D j X x z).isOpen_image.mpr hq

/-- The stable orbit law passes to every relabelling. -/
theorem stableOrbitLaw_pullback (h : StableOrbitLaw D) :
    StableOrbitLaw (V2.pullbackGeometry D j) := by
  intro n X x z q hq
  exact h n (j ∘ X) x z _ (isOpen_singleton_pullback D j hq)

/-- The unary orbit law passes to every relabelling. -/
theorem unaryOrbitLaw_pullback (h : UnaryOrbitLaw D) :
    UnaryOrbitLaw (V2.pullbackGeometry D j) := by
  intro X x z q hq
  exact h (j ∘ X) x z _ (isOpen_singleton_pullback D j hq)

/-- **Endpoint row M2 from the orbit laws of `D`**: the count parities of `D`, of the source
pullback and of the torus pullback. -/
theorem directCountParities_of_orbitLaws (hU : UnaryOrbitLaw D) (hS : StableOrbitLaw D)
    {Q : Type} (k : Q → O) {R : Type} (l : R → O)
    (fR : PositiveRigidFiniteness D) (fQ : PositiveRigidFiniteness (V2.pullbackGeometry D k))
    (fT : PositiveRigidFiniteness (V2.pullbackGeometry D l)) :
    CountParity D fR ∧ CountParity (V2.pullbackGeometry D k) fQ ∧
      CountParity (V2.pullbackGeometry D l) fT :=
  ⟨countParity_of_orbitLaws D fR hU hS,
    countParity_of_orbitLaws _ fQ (unaryOrbitLaw_pullback D k hU) (stableOrbitLaw_pullback D k hS),
    countParity_of_orbitLaws _ fT (unaryOrbitLaw_pullback D l hU) (stableOrbitLaw_pullback D l hS)⟩

end JainFirst.Unconditional.Polygon.Chart
