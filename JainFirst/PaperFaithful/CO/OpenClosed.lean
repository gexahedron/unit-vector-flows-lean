module

public import JainFirst.PaperFaithful.CO.Counted
import all JainFirst.PaperFaithful.CO.Counted
import all JainFirst.FloerCountData
import all JainFirst.Floer.GeometricCounts
import all JainFirst.AInfinityCohomology
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Counted open-closed maps and a concrete cyclic chain presentation

CE08 (construction-existence): all boundary punctures are inputs. In the polygon
coordinates the distinguished puncture still uses a negative chart, so its chord path
is reversed. This is the holomorphic coordinate change `(s,t) ↦ (-s,1-t)` from an
incoming strip. The corresponding Hamiltonian end condition is an explicit separate
obligation; the ordinary output end condition must not be used there.

The quantum output is imposed by incidence with the opposite Morse cell. Rigid fibres
are the same native incidence quotients as in `Counted`, with these input paths. The
same class character weights the count. The chain source consists of based cyclic
words in the actual self-chords. Its unsigned Hochschild boundary is written explicitly
by collapsing cyclic blocks using the actual A-infinity operations. Curvature is zero.

Square-zero for this chain presentation, its comparison with a published Hochschild
chain model, and the OC boundary identity remain precise open Props. They are not
included as proof fields in a data structure.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti LinearMap
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.CO

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

/-- AD10, adaptation: quotient descent for a counted map that annihilates boundaries.
This generic construction avoids unfolding the native moduli when checking the quotient. -/
def descendCountedMap {k B Q : Type} [CommRing k] [AddCommGroup B] [Module k B]
    [AddCommGroup Q] [Module k Q] (d : Module.End k B) (hd : d ∘ₗ d = 0)
    (u : B →ₗ[k] Q) (hb : u ∘ₗ d = 0) : d.homology hd →ₗ[k] Q :=
  d.boundariesInKer.liftQ (u ∘ₗ (ker d).subtype) (by
    intro z hz
    obtain ⟨b, hb'⟩ := hz
    change d b = z.val at hb'
    change u z.val = 0
    rw [← hb']
    exact LinearMap.congr_fun hb b)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (T : O)

/-- CE08, construction-existence: a based cyclic word in actual self-chords. -/
abbrev ChordWord := Σ n : ℕ, Fin (n + 1) → D.Generators T T

/-- CE08, construction-existence: reversal of the distinguished incoming chord path. -/
def reverseTime : C(ChordInterval, ChordInterval) :=
  ⟨fun t ↦ ⟨1 - t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩,
    by fun_prop⟩

/-- CE08, construction-existence: all the boundary inputs in native polygon coordinates. -/
def incomingPaths (v : ChordWord D T) : Fin (v.1 + 1) → C(ChordInterval, M) :=
  Fin.cases ((v.2 0).val.comp reverseTime) (fun i ↦ (v.2 i.succ).val)

variable (P : DiscChoices D) {A : Type} (opposite : A → Set M)

/-- CE08, construction-existence: the precise all-input end condition. At the
distinguished puncture, reversing both strip coordinates changes `H dt` to
`-H(1-t) dt`. Merely reusing the ordinary output end condition would be incorrect. -/
def IncomingMatchesEnds : Prop :=
  ∀ n (s : MarkedDomain n) (i : Fin (n + 1)),
    let aux := P.perturbation n (fun _ ↦ T) s
    let e := aux.endChart i
    let U := endHalfStrip (decide (i = 0))
    ∀ z ∈ U, ∀ x : M,
      (∀ v : ℝ × ℝ,
        let w := fderivWithin ℝ e.toFun U z v
        w.re * aux.hamiltonianReal (e.toFun z) x +
          w.im * aux.hamiltonianImag (e.toFun z) x =
          if i = 0 then -v.2 * (D.pairData T T).hamiltonian (1 - z.2, x)
          else v.2 * (D.pairData T T).hamiltonian (z.2, x)) ∧
      (aux.complexStructure (e.toFun z)).toEndomorphism x =
        (D.pairData T T).complexStructure.tangentEndomorphism
          ((if i = 0 then 1 - z.2 else z.2), x)

/-- CE08, construction-existence: finiteness of exactly the counted OC incidence fibres. -/
def OpenClosedFinite : Prop :=
  ∀ (v : ChordWord D T) a, Finite (RigidIncidence D P (fun _ ↦ T)
    (incomingPaths D T v) opposite a)

variable {k : Type} [CommRing k] [CharP k 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (f : OpenClosedFinite D T P opposite)

/-- CE08, construction-existence: the class-refined count at one quantum output. -/
def openClosedClassCount (v : ChordWord D T) (a : A) :
    AddMonoidAlgebra (ZMod 2) (PolygonClass (TopCat.of M) L) :=
  letI := f v a
  modTwoClassCount (fun u : RigidIncidence D P (fun _ ↦ T)
    (incomingPaths D T v) opposite a ↦
      moduliClass D P (fun _ ↦ T) (incomingPaths D T v) opposite a u.val)

variable [Fintype A]

/-- CE08, construction-existence: actual weighted OC counts on based cyclic chord words. -/
def rawOpenClosed : (ChordWord D T →₀ k) →ₗ[k] (A →₀ k) :=
  Finsupp.linearCombination k fun v ↦
    ∑ a, ringWeightSpecialization w (openClosedClassCount D T P opposite f v a) •
      Finsupp.single a 1

section HochschildBoundary

variable [Fintype (D.Generators T T)]
  (C : AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree))

/-- AD10, adaptation: the consecutive cyclic block starting at `j`, of length `r+1`. -/
def cyclicBlock (v : ChordWord D T) (r j : Fin (v.1 + 1)) :
    Fin (r.val + 1) → D.Generators T T :=
  fun i ↦ v.2 ⟨(j.val + i.val) % (v.1 + 1), Nat.mod_lt _ (by omega)⟩

/-- AD10, adaptation: collapse a block, keeping the original distinguished input when
it survives and distinguishing the new output when the block contains it. -/
def collapseWord (v : ChordWord D T) (r j : Fin (v.1 + 1))
    (y : D.Generators T T) : ChordWord D T :=
  ⟨v.1 - r.val, fun i ↦
    let δ := if j.val = 0 ∨ v.1 + 1 < j.val + r.val + 1 then 0
      else v.1 + 1 - j.val - r.val
    let s := (i.val + δ) % (v.1 - r.val + 1)
    if s = 0 then y else
      v.2 ⟨(j.val + r.val + 1 + (s - 1)) % (v.1 + 1), Nat.mod_lt _ (by omega)⟩⟩

/-- AD10, adaptation: the full unsigned Hochschild chain boundary of the actual chord
algebra. The term `r=0` applies the unary differential at every position. -/
def hochschildBoundary : Module.End k (ChordWord D T →₀ k) :=
  Finsupp.linearCombination k fun v ↦
    ∑ r : Fin (v.1 + 1), ∑ j : Fin (v.1 + 1), ∑ y : D.Generators T T,
      (HochschildBar.endOperations C.m T (r.val + 1)
        (fun i ↦ Finsupp.single (cyclicBlock D T v r j i) 1)) y •
          Finsupp.single (collapseWord D T v r j y) 1

/-- CE08, construction-existence: the exact square-zero obligation for this explicit
cyclic-word presentation. Its proof from Stasheff is not asserted by this file. -/
def HochschildSquare : Prop :=
  hochschildBoundary D T C ∘ₗ hochschildBoundary D T C = 0

/-- AD10, adaptation: the counted OC map annihilates the actual Hochschild boundary. -/
def OpenClosedBoundary : Prop :=
  rawOpenClosed D T P opposite w f ∘ₗ hochschildBoundary D T C = 0

/-- CE08, construction-existence: OC on actual cyclic-word homology, by quotient descent
of the native counts. No arbitrary function on homology is chosen. -/
def openClosed (hsq : HochschildSquare D T C)
    (hb : OpenClosedBoundary D T P opposite w f C) :
    (hochschildBoundary D T C).homology hsq →ₗ[k] (A →₀ k) :=
  descendCountedMap (hochschildBoundary D T C) hsq
    (rawOpenClosed D T P opposite w f) hb

end HochschildBoundary

end JainFirst.PaperFaithful.CO
