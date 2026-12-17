module

public import JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.ModuliCount
public import JainFirst.DiscSobolevBoundaryChart
public import TauCeti.Analysis.Fredholm.Basic
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Polygon

/-!
# Regular rigid points and index grading

An isolated point is counted only after its actual nonlinear equation has a regular
Fredholm presentation of quotient index zero. The presentation is not a free linear
operator: `Realizes` pins the section to the perturbed Cauchy--Riemann residual, requires
faithful coordinates, all smooth admissible variations, and all compactly supported smooth
target sections. The two Banach spaces, the coordinate maps and the residual section are
data; their realization, Fredholmness, index and surjectivity are explicit open predicates.

Marked points are differentiated as circle points, avoiding the artificial cut in angle
coordinates. The parametrized marked disc retains its three-dimensional automorphism group.
Its index is therefore three at a rigid nonstationary polygon. `IndexGrading` compares the
actual Fredholm index minus three to the chord degrees for every configuration, rather
than assigning degrees by the support of a count table. Choices of brane parity shifts
remain legitimate grading choices. The nonlinear realization and its index theorem are
open analytic cards; the integrated Sobolev boundary charts are reusable local inputs.
-/

public noncomputable section

open CategoryTheory Filter Function Set TauCeti
open scoped ContDiff Manifold Topology BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Boundary and end conditions for an off-shell smooth polygon, with no equation imposed. -/
def AdmissibleMap (d : PolygonDomain n) (u : ℂ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface ∧
    (∀ i, MapsTo u (d.side i) (L (FloerGeometry.sideLabels X i))) ∧
    ∀ i, TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ u (((D.polygonData n X d).endChart i).toFun (s, t)))
      (D.endPaths X x z i) (endFilter (decide (i = 0))) univ

/-- Coordinate data only; all claims about these maps occur in `Realizes` below. -/
structure OperatorChart (_D : FloerGeometry (form := form) L)
    (_X : Fin (n + 1) → O) (B F : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The marked source in these coordinates. -/
  domain : B → PolygonDomain n
  /-- The actual target map, including off-shell parameters. -/
  map : B → ℂ → M
  /-- The dense smooth locus of the completed coordinate space. -/
  smoothParameters : Set B
  /-- The nonlinear Cauchy--Riemann section in a local bundle trivialization. -/
  nonlinear : B → F
  /-- Read a smooth section in the trivialization over the open disc. -/
  observe : F →ₗ[ℝ] (openDisc → E)
  /-- A fibrewise invertible trivialization of the residual tangent space. -/
  frame : B → ℂ → E ≃L[ℝ] E

variable {X x z}

/-- The actual residual of the equation used to define D's polygons. -/
def polygonResidual (d : PolygonDomain n) (u : ℂ → M) (w : ℂ) : E :=
  (D.polygonData n X d).derivative u w Complex.I -
    (D.polygonData n X d).complexStructure w (u w)
      ((D.polygonData n X d).derivative u w 1)

/-- Exact realization on all smooth parameters and all smooth finite-dimensional
admissible families fixed on sufficiently long ends. Injectivity excludes invisible
coordinate directions and target components. The target contains all smooth compactly
supported test sections. End-fixed families avoid an unjustified claim about arbitrary
slowly convergent variations belonging to a weighted Sobolev completion. -/
def OperatorChart.Realizes {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : OperatorChart D X B F) (u : D.Configurations X x z) : Prop :=
  ∃ U : Set B, IsOpen U ∧ 0 ∈ U ∧ 0 ∈ A.smoothParameters ∧
    U ⊆ closure A.smoothParameters ∧ ContDiffOn ℝ 1 A.nonlinear U ∧
    A.domain 0 = u.val.1 ∧ A.map 0 = u.val.2.solution.toFun ∧
    DifferentiableAt ℝ (fun b i ↦ (A.domain b).puncture i) 0 ∧
    (∀ w : openDisc, MDifferentiableAt 𝓘(ℝ, B) I (fun b ↦ A.map b w.val) 0) ∧
    Injective (fun b : B ↦
      (fderiv ℝ (fun c i ↦ (A.domain c).puncture i) 0 b,
        fun w : openDisc ↦ mfderiv 𝓘(ℝ, B) I (fun c ↦ A.map c w.val) 0 b)) ∧
    Injective A.observe ∧
    Dense {y : F | ∃ f : ℂ → E, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ openDisc ∧ A.observe y = fun w ↦ f w.val} ∧
    (∀ f : ℂ → E, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ openDisc →
      ∃ y : F, A.observe y = fun w ↦ f w.val) ∧
    (∀ b ∈ U, b ∈ A.smoothParameters →
      AdmissibleMap D X x z (A.domain b) (A.map b) ∧
      ∀ w : openDisc,
        A.observe (A.nonlinear b) w = A.frame b w.val
          (polygonResidual D (X := X) (A.domain b) (A.map b) w.val)) ∧
    (∀ b ∈ U, ∀ c ∈ U, A.domain b = A.domain c →
      EqOn (A.map b) (A.map c) (A.domain b).surface → b = c) ∧
    ∀ (a : ℕ) (d : (Fin a → ℝ) → PolygonDomain n)
      (f : (Fin a → ℝ) → ℂ → M) (V : Set (Fin a → ℝ)),
      IsOpen V → 0 ∈ V → ContDiffOn ℝ ∞ (fun t ↦ (d t).angle) V →
      ContMDiffOn ((𝓘(ℝ, Fin a → ℝ)).prod 𝓘(ℝ, ℂ)) I ∞
        (fun p : (Fin a → ℝ) × ℂ ↦ f p.1 p.2)
        {p : (Fin a → ℝ) × ℂ | p.1 ∈ V ∧ p.2 ∈ (d p.1).surface} →
      (∀ t ∈ V, AdmissibleMap D X x z (d t) (f t)) →
      (∃ R > (0 : ℝ), ∀ t ∈ V, ∀ i (s τ : ℝ),
        (s, τ) ∈ endHalfStrip (decide (i = 0)) → R ≤ |s| →
        f t (((D.polygonData n X (d t)).endChart i).toFun (s, τ)) =
          A.map 0 (((D.polygonData n X (A.domain 0)).endChart i).toFun (s, τ))) →
      d 0 = A.domain 0 → EqOn (f 0) (A.map 0) (d 0).surface →
      ∃ b : (Fin a → ℝ) → B, b 0 = 0 ∧ ContDiffAt ℝ 1 b 0 ∧
        ∀ᶠ t in 𝓝 0, b t ∈ U ∩ A.smoothParameters ∧ A.domain (b t) = d t ∧
          EqOn (A.map (b t)) (f t) (d t).surface

/-- A chosen Banach chart, containing coordinate data and its Banach typeclass witnesses.
No realization, Fredholm, index or regularity theorem is a field of this structure. -/
structure BanachOperatorChart (_D : FloerGeometry (form := form) L)
    (_X : Fin (n + 1) → O) where
  /-- The completed source space. -/
  source : Type
  /-- Its normed additive structure. -/
  [sourceNorm : NormedAddCommGroup source]
  /-- Its real scalar structure. -/
  [sourceSpace : NormedSpace ℝ source]
  /-- Completeness of the chosen source Banach space. -/
  [sourceComplete : CompleteSpace source]
  /-- The completed target space. -/
  target : Type
  /-- Its normed additive structure. -/
  [targetNorm : NormedAddCommGroup target]
  /-- Its real scalar structure. -/
  [targetSpace : NormedSpace ℝ target]
  /-- Completeness of the chosen target Banach space. -/
  [targetComplete : CompleteSpace target]
  /-- Coordinates and the nonlinear residual section. -/
  chart : OperatorChart _D _X source target

attribute [instance] BanachOperatorChart.sourceNorm BanachOperatorChart.sourceSpace
  BanachOperatorChart.sourceComplete BanachOperatorChart.targetNorm
  BanachOperatorChart.targetSpace BanachOperatorChart.targetComplete

/-- The actual derivative of the chosen nonlinear section, with no free linear operator. -/
abbrev BanachOperatorChart.linearization (A : BanachOperatorChart D X) :=
  fderiv ℝ A.chart.nonlinear 0

/-- One common family of analytic presentations, fixed before any index or regularity card.
Nullary coordinate data carry no finiteness or analytic requirement in the root. -/
abbrev AnalyticData (_D : FloerGeometry (form := form) L) :=
  ∀ (n : ℕ) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, _D.Generators (X i.castSucc) (X i.succ))
    (z : _D.Generators (X 0) (X (Fin.last n))) (_u : _D.Configurations X x z),
    BanachOperatorChart _D X

/-- Every positive problem is realized by the chosen family and is Fredholm. -/
def AnalyticRealization (A : AnalyticData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    OperatorChart.Realizes D (A (n + 1) X x z u).chart u ∧
      (A (n + 1) X x z u).linearization.IsFredholm

/-- Regularity and zero quotient index use this same chosen family at every representative. -/
def RegularIndexZero (A : AnalyticData D) (q : D.Moduli X x z) : Prop :=
  ∀ u : D.Configurations X x z, Quotient.mk _ u = q →
    OperatorChart.Realizes D (A n X x z u).chart u ∧
      (A n X x z u).linearization.IsFredholm ∧
      Surjective (A n X x z u).linearization ∧ (A n X x z u).linearization.index = 3

/-- A rigid orbit is isolated, regular, and has Fredholm index zero after reparametrization. -/
abbrev Rigid (A : AnalyticData D) :=
  {q : D.Moduli X x z // IsOpen ({q} : Set (D.Moduli X x z)) ∧ RegularIndexZero D A q}

/-- Every isolated positive orbit is regular of quotient index zero in the chosen family. -/
def Regularity (A : AnalyticData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) → RegularIndexZero D A q

/-- Chord degrees equal the index grading of the chosen actual Fredholm family.
The same operators occur in `Regularity`, including their end weights and normalizations;
there is no assertion about every possible weighted Banach completion. -/
def IndexGrading (A : AnalyticData D) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    ((((A (n + 1) X x z u).linearization.index - 3 : ℤ) : ZMod 2) =
      (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
        D.degree (X 0) (X (Fin.last (n + 1))) z + 2 - (n + 1 : ℕ))

/-- Under the explicit regularity card, the existing positive counts count exactly the
regular index-zero rigid orbits. This equivalence justifies reusing the checked count code. -/
def rigidEquiv (A : AnalyticData D) (h : Regularity D A) (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) :
    Rigid D A (X := X) (x := x) (z := z) ≃ D.Rigid X x z where
  toFun u := ⟨u.val, u.property.1⟩
  invFun u := ⟨u.val, u.property, h n X x z u.val u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite counts are invariant under an equivalence preserving the class label. -/
theorem modTwoClassCount_equiv {A B Λ : Type*} [Finite A] [Finite B]
    (e : A ≃ B) (c : B → Λ) : modTwoClassCount (c ∘ e) = modTwoClassCount c := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  unfold modTwoClassCount
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

/-- Extract the finite instance without unfolding the frozen V3 predicate in a public type. -/
theorem finite_positiveRigid (fR : V3.PositiveRigidFiniteness D) (n : ℕ)
    (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) : Finite (D.Rigid X x z) :=
  fR n X x z

/-- The positive coefficient is literally the count of regular index-zero orbits.
The V3 implementation is reused through a class-preserving equivalence. -/
theorem positiveCoefficient_eq_regularCount (A : AnalyticData D)
    (h : Regularity D A)
    (fR : V3.PositiveRigidFiniteness D) (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) :
    letI := finite_positiveRigid D fR n X x z
    letI := Finite.of_equiv (D.Rigid X x z) (rigidEquiv D A h n X x z).symm
    (V3.positiveClassCounts D fR).coeff (n + 1) X x z =
      modTwoClassCount (fun u : Rigid D A (X := X) (x := x) (z := z) ↦
        D.moduliClass X x z u.val) := by
  let := finite_positiveRigid D fR n X x z
  let := Finite.of_equiv (D.Rigid X x z) (rigidEquiv D A h n X x z).symm
  exact (modTwoClassCount_equiv (rigidEquiv D A h n X x z)
    (D.moduliClass X x z ∘ Subtype.val)).symm

end JainFirst.Floer.V4
