module

public import JainFirst.Unconditional.Polygon.Centre.SeedDegree
public import JainFirst.Unconditional.Polygon.Orbit.SelectedStableLaw
public import JainFirst.Unconditional.Polygon.Chart.GenericSeed
public import JainFirst.Unconditional.Polygon.Chart.SelectedUniversal
public import JainFirst.Unconditional.Polygon.Chart.SelectedRealized
public import JainFirst.Floer.V5.Native.CountableHamiltonianSeedParameters

/-!
# A generic seed parameter from a countable cover of universal charts (package towards `hC`)

The charts of `Centre.exists_selectedUniversalChart_centre` (C2 proved) are recorded as the structure
`SelectedUniversalChart G φ hn X`: a centre parameter `a`, a normalized centre domain `d₀`, reference
data `u₀, hSide, A`, the centre chords `x, z` of `D⋆ a`, the value tube `T` with `T.tube = A.tube`,
the universal section `sectionMap : Λ × (W × B) → L⁴` on `univ ×ˢ region`, native-polygon zeros for
every seed, and the open universal neighbourhood `U ∋ (a, centre)` with joint smoothness and
surjectivity and Fredholm state and fixed derivatives of index constant on `U`.

* `SelectedUniversalChart.CentreParity c` (package C3, OPEN): the parity of the fixed-domain index at
  the centre is `Σ deg x - deg z` in `D⋆ a`.
* `SelectedUniversalChart.Covers c a d x z u`: a zero `b` of the chart at the seed `a`, in `U`,
  representing the native polygon `u` on `d` with ends the transported centre chords.
* **`SelectedUniversalCoverage G φ`** (named open input): for each stable arity and label profile, a
  countable family of charts with centre parity covering every native polygon on a normalized domain,
  at every seed parameter.
* **`exists_selectedZeroRegular_of_coverage`**: `SelectedUniversalCoverage G φ → ∃ a⋆,
  Orbit.SelectedZeroRegular G φ a⋆` (Sard–Smale through `Chart.dense_regularParameters_of_universal`,
  the degree transport `selectedGeometry_degree_seed`, the end-path transport
  `selectedGeometry_endPaths_seed`).
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Chart

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- The state space of a selected chart: `W^{1,4}_{δ⋆}` sections over `d₀` with the boundary
planes of the reference field `A`. -/
abbrev ChartW {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n)
    (u₀ : ℂ → Dart E → UnitSphere)
    (hSide : ∀ i, MapsTo u₀ (d₀.val.side i) (V2.decoratedLabels G (FloerGeometry.sideLabels X i)))
    (A : GraphPolygonReferenceField d₀.val u₀) : Type :=
  PolygonW1p (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) d₀.val
    (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) A hSide) 4

/-- **A universal chart of the selected seed family** at a centre of arity `n` and labels `X`
(the data and properties of `Centre.exists_selectedUniversalChart_centre`, for
`selectedGeometry`). -/
structure SelectedUniversalChart {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) where
  /-- The centre seed parameter. -/
  a : Λ
  /-- The normalized centre domain. -/
  d₀ : NormalizedDomain n
  /-- The reference map. -/
  u₀ : ℂ → Dart E → UnitSphere
  /-- The reference map has the labelled boundary. -/
  hSide : ∀ i, MapsTo u₀ (d₀.val.side i) (V2.decoratedLabels G (FloerGeometry.sideLabels X i))
  /-- The reference field. -/
  A : GraphPolygonReferenceField d₀.val u₀
  /-- The input chords of the centre. -/
  x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)
  /-- The output chord of the centre. -/
  z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))
  /-- The value tube. -/
  T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) d₀.val
    (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ))
    (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) A hSide) 4
  /-- The universal section. -/
  sectionMap : Λ × (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)) →
    PolygonLp (V := Fibre) (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) 4
  /-- The chart region. -/
  region : Set (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ))
  /-- The universal neighbourhood of the centre. -/
  U : Set (Λ × (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))
  tube : T.tube = A.tube G φ (FloerGeometry.sideLabels X)
  isOpen_region : IsOpen region
  region_subset : region ⊆ T.region (harmonicNormalizedSource hn d₀).transportParameters
  smooth : ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region)
  zeros : ∀ b ∈ region, ∀ param : Λ, sectionMap (param, b) = 0 →
    ∃ w : Floer.Polygon ((selectedGeometry G φ param).polygonData n X
        ((harmonicNormalizedSource hn d₀).domain b.2))
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z),
      w.toFun = T.map b.1 ∘ (harmonicNormalizedSource hn d₀).discTransportInverse b.2
  isOpen_U : IsOpen U
  centre_mem : (a, ((0 : ChartW G φ hn X d₀ u₀ hSide A), harmonicNormalizedSourceCenter hn d₀)) ∈ U
  U_subset : U ⊆ univ ×ˢ region
  regular : ∀ y ∈ U,
    ContDiffAt ℝ ∞ sectionMap y ∧ Surjective (fderiv ℝ sectionMap y) ∧
    ((fderiv ℝ sectionMap y).comp
      (ContinuousLinearMap.inr ℝ Λ (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))).IsFredholm ∧
    ((fderiv ℝ sectionMap y).comp
      (ContinuousLinearMap.inr ℝ Λ (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))).index =
      ((fderiv ℝ sectionMap (a, ((0 : ChartW G φ hn X d₀ u₀ hSide A),
          harmonicNormalizedSourceCenter hn d₀))).comp
        (ContinuousLinearMap.inr ℝ Λ (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))).index ∧
    (((fderiv ℝ sectionMap y).comp
      (ContinuousLinearMap.inr ℝ Λ (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))).comp
      (ContinuousLinearMap.inl ℝ (ChartW G φ hn X d₀ u₀ hSide A) (Fin (n - 2) → ℝ))).IsFredholm ∧
    (((fderiv ℝ sectionMap y).comp
      (ContinuousLinearMap.inr ℝ Λ (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))).comp
      (ContinuousLinearMap.inl ℝ (ChartW G φ hn X d₀ u₀ hSide A) (Fin (n - 2) → ℝ))).index =
    (((fderiv ℝ sectionMap (a, ((0 : ChartW G φ hn X d₀ u₀ hSide A),
          harmonicNormalizedSourceCenter hn d₀))).comp
      (ContinuousLinearMap.inr ℝ Λ (ChartW G φ hn X d₀ u₀ hSide A × (Fin (n - 2) → ℝ)))).comp
      (ContinuousLinearMap.inl ℝ (ChartW G φ hn X d₀ u₀ hSide A) (Fin (n - 2) → ℝ))).index

namespace SelectedUniversalChart

variable {G φ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- The state space of the chart. -/
abbrev W (c : SelectedUniversalChart G φ hn X) : Type :=
  ChartW G φ hn X c.d₀ c.u₀ c.hSide c.A

/-- The centre point of the chart. -/
abbrev centre (c : SelectedUniversalChart G φ hn X) : c.W × (Fin (n - 2) → ℝ) :=
  (0, harmonicNormalizedSourceCenter hn c.d₀)

/-- **Package C3 (open)**: the parity of the fixed-domain index of the universal chart at its centre
is the chord degree difference of the centre in `D⋆ a`. -/
@[expose] def CentreParity (c : SelectedUniversalChart G φ hn X) : Prop :=
  ((((fderiv ℝ c.sectionMap (c.a, c.centre)).comp
      (ContinuousLinearMap.inr ℝ Λ (c.W × (Fin (n - 2) → ℝ)))).comp
      (ContinuousLinearMap.inl ℝ c.W (Fin (n - 2) → ℝ))).index : ZMod 2) =
    (∑ i, (selectedGeometry G φ c.a).degree (X i.castSucc) (X i.succ) (c.x i)) -
      (selectedGeometry G φ c.a).degree (X 0) (X (Fin.last n)) c.z

/-- **The chart covers a native polygon** `u` on `d` at the seed `a`: a zero `b` of the section at
`a`, in the universal neighbourhood, whose transported domain is `d` and whose transported map is `u`
on the surface, the chords of `u` being the transported centre chords. -/
@[expose] def Covers (c : SelectedUniversalChart G φ hn X) (a : Λ) (d : PolygonDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)) :
    Prop :=
  ∃ b : c.W × (Fin (n - 2) → ℝ), (a, b) ∈ c.U ∧ c.sectionMap (a, b) = 0 ∧
    (∀ i, x i = selectedGeneratorsSeedEquiv G φ c.a a _ _ (c.x i)) ∧
    z = selectedGeneratorsSeedEquiv G φ c.a a _ _ c.z ∧
    (harmonicNormalizedSource hn c.d₀).domain b.2 = d ∧
    EqOn (c.T.map b.1 ∘ (harmonicNormalizedSource hn c.d₀).discTransportInverse b.2) u.toFun d.surface

end SelectedUniversalChart

/-- **Universal chart coverage (named open input)**: for every stable arity and label profile there
is a countable family of selected universal charts, each with the centre parity (C3), such that every
native polygon on a normalized domain, at every seed parameter, is covered by one of them. -/
@[expose] def SelectedUniversalCoverage : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label),
    ∃ (ι : Type) (_ : Countable ι) (c : ι → SelectedUniversalChart G φ hn X),
      (∀ j, (c j).CentreParity) ∧
      ∀ (a : Λ) (d : NormalizedDomain n)
        (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
        (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
        (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d.val)
          ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
          ((selectedGeometry G φ a).endPaths X x z)),
        ∃ j, (c j).Covers a d.val x z u

/-- A covered polygon at a parameter where the slice derivative at the covering zero is surjective
has the regular zero input. -/
theorem SelectedUniversalChart.selectedZeroRegularAt_of_covers {n : ℕ} {hn : 2 ≤ n}
    {X : Fin (n + 1) → Label} (c : SelectedUniversalChart G φ hn X) (hpar : c.CentreParity)
    (a : Λ) (d : PolygonDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))
    (b : c.W × (Fin (n - 2) → ℝ)) (hbU : (a, b) ∈ c.U) (hb0 : c.sectionMap (a, b) = 0)
    (hx : ∀ i, x i = selectedGeneratorsSeedEquiv G φ c.a a _ _ (c.x i))
    (hz : z = selectedGeneratorsSeedEquiv G φ c.a a _ _ c.z)
    (hdom : (harmonicNormalizedSource hn c.d₀).domain b.2 = d)
    (hEq : EqOn (c.T.map b.1 ∘ (harmonicNormalizedSource hn c.d₀).discTransportInverse b.2)
      u.toFun d.surface)
    (hsurj : Surjective (fderiv ℝ (fun y ↦ c.sectionMap (a, y)) b)) :
    Orbit.SelectedZeroRegularAt G φ a hn X d x z u := by
  obtain rfl : x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.a a _ _ (c.x i) := funext hx
  subst hz
  obtain ⟨hsm, -, -, -, hFix, hFixIdx⟩ := c.regular _ hbU
  have hb : b ∈ c.region := (c.U_subset hbU).2
  have hdiff : DifferentiableAt ℝ c.sectionMap (a, b) := hsm.differentiableAt (by simp)
  have hslice := fderiv_slice_eq hdiff
  refine ⟨c.d₀, c.u₀, c.hSide, c.A, c.T, fun y ↦ c.sectionMap (a, y), c.region, b, c.tube,
    c.isOpen_region, hb, hb0, c.region_subset, contDiffOn_slice a c.smooth, ?_, hdom, hEq, ?_, ?_,
    hsurj⟩
  · intro b' hb' h0
    obtain ⟨w, hw⟩ := c.zeros b' hb' a h0
    rw [selectedGeometry_endPaths_seed G φ c.a a X c.x c.z]
    exact ⟨w, hw⟩
  · rw [hslice]
    exact hFix
  · rw [hslice, hFixIdx]
    have hpar' := hpar
    simp only [SelectedUniversalChart.CentreParity] at hpar'
    rw [hpar']
    simp only [selectedGeometry_degree_seed]

/-- The label profiles of stable arity. -/
abbrev StableProfile : Type := Σ m : {m : ℕ // 2 ≤ m}, Fin (m.1 + 1) → Label

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **A generic seed parameter with the regular zero input, from universal chart coverage.**
Intermediate result: the only hypothesis is `SelectedUniversalCoverage G φ`, which contains the
centre parity (package C3) of the covering charts and the neighbourhood coverage (gate2-cover). -/
theorem exists_selectedZeroRegular_of_coverage (hcov : SelectedUniversalCoverage G φ) :
    ∃ aStar : Λ, Orbit.SelectedZeroRegular G φ aStar := by
  choose ι hι c hpar hcover using hcov
  have : ∀ p : StableProfile, Countable (ι p.1.1 p.1.2 p.2) := fun p ↦ hι _ _ _
  have : SecondCountableTopology Λ := V5.Native.hamiltonianSeedParameters_secondCountable
  have : ∀ k : (Σ p : StableProfile, ι p.1.1 p.1.2 p.2),
      SecondCountableTopology ((c _ _ _ k.2).W × (Fin (k.1.1.1 - 2) → ℝ)) := fun k ↦ by
    have : SecondCountableTopology (c _ _ _ k.2).W := polygonW1p_secondCountableTopology
    infer_instance
  let iS : ∀ k : (Σ p : StableProfile, ι p.1.1 p.1.2 p.2),
      NormedSpace ℝ ((c _ _ _ k.2).W × (Fin (k.1.1.1 - 2) → ℝ)) := fun k ↦ inferInstance
  obtain ⟨aStar, haStar⟩ := (dense_regularParameters_of_universal
    (ι := Σ p : StableProfile, ι p.1.1 p.1.2 p.2)
    (E := fun k ↦ (c _ _ _ k.2).W × (Fin (k.1.1.1 - 2) → ℝ))
    (T := fun k ↦ PolygonLp (V := Fibre)
      (harmonicPolygonSobolevData (c _ _ _ k.2).d₀.val k.1.1.2 (selectedWeight G φ)) 4)
    (fun k ↦ (c _ _ _ k.2).sectionMap) (fun k ↦ (c _ _ _ k.2).U)
    (fun k ↦ ((fderiv ℝ (c _ _ _ k.2).sectionMap ((c _ _ _ k.2).a, (c _ _ _ k.2).centre)).comp
      (ContinuousLinearMap.inr ℝ Λ ((c _ _ _ k.2).W × (Fin (k.1.1.1 - 2) → ℝ)))).index)
    (fun k y hy ↦ ((c _ _ _ k.2).regular y hy).1)
    (fun k y hy ↦ ((c _ _ _ k.2).regular y hy).2.2.1)
    (fun k y hy ↦ ((c _ _ _ k.2).regular y hy).2.2.2.1)
    (fun k y hy ↦ ((c _ _ _ k.2).regular y hy).2.1)).nonempty
  refine ⟨aStar, fun n hn X d x z u ↦ ?_⟩
  obtain ⟨j, b, hbU, hb0, hx, hz, hdom, hEq⟩ := hcover n hn X aStar d x z u
  exact (c n hn X j).selectedZeroRegularAt_of_covers G φ (hpar n hn X j) aStar d.val x z u b hbU hb0
    hx hz hdom hEq (haStar ⟨⟨⟨n, hn⟩, X⟩, j⟩ b hbU hb0)

end JainFirst.Unconditional.Polygon.Centre
