module

public import JainFirst.Unconditional.Polygon.Centre.SelectedCoverCharts
public import JainFirst.Floer.PolygonNativeFilling
public import JainFirst.Floer.V4.Cards.Generators
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Topology and countability for the universal chart coverage (package 2 of gate2-cover)

* `UniversalSolution G φ hn X`: a normalized universal solution of arity `n` and labels `X` of the
  selected seed family: a seed `a : Λ`, a normalized domain `d`, chords `x, z` of `D⋆ a`, and a native
  polygon `u` of `D⋆ a` on `d` with these ends. These are exactly the objects quantified in
  `Centre.SelectedUniversalCoverage`.
* `UniversalSolution.filledMap`: the filled map on the expanded closed disc (`Polygon.exists_filled`
  for the expansion `(D⋆ a).expand n X d`); it is the unique continuous extension
  (`filledMap_eq_of_embed`).
* The topology: induced by `(seed, domain angles, filled map)` in
  `Λ × (Fin (n + 1) → ℝ) × C(closedDisc, Dart E → UnitSphere)`; second countable
  (`instSecondCountableTopology`). The generator profile `profile s` (chords transported to the
  reference seed `0`) is finite; the profile classes are the summands of the countable disjoint
  union over arities and generator profiles.
* `exists_countable_family_of_eventually` (generic Lindelöf extraction) and
  `exists_countable_cover_of_local` (per profile).
* **`selectedUniversalCoverage_of_localCoverage`**: `SelectedLocalCoverage G φ →
  Centre.SelectedUniversalCoverage G φ`, where the named input `SelectedLocalCoverage` asks, at every
  normalized universal solution `s₀`, for ONE selected universal chart with the centre parity that
  covers every solution of the same generator profile in a neighbourhood of `s₀`.
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Cover

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre

/-! ### Generic Lindelöf extraction -/

/-- **Lindelöf extraction**: if every point has a chart covering a neighbourhood of it, countably
many charts cover the second countable space. -/
theorem exists_countable_family_of_eventually {S C : Type} [TopologicalSpace S]
    [SecondCountableTopology S] (cov : C → S → Prop) (h : ∀ s, ∃ c, ∀ᶠ t in 𝓝 s, cov c t) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → C), ∀ s, ∃ j, cov (c j) s := by
  choose c hc using h
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun s ↦ {t | cov (c s) t}) hc
  refine ⟨T, hT.to_subtype, fun j ↦ c j.val, fun s ↦ ?_⟩
  have hs : s ∈ ⋃ x ∈ T, {t | cov (c x) t} := hcov ▸ mem_univ s
  obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 hs
  exact ⟨⟨x, hx⟩, hsx⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

/-- **A normalized universal solution** of arity `n` and labels `X` of the selected seed family. -/
structure UniversalSolution {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) where
  /-- The seed parameter. -/
  a : Λ
  /-- The normalized domain. -/
  d : NormalizedDomain n
  /-- The input chords. -/
  x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)
  /-- The output chord. -/
  z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))
  /-- The native polygon. -/
  u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)

/-- Generator profiles of arity `n` and labels `X`, at the reference seed `0`. -/
abbrev Profile {n : ℕ} (X : Fin (n + 1) → Label) : Type :=
  (∀ i : Fin n, (selectedGeometry G φ 0).Generators (X i.castSucc) (X i.succ)) ×
    (selectedGeometry G φ 0).Generators (X 0) (X (Fin.last n))

instance finite_profile {n : ℕ} (X : Fin (n + 1) → Label) : Finite (Profile G φ X) := by
  have : ∀ Y Z : Label, Finite ((selectedGeometry G φ 0).Generators Y Z) :=
    fun Y Z ↦ selectedGeometry_finiteGenerators G φ 0 Y Z
  infer_instance

namespace UniversalSolution

variable {G φ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- The filling of the native polygon through the expansion of `D⋆ a`. -/
theorem exists_filled (s : UniversalSolution G φ hn X) :
    ∃ F : FilledPolygon ((selectedGeometry G φ s.a).expand n X s.d.val)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ s.a).endPaths X s.x s.z), F.solution = s.u :=
  Polygon.exists_filled _ s.u (fun _ ↦ isClosed_decoratedLabels G _)

/-- **The filled map** of a universal solution on the expanded closed disc. -/
def filledMap (s : UniversalSolution G φ hn X) : C(closedDisc, Dart E → UnitSphere) :=
  (Classical.choose s.exists_filled).map

theorem filledMap_embed (s : UniversalSolution G φ hn X) (w : s.d.val.surface) :
    s.filledMap (((selectedGeometry G φ s.a).expand n X s.d.val).embed w) = s.u.toFun w := by
  have h := (Classical.choose s.exists_filled).map_eq w
  rw [Classical.choose_spec s.exists_filled] at h
  exact h

/-- **Uniqueness of the filled map**: any continuous extension through the expansion is it. -/
theorem filledMap_eq_of_embed (s : UniversalSolution G φ hn X)
    (f : C(closedDisc, Dart E → UnitSphere))
    (hf : ∀ w : s.d.val.surface,
      f (((selectedGeometry G φ s.a).expand n X s.d.val).embed w) = s.u.toFun w) :
    f = s.filledMap := by
  apply dist_le_zero.1
  refine PolygonExpansion.dist_le_of_original_source ((selectedGeometry G φ s.a).expand n X s.d.val)
    f s.filledMap le_rfl (fun w ↦ ?_)
  rw [hf, filledMap_embed, dist_self]

/-- The generator profile of a solution: its chords transported to the reference seed `0`. -/
@[expose] def profile (s : UniversalSolution G φ hn X) : Profile G φ X :=
  (fun i ↦ selectedGeneratorsSeedEquiv G φ s.a 0 _ _ (s.x i),
    selectedGeneratorsSeedEquiv G φ s.a 0 _ _ s.z)

/-- The coordinates defining the topology: seed, domain angles, filled map. -/
@[expose] def coords (s : UniversalSolution G φ hn X) :
    Λ × (Fin (n + 1) → ℝ) × C(closedDisc, Dart E → UnitSphere) :=
  (s.a, s.d.val.angle, s.filledMap)

/-- **The topology of normalized universal solutions**: induced by seed, angles and filled map. -/
instance topologicalSpace : TopologicalSpace (UniversalSolution G φ hn X) :=
  .induced coords inferInstance

theorem continuous_coords : Continuous (coords (G := G) (φ := φ) (hn := hn) (X := X)) :=
  continuous_induced_dom

theorem continuous_a : Continuous (fun s : UniversalSolution G φ hn X ↦ s.a) :=
  continuous_fst.comp continuous_coords

theorem continuous_filledMap : Continuous (fun s : UniversalSolution G φ hn X ↦ s.filledMap) :=
  continuous_snd.comp (continuous_snd.comp continuous_coords)

/-- The normalized domain depends continuously on the solution. -/
theorem continuous_d : Continuous (fun s : UniversalSolution G φ hn X ↦ s.d) := by
  have hA : Continuous (fun s : UniversalSolution G φ hn X ↦ s.d.val.angle) :=
    continuous_fst.comp (continuous_snd.comp continuous_coords)
  have hD : Continuous (fun s : UniversalSolution G φ hn X ↦ s.d.val) := continuous_induced_rng.2 hA
  exact hD.subtype_mk (fun s ↦ s.d.property)

instance instSecondCountableTopology : SecondCountableTopology (UniversalSolution G φ hn X) := by
  have : SecondCountableTopology Λ := V5.Native.hamiltonianSeedParameters_secondCountable
  have : CompactSpace closedDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact TopologicalSpace.secondCountableTopology_induced _ _ coords

/-- A neighbourhood basis in coordinates: a property holding for all solutions with nearby seed,
angles and filled map holds eventually. -/
theorem eventually_of_coords (s₀ : UniversalSolution G φ hn X) {P : UniversalSolution G φ hn X → Prop}
    (h : ∃ ε > 0, ∀ s : UniversalSolution G φ hn X, dist s.a s₀.a < ε →
      dist s.d.val.angle s₀.d.val.angle < ε → dist s.filledMap s₀.filledMap < ε → P s) :
    ∀ᶠ s in 𝓝 s₀, P s := by
  obtain ⟨ε, hε, hP⟩ := h
  have hc := (continuous_coords (G := G) (φ := φ) (hn := hn) (X := X)).continuousAt (x := s₀)
  have hball := hc.eventually_mem (ball_mem_nhds (coords s₀) hε)
  filter_upwards [hball] with s hs
  rw [mem_ball] at hs
  simp only [coords, Prod.dist_eq, max_lt_iff] at hs
  exact hP s hs.1 hs.2.1 hs.2.2

end UniversalSolution

/-- **Countable cover from local covers, per generator profile.** If every solution `s₀` has a
chart covering all nearby solutions of the same profile, countably many charts cover all solutions. -/
theorem exists_countable_cover_of_local {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {C : Type}
    (cov : C → UniversalSolution G φ hn X → Prop)
    (h : ∀ s₀ : UniversalSolution G φ hn X, ∃ c, ∀ᶠ s in 𝓝 s₀, s.profile = s₀.profile → cov c s) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → C), ∀ s, ∃ j, cov (c j) s := by
  have hP : ∀ P : Profile G φ X, ∃ (ι : Type) (_ : Countable ι) (c : ι → C),
      ∀ t : {s : UniversalSolution G φ hn X // s.profile = P}, ∃ j, cov (c j) t.val := by
    intro P
    have : SecondCountableTopology {s : UniversalSolution G φ hn X // s.profile = P} :=
      inferInstanceAs (SecondCountableTopology {s : UniversalSolution G φ hn X | s.profile = P})
    refine exists_countable_family_of_eventually (fun c (t : {s : UniversalSolution G φ hn X //
      s.profile = P}) ↦ cov c t.val) (fun t ↦ ?_)
    obtain ⟨c, hc⟩ := h t.val
    refine ⟨c, ?_⟩
    have h' := (continuous_subtype_val.tendsto t).eventually hc
    filter_upwards [h'] with t' ht'
    exact ht' (t'.property.trans t.property.symm)
  choose ι hι c hc using hP
  refine ⟨Σ P, ι P, inferInstance, fun j ↦ c j.1 j.2, fun s ↦ ?_⟩
  obtain ⟨j, hj⟩ := hc s.profile ⟨s, rfl⟩
  exact ⟨⟨s.profile, j⟩, hj⟩

/-- **Local universal coverage (named input, package 3 of gate2-cover)**: at every normalized
universal solution `s₀` there is ONE selected universal chart with the centre parity covering every
solution of the same generator profile in a neighbourhood of `s₀` (topology: seed, angles, filled
map). -/
@[expose] def SelectedLocalCoverage : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (s₀ : UniversalSolution G φ hn X),
    ∃ c : SelectedUniversalChart G φ hn X, c.CentreParity ∧
      ∀ᶠ s in 𝓝 s₀, s.profile = s₀.profile → c.Covers s.a s.d.val s.x s.z s.u

/-- **Universal coverage from local coverage** (Lindelöf over the second countable universal
solution spaces, profile by profile). -/
theorem selectedUniversalCoverage_of_localCoverage (h : SelectedLocalCoverage G φ) :
    SelectedUniversalCoverage G φ := by
  intro n hn X
  obtain ⟨ι, hι, c, hc⟩ := exists_countable_cover_of_local G φ
    (C := {c : SelectedUniversalChart G φ hn X // c.CentreParity})
    (fun c s ↦ c.val.Covers s.a s.d.val s.x s.z s.u)
    (fun s₀ ↦ by
      obtain ⟨c, hp, hc⟩ := h n hn X s₀
      exact ⟨⟨c, hp⟩, hc⟩)
  exact ⟨ι, hι, fun j ↦ (c j).val, fun j ↦ (c j).property, fun a d x z u ↦ hc ⟨a, d, x, z, u⟩⟩

/-- `hC` of endpoint row M2 from local coverage. -/
theorem exists_selectedZeroRegular_of_localCoverage (h : SelectedLocalCoverage G φ) :
    ∃ aStar, Orbit.SelectedZeroRegular G φ aStar :=
  exists_selectedZeroRegular_of_coverage G φ (selectedUniversalCoverage_of_localCoverage G φ h)

end JainFirst.Unconditional.Polygon.Cover
