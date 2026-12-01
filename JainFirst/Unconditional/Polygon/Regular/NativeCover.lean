module

public import JainFirst.Unconditional.Polygon.Recover.Recovery
public import JainFirst.Unconditional.Polygon.Recover.NativeCoverage

/-!
# A countable cover of the universal polygon moduli by native charts (PR-1, parity-free)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Proposition 3.2.1 and the
proof of Theorem 3.1.6 (the universal moduli space is a separable Banach manifold, covered by
countably many charts given by the universal section); Seidel, *Fukaya categories and
Picard–Lefschetz theory*, §9k (the universal linearized operator (9.26) at every point of the
moduli space).

* `CentredChart G φ hn X`: a shared selected native chart (`Capping.SelectedNativeChart`, the
  literal section of the selected family) together with the universal solution at its centre.
* `CoversNearby c s`: the chart `c` covers (`Centre.SelectedUniversalChart.Covers`: a zero of its
  literal section in its universal neighbourhood, with the transported chords, domain and map)
  every universal solution of the profile of `s` in a neighbourhood of `s`.
* `centredChart_coversNearby`: every native chart covers a neighbourhood of its centre
  (`SelectedNativeChart.coversNear` with the unconditional recovery `recoversNear`).
* **`exists_nativeCover`**: for every stable profile, countably many native charts such that every
  universal solution has a chart of the family covering a neighbourhood of it. No centre parity
  is used.
-/

@[expose] public noncomputable section

open Filter Function Set Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

/-- **A centred native chart**: a shared selected native chart together with the universal
solution at its centre. -/
abbrev CentredChart {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) : Type :=
  Σ s₀ : UniversalSolution G φ hn X, SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u

namespace CentredChart

variable {G φ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- The universal chart of a centred native chart: the literal section, its value-controlled
region and its universal neighbourhood. -/
abbrev chart (c : CentredChart G φ hn X) : SelectedUniversalChart G φ hn X :=
  c.2.toUniversalChart

end CentredChart

variable {G φ}

/-- **Local coverage by one chart**: `c` covers every universal solution of the profile of `s`
in a neighbourhood of `s`. -/
def CoversNearby {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} (c : CentredChart G φ hn X)
    (s : UniversalSolution G φ hn X) : Prop :=
  ∀ᶠ t in 𝓝 s, t.profile = s.profile → c.chart.Covers t.a t.d.val t.x t.z t.u

/-- Every native chart covers a neighbourhood of its centre (unconditional recovery). -/
theorem centredChart_coversNearby {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}
    (s₀ : UniversalSolution G φ hn X)
    (c : SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :
    CoversNearby (⟨s₀, c⟩ : CentredChart G φ hn X) s₀ :=
  c.coversNear c.recoversNear

variable (G φ)

/-- **A countable native cover (PR-1).** For every stable profile there are countably many
centred native charts such that every universal solution has a chart of the family covering all
solutions of its profile in a neighbourhood of it. -/
theorem exists_nativeCover (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) :
    ∃ (ι : Type) (_ : Countable ι) (c : ι → CentredChart G φ hn X),
      ∀ s : UniversalSolution G φ hn X, ∃ j, CoversNearby (c j) s := by
  have hc : ∀ s₀ : UniversalSolution G φ hn X,
      Nonempty (SelectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u) :=
    fun s₀ ↦ exists_selectedNativeChart G φ s₀.a hn X s₀.d s₀.x s₀.z s₀.u
  let cs : UniversalSolution G φ hn X → CentredChart G φ hn X :=
    fun s₀ ↦ ⟨s₀, Classical.choice (hc s₀)⟩
  have hcs : ∀ s₀, CoversNearby (cs s₀) s₀ := fun s₀ ↦ centredChart_coversNearby s₀ _
  have hP : ∀ P : Profile G φ X, ∃ T : Set (UniversalSolution G φ hn X), T.Countable ∧
      ∀ t : UniversalSolution G φ hn X, t.profile = P → ∃ y ∈ T, CoversNearby (cs y) t := by
    intro P
    let S : Set (UniversalSolution G φ hn X) := {s | s.profile = P}
    let f : S → Set S := fun s ↦
      interior {t : S | (cs s.val).chart.Covers t.val.a t.val.d.val t.val.x t.val.z t.val.u}
    have hf : ∀ s, f s ∈ 𝓝 s := by
      intro s
      refine interior_mem_nhds.2 ?_
      have h := (continuous_subtype_val.tendsto s).eventually (hcs s.val)
      filter_upwards [h] with t ht
      exact ht ((show t.val.profile = P from t.property).trans
        (show s.val.profile = P from s.property).symm)
    obtain ⟨T, hT, hcov⟩ := TopologicalSpace.countable_cover_nhds hf
    refine ⟨Subtype.val '' T, hT.image _, fun t ht ↦ ?_⟩
    have hmem : (⟨t, ht⟩ : S) ∈ ⋃ y ∈ T, f y := hcov ▸ mem_univ _
    obtain ⟨y, hy, hty⟩ := mem_iUnion₂.1 hmem
    refine ⟨y.val, mem_image_of_mem _ hy, ?_⟩
    have hN := mem_interior_iff_mem_nhds.1 hty
    obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype S _ _).1 hN
    filter_upwards [hU] with t' ht' hprof
    have hS : t' ∈ S := show t'.profile = P from hprof.trans ht
    exact hsub (show (⟨t', hS⟩ : S).val ∈ U from ht')
  choose T hT hTc using hP
  have : Countable (⋃ P : Profile G φ X, T P) := (countable_iUnion hT).to_subtype
  refine ⟨⋃ P : Profile G φ X, T P, inferInstance, fun j ↦ cs j.val, fun s ↦ ?_⟩
  obtain ⟨y, hy, hcov⟩ := hTc s.profile s rfl
  exact ⟨⟨y, mem_iUnion.2 ⟨s.profile, hy⟩⟩, hcov⟩

end JainFirst.Unconditional.Polygon.Regular
