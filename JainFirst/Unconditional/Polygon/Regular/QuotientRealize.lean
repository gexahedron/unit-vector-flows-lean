module

public import JainFirst.Unconditional.Polygon.Regular.GoodCover
public import JainFirst.Unconditional.Polygon.Regular.Normalize
public import JainFirst.Unconditional.Polygon.Orbit.CentreContinuity
public import JainFirst.Unconditional.Polygon.Orbit.SelectedTube
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-!
# The quotient chart of a native chart on its good region (conjunct 13 of `PolygonChart.Realized`)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 and its proof
(§3.2, Theorem A.3.3: the moduli space near a solution is homeomorphic to the zero set of the
section in a slice through it; a chart centred at `u₀` describes the moduli space near every
solution `u₁` it contains); Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9e–9k.

For a centred native chart `c` (centre `s₀`), a parameter `q`, and chords `x, z` of `D⋆ q` that are
the transported centre chords, the good region
`goodRegion c q = {b | (q, b) ∈ U ∧ ‖b.2 - p₀‖ + ‖T.read b.1‖ < goodRadius c}` carries the
quotient chart of the zeros of the literal slice `b ↦ sectionMap (q, b)`:

* **`exists_goodQuotientChart`**: for any representative map of the zeros with the native domain
  and map (conjunct 12) and any zero `b₀` there, there is an open partial homeomorphism from the
  zero set onto an open subset of the actual moduli space `(D⋆ q).Moduli X x z` realizing conjunct 13
  (`Lift.exists_quotientChartRealization`): continuity (`Orbit.continuousAt_cfg_of_transported`,
  `Orbit.polygonValueTube_map_close_at`, `Orbit.selected_hE`), injectivity modulo
  reparametrization (`Lift.moduliPoint_injective_of_transported`, slice
  `Lift.harmonicNormalizedSource_slice`), openness of saturations (normalization
  `continuousAt_normalizedSolution`, slice rigidity `eq_of_moduliPoint_eq_normalized`, recovery at
  the zero `CentredChart.goodRadius_spec`).
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

/-- Transport of generators between seeds composes. -/
theorem seedEquiv_trans (a a' a'' : Λ) (Y Z : Label) (g : (selectedGeometry G φ a).Generators Y Z) :
    selectedGeneratorsSeedEquiv G φ a' a'' Y Z (selectedGeneratorsSeedEquiv G φ a a' Y Z g) =
      selectedGeneratorsSeedEquiv G φ a a'' Y Z g := by
  simp only [selectedGeneratorsSeedEquiv_apply, cast_cast]

section General

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- **The good region of a centred native chart at the parameter `q`.** -/
def goodRegion (c : CentredChart G φ hn X) (q : Λ) : Set (c.2.model.W × (Fin (n - 2) → ℝ)) :=
  {b | (q, b) ∈ c.2.U ∧ ‖b.2 - harmonicNormalizedSourceCenter hn c.1.d‖ +
    ‖c.2.model.T.read b.1‖ < c.goodRadius}

theorem isOpen_goodRegion (c : CentredChart G φ hn X) (q : Λ) : IsOpen (goodRegion c q) :=
  (c.2.isOpen_U.preimage (continuous_const.prodMk continuous_id)).inter
    (isOpen_lt ((continuous_norm.comp (continuous_snd.sub continuous_const)).add
      (continuous_norm.comp (c.2.model.T.read.continuous.comp continuous_fst))) continuous_const)

theorem goodRegion_subset_valueRegion (c : CentredChart G φ hn X) (q : Λ) :
    goodRegion c q ⊆ c.2.model.valueRegion c.2.valueRadius :=
  fun _ hb ↦ (c.2.U_subset hb.1).2

theorem goodRegion_subset_tubeRegion (c : CentredChart G φ hn X) (q : Λ) :
    goodRegion c q ⊆ c.2.model.T.region (harmonicNormalizedSource hn c.1.d).transportParameters :=
  fun _ hb ↦ c.2.model.region_subset (goodRegion_subset_valueRegion c q hb).1

/-- The transported domains are normalized. -/
theorem source_domain_mem (d₀ : NormalizedDomain n) (p : Fin (n - 2) → ℝ) :
    (harmonicNormalizedSource hn d₀).domain p ∈ NormalizedDomain n := by
  rw [harmonicNormalizedSource_domain, harmonicNormalizedDomainChart_apply]
  exact (normalizedDomainArityHomeomorph n hn p).2

/-- The domain parameter of a transported domain. -/
theorem domainParameter_of_domain (d₀ d : NormalizedDomain n) (p : Fin (n - 2) → ℝ)
    (h : d.val = (harmonicNormalizedSource hn d₀).domain p) : domainParameter hn d = p := by
  have h' : d = normalizedDomainArityHomeomorph n hn p := by
    apply Subtype.ext
    rw [h, harmonicNormalizedSource_domain, harmonicNormalizedDomainChart_apply]
  rw [domainParameter, h', Homeomorph.symm_apply_apply]

end General

variable {m : ℕ} {hn : 2 ≤ m + 2} {X : Fin (m + 3) → Label}

set_option maxHeartbeats 1600000 in
/-- **The quotient chart of the good region** (conjunct 13). -/
theorem exists_goodQuotientChart (c : CentredChart G φ hn X) (q : Λ)
    {x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2)))}
    (hx : ∀ i, x i = selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i))
    (hz : z = selectedGeneratorsSeedEquiv G φ c.1.a q _ _ c.1.z)
    (represent : {b // b ∈ goodRegion c q ∧ c.2.model.sectionMap (q, b) = 0} →
      (selectedGeometry G φ q).Configurations X x z)
    (hdom : ∀ b, (represent b).val.1 = (harmonicNormalizedSource hn c.1.d).domain b.val.2)
    (hmap : ∀ b, (represent b).val.2.solution.toFun =
      c.2.model.T.map b.val.1 ∘ (harmonicNormalizedSource hn c.1.d).discTransportInverse b.val.2)
    (b₀ : {b // b ∈ goodRegion c q ∧ c.2.model.sectionMap (q, b) = 0}) :
    ∃ chart : OpenPartialHomeomorph {b // c.2.model.sectionMap (q, b) = 0}
        ((selectedGeometry G φ q).Moduli X x z),
      QuotientChartRealization (selectedGeometry G φ q) X x z
        (fun b ↦ c.2.model.sectionMap (q, b)) (goodRegion c q) represent chart := by
  classical
  set Src := harmonicNormalizedSource hn c.1.d with hSrc
  have hRT := goodRegion_subset_tubeRegion c q
  -- continuity
  have hcont : Continuous represent := by
    rw [continuous_iff_continuousAt]
    intro b
    have hb : b.val ∈ (goodRegion c q) := b.property.1
    exact Orbit.continuousAt_cfg_of_transported (selectedGeometry G φ q) hn c.1.d c.2.model.T
      (Orbit.selectedGeometry_expand_embed G φ q hn X) (fun b ↦ c.2.model.sectionMap (q, b)) (goodRegion c q) hRT
      b.property.1 b.property.2 represent hdom (fun b' ↦ by rw [hmap b']; exact fun _ _ ↦ rfl)
      (fun ε hε ↦ Orbit.polygonValueTube_map_close_at G φ c.2.model.A (FloerGeometry.sideLabels X)
        c.2.model.T c.2.model.tube_eq b.val.1 hε) (Orbit.selected_hE _ hn c.1.d _ (hRT hb).2)
  -- injectivity modulo reparametrization
  have hinj : ∀ b b', moduliPoint (selectedGeometry G φ q) X x z (represent b) =
      moduliPoint (selectedGeometry G φ q) X x z (represent b') → b = b' := by
    intro b b' h
    exact Lift.moduliPoint_injective_of_transported (selectedGeometry G φ q) X x z c.2.model.T
      (harmonicPolygonSobolevData_valid c.1.d.val hn (selectedWeight G φ))
      (Q := Src.transportParameters) Src.domain Src.discTransportInverse
      (fun p _ q' _ f hf ↦ Lift.harmonicNormalizedSource_slice hn c.1.d f hf)
      (fun p hp y hy ↦ ⟨Src.discTransport p y, Src.discTransport_mapsTo hp hy,
        Src.discTransportInverse_left hp hy⟩)
      (Zs := {b | b ∈ (goodRegion c q) ∧ c.2.model.sectionMap (q, b) = 0}) (fun b hb ↦ hRT hb.1) represent hdom
      (fun b' ↦ by rw [hmap b']; exact fun _ _ ↦ rfl) b b' h
  -- openness of saturations
  have hopen : ∀ N : Set {b // b ∈ (goodRegion c q) ∧ c.2.model.sectionMap (q, b) = 0}, IsOpen N →
      IsOpen {v : (selectedGeometry G φ q).Configurations X x z |
        ∃ b ∈ N, moduliPoint (selectedGeometry G φ q) X x z (represent b) =
          moduliPoint (selectedGeometry G φ q) X x z v} := by
    intro N hN
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨b₁, hb₁N, hb₁v⟩
    -- the open set of states around `b₁`
    obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 hN
    have hb₁O : b₁.val ∈ O ∩ (goodRegion c q) := by
      refine ⟨?_, b₁.property.1⟩
      rw [← hON] at hb₁N
      exact hb₁N
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.inter (isOpen_goodRegion c q)) _ hb₁O
    -- the normalized solution of `v` is the solution of `b₁`
    set s₁ := normalizedSolution G φ (hn := hn) q v with hs₁
    have hmod : moduliPoint (selectedGeometry G φ q) X x z s₁.toConfiguration =
        moduliPoint (selectedGeometry G φ q) X x z (represent b₁) :=
      (moduliPoint_normalizedSolution v).trans hb₁v.symm
    obtain ⟨hd₁, hu₁⟩ := eq_of_moduliPoint_eq_normalized hn _ _ s₁.d.property
      (by rw [hdom]; exact source_domain_mem c.1.d b₁.val.2) hmod
    have hdom₁ : s₁.d.val = Src.domain b₁.val.2 := hd₁.trans (hdom b₁)
    have hp₁ : domainParameter hn s₁.d = b₁.val.2 := domainParameter_of_domain c.1.d s₁.d _ hdom₁
    have hprof₁ : s₁.profile = c.1.profile := by
      simp only [UniversalSolution.profile, s₁, normalizedSolution]
      rw [show x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i) from funext hx,
        hz]
      simp only [seedEquiv_trans]
    have hmap₁ : EqOn (c.2.model.T.map b₁.val.1 ∘ Src.discTransportInverse (domainParameter hn s₁.d))
        s₁.u.toFun s₁.d.val.surface := by
      intro w hw
      rw [hp₁, ← hmap b₁]
      have h := hu₁ hw
      rw [UniversalSolution.toConfiguration_solution] at h
      exact h.symm
    have hU₁ : (s₁.a, (b₁.val.1, domainParameter hn s₁.d)) ∈ c.2.U := by
      rw [hp₁]
      exact b₁.property.1.1
    have hgood₁ : ‖domainParameter hn s₁.d - harmonicNormalizedSourceCenter hn c.1.d‖ +
        ‖c.2.model.T.read b₁.val.1‖ < c.goodRadius := by
      rw [hp₁]
      exact b₁.property.1.2
    have hrec := c.goodRadius_spec s₁ b₁.val.1 hprof₁ hU₁ hgood₁ hmap₁ ε hε
    have hev := (continuousAt_normalizedSolution (hn := hn) v).eventually hrec
    filter_upwards [hev] with v' hv'
    set s := normalizedSolution G φ (hn := hn) q v' with hs
    obtain ⟨ξ, hξ, hp, hzero, hEq⟩ := hv' rfl
    set p := domainParameter hn s.d with hpdef
    have hb' : (ξ, p) ∈ O ∩ (goodRegion c q) := by
      apply hball
      rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      have h2 : p - b₁.val.2 = domainParameter hn s.d - domainParameter hn s₁.d := by rw [hp₁]
      rw [h2]
      exact max_lt hξ hp
    let b' : {b // b ∈ (goodRegion c q) ∧ c.2.model.sectionMap (q, b) = 0} := ⟨(ξ, p), hb'.2, hzero⟩
    refine ⟨b', ?_, ?_⟩
    · rw [← hON]
      exact hb'.1
    -- the moduli point of the recovered zero
    have hdom' : (represent b').val.1 = s.toConfiguration.val.1 := by
      rw [hdom b', UniversalSolution.toConfiguration_domain]
      exact source_domain_domainParameter hn c.1.d s.d
    refine (moduliPoint_eq_of_eqOn _ _ hdom' ?_).trans (moduliPoint_normalizedSolution v')
    intro w hw
    rw [hmap b', UniversalSolution.toConfiguration_solution]
    rw [hdom', UniversalSolution.toConfiguration_domain] at hw
    exact hEq hw
  exact Lift.exists_quotientChartRealization (selectedGeometry G φ q) X x z
    (fun b ↦ c.2.model.sectionMap (q, b)) (isOpen_goodRegion c q) represent b₀ hcont hinj hopen

end JainFirst.Unconditional.Polygon.Regular
