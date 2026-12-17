module

public import JainFirst.NativeInterface.V2.OneNodeRecovery
public import JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.Coherence
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
Reflection exchanges the two boundary points of the four-marked moduli
interval. This transports the complete first-input smoothing and recovery
without introducing a second choice of normalized triangle.
-/

open Complex Filter Function Metric Set Topology
open scoped BigOperators ComplexConjugate ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- Both triangles and the chosen root slot of an actual one-edge tree. -/
@[expose] def twoTriangleDomainTree {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) : DomainTree O where
  edges := 1
  arity := fun _ ↦ 2
  domain := D
  labels := ![X, Y]
  parent := fun _ ↦ 0
  slot := fun _ ↦ slot

/-- The normalized representatives of the same one-edge tree. -/
abbrev twoTriangleTree {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) : DomainTree O :=
  twoTriangleDomainTree slot X Y (fun _ ↦ normalizedTriangle)

theorem twoTriangleDomainTree_valid {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (hleft : X slot.castSucc = Y 0) (hright : X slot.succ = Y 2) :
    (twoTriangleDomainTree slot X Y D).Valid := by
  refine ⟨fun _ ↦ le_rfl, fun e ↦ Fin.succ_pos (n := 1) e, ?_, ?_⟩
  · intro e f _ _
    exact Subsingleton.elim (α := Fin 1) e f
  · intro e
    have he : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) e 0
    subst e
    exact ⟨hleft, hright⟩

/-- The component clause of a two-triangle limit, with the dimension casts removed. -/
theorem twoTriangleDomainTree_limit_component {O : Type} {P : Fin 4 → O} {slot : Fin 2}
    {X Y : Fin 3 → O} {D : Fin 2 → Domain 2} {ds : ℕ → Domain 3}
    {φ : Fin 2 → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit P ds (twoTriangleDomainTree slot X Y D) φ) (v : Fin 2) :
    ∃ π : Fin 4 → Fin 3, Floer.V4.ComponentLimit P ( (![X, Y] : Fin 2 → Fin 3 → O) v)
      ds (D v) (φ v) π := by
  obtain ⟨r, s, hr, hs, π, hπ⟩ := h.2.2.1 v
  change 2 = s + 1 at hs
  have hr' : r = 2 := by omega
  have hs' : s = 1 := by omega
  subst r
  subst s
  exact ⟨π, hπ⟩

private theorem reflect_slot_castSucc_label {O : Type} (X : Fin 3 → O) (slot : Fin 2) :
    reflectDiscLabels X slot.rev.castSucc = X slot.succ := by
  fin_cases slot <;> rfl

private theorem reflect_slot_succ_label {O : Type} (X : Fin 3 → O) (slot : Fin 2) :
    reflectDiscLabels X slot.rev.succ = X slot.castSucc := by
  fin_cases slot <;> rfl

private theorem reflect_slot_puncture (slot : Fin 2) :
    normalizedTriangle.puncture slot.rev.succ = conj (normalizedTriangle.puncture slot.succ) := by
  rw [normalizedTriangle_reflect_puncture slot.rev.succ]
  have he : reflectTriangleIndex slot.rev.succ = slot.succ := by fin_cases slot <;> rfl
  rw [he]

private theorem reflect_output_puncture : normalizedTriangle.puncture 0 = conj (normalizedTriangle.puncture 0) :=
  normalizedTriangle_reflect_puncture 0

private theorem reflect_tendstoUniformlyOn {F : ℕ → ℂ → ℂ} {w : ℂ} {K : Set ℂ}
    (h : TendstoUniformlyOn F (fun _ ↦ w) atTop ((conj : ℂ → ℂ) '' K)) :
    TendstoUniformlyOn (fun k z ↦ conj (F k (conj z))) (fun _ ↦ conj w) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with k hk z hz
  rw [Complex.dist_conj_conj]
  exact hk (conj z) (mem_image_of_mem _ hz)

/-- Reversing the inputs also reverses the attached root slot. The two node
limits use the actual conjugated maps and the same reflected domains. -/
theorem twoTriangleTree_reflect {O : Type} (slot : Fin 2) {P : Fin 4 → O} {X Y : Fin 3 → O}
    (ds : ℕ → NormalizedDomain 3) (φ : Fin 2 → ℕ → DiscAutomorphism)
    (h : TreeConformalLimit P (fun k ↦ (ds k).val) (twoTriangleTree slot X Y) φ) :
    TreeConformalLimit (reflectDiscLabels P) (fun k ↦ (reflectQuadrilateral (ds k)).val)
      (twoTriangleTree slot.rev (reflectDiscLabels X) (reflectDiscLabels Y))
      (fun v k ↦ reflectDiscAutomorphism (φ v k)) := by
  have hedge : X slot.castSucc = Y 0 ∧ X slot.succ = Y 2 := h.1.2.2.2 (0 : Fin 1)
  have hl : reflectDiscLabels X slot.rev.castSucc = reflectDiscLabels Y 0 := by
    rw [reflect_slot_castSucc_label]
    exact hedge.2
  have hr : reflectDiscLabels X slot.rev.succ = reflectDiscLabels Y 2 := by
    rw [reflect_slot_succ_label]
    exact hedge.1
  refine ⟨twoTriangleDomainTree_valid _ _ _ _ hl hr, by simp [twoTriangleTree, twoTriangleDomainTree], ?_, ?_⟩
  · intro v
    obtain ⟨π, hπ⟩ := twoTriangleDomainTree_limit_component h v
    have hπ' := reflectQuadrilateral_componentLimit ds (φ v) π hπ
    refine ⟨2, 1, rfl, rfl, reflectTriangleIndex ∘ π ∘ reflectQuadrilateralIndex, ?_⟩
    fin_cases v <;> exact hπ'
  · intro e
    have he : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) e 0
    subst e
    have hN := h.2.2.2 (0 : Fin 1)
    have hForward : ∀ K : Set ℂ, IsCompact K → K ⊆ normalizedTriangle.surface →
        TendstoUniformlyOn (fun k z ↦ (φ 0 k).invFun ((φ 1 k).toFun z))
          (fun _ ↦ normalizedTriangle.puncture slot.succ) atTop K := hN.1
    have hBackward : ∀ K : Set ℂ, IsCompact K → K ⊆ normalizedTriangle.surface →
        TendstoUniformlyOn (fun k z ↦ (φ 1 k).invFun ((φ 0 k).toFun z))
          (fun _ ↦ normalizedTriangle.puncture 0) atTop K := hN.2
    constructor
    · intro K hK hKS
      have himg : ((conj : ℂ → ℂ) '' K) ⊆ normalizedTriangle.surface := by
        rintro _ ⟨z, hz, rfl⟩
        exact reflect_normalizedTriangle_surface (hKS hz)
      have hF := reflect_tendstoUniformlyOn (hForward _ (hK.image Complex.continuous_conj) himg)
      change TendstoUniformlyOn
        (fun k z ↦ (reflectDiscAutomorphism (φ 0 k)).invFun ((reflectDiscAutomorphism (φ 1 k)).toFun z))
        (fun _ ↦ normalizedTriangle.puncture slot.rev.succ) atTop K
      rw [reflect_slot_puncture slot]
      simpa only [reflectDiscAutomorphism, conj_conj] using hF
    · intro K hK hKS
      have himg : ((conj : ℂ → ℂ) '' K) ⊆ normalizedTriangle.surface := by
        rintro _ ⟨z, hz, rfl⟩
        exact reflect_normalizedTriangle_surface (hKS hz)
      have hF := reflect_tendstoUniformlyOn (hBackward _ (hK.image Complex.continuous_conj) himg)
      change TendstoUniformlyOn
        (fun k z ↦ (reflectDiscAutomorphism (φ 1 k)).invFun ((reflectDiscAutomorphism (φ 0 k)).toFun z))
        (fun _ ↦ normalizedTriangle.puncture 0) atTop K
      rw [reflect_output_puncture]
      simpa only [reflectDiscAutomorphism, conj_conj] using hF

/-- The parent tuple for inserting the child at the second root input. -/
def oneNodeSecondParentLabels {O : Type} (X Y : Fin 3 → O) : Fin 4 → O := ![X 0, X 1, Y 1, X 2]

private theorem reflect_oneNodeParentLabels {O : Type} (X Y : Fin 3 → O) :
    reflectDiscLabels (oneNodeParentLabels (reflectDiscLabels X) (reflectDiscLabels Y)) =
      oneNodeSecondParentLabels X Y := by
  funext i
  fin_cases i <;> rfl

private theorem reflect_oneNodeSecondParentLabels {O : Type} (X Y : Fin 3 → O) :
    reflectDiscLabels (oneNodeSecondParentLabels X Y) =
      oneNodeParentLabels (reflectDiscLabels X) (reflectDiscLabels Y) := by
  rw [← reflect_oneNodeParentLabels, reflectDiscLabels_reflectDiscLabels]

/-- The second endpoint's actual smoothed quadrilateral. -/
def oneNodeSecondParentDomain (p : SewingParameters 1 0) : Domain 3 :=
  (reflectQuadrilateral ⟨oneNodeParentDomain p, oneNodeParentDomain_normalized p⟩).val

theorem oneNodeSecondParentDomain_normalized (p : SewingParameters 1 0) :
    oneNodeSecondParentDomain p ∈ NormalizedDomain 3 :=
  (reflectQuadrilateral ⟨oneNodeParentDomain p, oneNodeParentDomain_normalized p⟩).property

/-- The second endpoint component gauges, conjugated on both source and target. -/
def oneNodeSecondGauge (v : Fin 2) (p : SewingParameters 1 0) : DiscAutomorphism :=
  reflectDiscAutomorphism (oneNodeSewingGauge v p)

/-- At the opposite endpoint the second and third parent inputs cluster at
the root's second input, with their exact attached component and labels. -/
theorem oneNodeSecond_treeConformalLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (seq : ℕ → SewingParameters 1 0)
    (hseq : ∀ k, SewingPositive (seq k)) (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    TreeConformalLimit (oneNodeSecondParentLabels X Y) (fun k ↦ oneNodeSecondParentDomain (seq k))
      (twoTriangleTree 1 X Y) (fun v k ↦ oneNodeSecondGauge v (seq k)) := by
  let X' := reflectDiscLabels X
  let Y' := reflectDiscLabels Y
  have h := oneNodeSewing_treeConformalLimit X' Y' hright hleft seq hseq hzero
  let ds (k : ℕ) : NormalizedDomain 3 := ⟨oneNodeParentDomain (seq k), oneNodeParentDomain_normalized (seq k)⟩
  have h₁ : TreeConformalLimit (oneNodeParentLabels X' Y') (fun k ↦ (ds k).val)
      (twoTriangleTree 0 X' Y') (fun v k ↦ oneNodeSewingGauge v (seq k)) := h
  have h' := twoTriangleTree_reflect 0 ds _ h₁
  change TreeConformalLimit (reflectDiscLabels (oneNodeParentLabels X' Y'))
    (fun k ↦ oneNodeSecondParentDomain (seq k))
    (twoTriangleTree 1 (reflectDiscLabels X') (reflectDiscLabels Y'))
    (fun v k ↦ oneNodeSecondGauge v (seq k)) at h'
  have hX : reflectDiscLabels X' = X := reflectDiscLabels_reflectDiscLabels X
  have hY : reflectDiscLabels Y' = Y := reflectDiscLabels_reflectDiscLabels Y
  rw [reflect_oneNodeParentLabels X Y, hX, hY] at h'
  exact h'

/-- Recover the second endpoint's chart for an arbitrary actual conformal-limit witness. -/
theorem oneNodeSecond_recoversTree {O : Type} (X Y : Fin 3 → O) (ds : ℕ → Domain 3)
    (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (h : ∃ r, TreeConformalLimit (oneNodeSecondParentLabels X Y) ds (twoTriangleTree 1 X Y) r) :
    ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ oneNodeSecondParentDomain (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := by
  obtain ⟨r, hr⟩ := h
  let d (k : ℕ) : NormalizedDomain 3 := ⟨ds k, hds k⟩
  have hl := twoTriangleTree_reflect 1 (P := oneNodeSecondParentLabels X Y) d r hr
  change TreeConformalLimit (reflectDiscLabels (oneNodeSecondParentLabels X Y))
    (fun k ↦ (reflectQuadrilateral (d k)).val)
    (oneNodeTree (reflectDiscLabels X) (reflectDiscLabels Y)) (fun v k ↦ reflectDiscAutomorphism (r v k)) at hl
  rw [reflect_oneNodeSecondParentLabels] at hl
  obtain ⟨seq, heq, hz⟩ := oneNodeSewing_recoversTree (reflectDiscLabels X) (reflectDiscLabels Y)
    (fun k ↦ (reflectQuadrilateral (d k)).val) (fun k ↦ (reflectQuadrilateral (d k)).property) ⟨_, hl⟩
  refine ⟨seq, heq.mono (fun k hk ↦ ⟨hk.1, ?_⟩), hz⟩
  have hf : (⟨oneNodeParentDomain (seq k), oneNodeParentDomain_normalized _⟩ : NormalizedDomain 3) =
      reflectQuadrilateral (d k) := Subtype.ext hk.2
  exact congrArg Subtype.val ((congrArg reflectQuadrilateral hf).trans (reflectQuadrilateral_reflect (d k)))

private def reflectTotal (w : SewingParameters 1 0 × ℂ) : SewingParameters 1 0 × ℂ := (w.1, conj w.2)

private theorem contDiff_reflectTotal : ContDiff ℝ ∞ reflectTotal :=
  contDiff_fst.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)

private def firstPatchForSecond {O : Type} (X Y : Fin 3 → O) (v : Fin 2) : SewingPatch O 1 0 3 2 :=
  oneNodeSewingPatch (reflectDiscLabels X) (reflectDiscLabels Y) v

/-- The reflected patch uses the actual punctured component regions and thin
collars, with both charts still mapping into one common normalized parent. -/
def oneNodeSecondSewingPatch {O : Type} (X Y : Fin 3 → O) (v : Fin 2) : SewingPatch O 1 0 3 2 where
  parentLabels := oneNodeSecondParentLabels X Y
  componentLabels := ![X, Y] v
  parentDomain := oneNodeSecondParentDomain
  componentDomain _ := normalizedTriangle
  region := reflectTotal ⁻¹' (firstPatchForSecond X Y v).region
  thin := reflectTotal ⁻¹' (firstPatchForSecond X Y v).thin
  embed p z := conj ((firstPatchForSecond X Y v).embed p (conj z))

theorem oneNodeSecondSewingPatch_representsVertex {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    RepresentsVertex (oneNodeSecondSewingPatch X Y v) (twoTriangleTree 1 X Y) v :=
  ⟨rfl, oneNodeParameter 0, oneNodeParameter_nodal, rfl, fun _ ↦ rfl⟩

theorem oneNodeSecondSewingPatch_eq_gauge {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    EqOn ((oneNodeSecondSewingPatch X Y v).embed p) (oneNodeSecondGauge v p).toFun
      {z | (p, z) ∈ (oneNodeSecondSewingPatch X Y v).region} := by
  intro z hz
  exact congrArg (conj : ℂ → ℂ) (oneNodeSewingPatch_eq_gauge (reflectDiscLabels X) (reflectDiscLabels Y) v hp hz)

/-- The second endpoint has an actual open parameter chart of the same dimension. -/
def oneNodeSecondSewingChart : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3) :=
  oneNodeSewingChart.transHomeomorph reflectQuadrilateralHomeomorph

theorem oneNodeSecondSewingPatch_coordinates {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (1 : ℕ) + 0 = 3 - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧ (oneNodeSecondSewingPatch X Y v).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (oneNodeSecondSewingPatch X Y v).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source :=
  ⟨rfl, oneNodeSecondSewingChart, rfl, fun _ hp ↦ ⟨hp, rfl⟩, fun _ _ _ hp ↦ parameter_mem_closure hp⟩

private theorem secondPatch_region_surface {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} : {z | (p, z) ∈ (oneNodeSecondSewingPatch X Y v).region} ⊆
      normalizedTriangle.surface := by
  intro z hz
  have h := oneNodeSewingPatch_region_surface (reflectDiscLabels X) (reflectDiscLabels Y) v (p := p) hz
  simpa only [conj_conj] using reflect_normalizedTriangle_surface h

private theorem secondPatch_mapsTo {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    MapsTo ((oneNodeSecondSewingPatch X Y v).embed p)
      {z | (p, z) ∈ (oneNodeSecondSewingPatch X Y v).region} (oneNodeSecondParentDomain p).surface := by
  intro z hz
  have hf := oneNodeSewingPatch_mapsTo (reflectDiscLabels X) (reflectDiscLabels Y) v hp hz
  exact reflectQuadrilateral_mapsTo_surface ⟨oneNodeParentDomain p, oneNodeParentDomain_normalized p⟩ hf

private theorem secondPatch_injOn {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    InjOn ((oneNodeSecondSewingPatch X Y v).embed p) {z | (p, z) ∈ (oneNodeSecondSewingPatch X Y v).region} := by
  intro z hz w hw heq
  have h := Complex.isometry_conj.injective heq
  exact Complex.isometry_conj.injective (oneNodeSewingPatch_injOn (reflectDiscLabels X) (reflectDiscLabels Y) v hp hz hw h)

private theorem secondPatch_isOpen {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ normalizedTriangle.surface} |
      w.val ∈ (oneNodeSecondSewingPatch X Y v).region} := by
  let S := {w : SewingParameters 1 0 × ℂ // w.2 ∈ normalizedTriangle.surface}
  let f : S → S := fun w ↦ ⟨reflectTotal w.val, reflect_normalizedTriangle_surface w.property⟩
  have hcont : Continuous f := (contDiff_reflectTotal.continuous.comp continuous_subtype_val).subtype_mk _
  exact (oneNodeSewingPatch_isOpen_region (reflectDiscLabels X) (reflectDiscLabels Y) v).preimage hcont

private theorem secondPatch_contDiffOn {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ (oneNodeSecondSewingPatch X Y v).embed w.1 w.2)
      (oneNodeSecondSewingPatch X Y v).region := by
  have hmap : MapsTo reflectTotal (oneNodeSecondSewingPatch X Y v).region
      (oneNodeSewingPatch (reflectDiscLabels X) (reflectDiscLabels Y) v).region :=
    fun _ hw ↦ hw
  have h := (oneNodeSewingPatch_contDiffOn (reflectDiscLabels X) (reflectDiscLabels Y) v).comp
    contDiff_reflectTotal.contDiffOn hmap
  exact Complex.conjCLE.contDiff.comp_contDiffOn h

/-- The reflected patches satisfy the same actual smoothness, region and gauge
clauses as the first endpoint. -/
theorem oneNodeSecondSewingPatch_geometry {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    let C := oneNodeSecondSewingPatch X Y v
    (∀ p, SewingPositive p →
      ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
      InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
      {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    C.thin ⊆ C.region ∧
    (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region} ∧
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) C.region ∧
    (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
    ∀ p, SewingPositive p → ∃ φ : DiscAutomorphism, EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region} := by
  dsimp only
  refine ⟨?_, ?_, ?_, secondPatch_isOpen X Y v, secondPatch_contDiffOn X Y v, fun _ ↦ contDiff_const, ?_⟩
  · intro p hp
    have hpz : ContDiff ℝ ∞ (fun z : ℂ ↦ (p, z)) := contDiff_const.prodMk contDiff_id
    exact ⟨(secondPatch_contDiffOn X Y v).comp hpz.contDiffOn (fun z hz ↦ hz), secondPatch_injOn X Y v hp,
      secondPatch_region_surface X Y v, secondPatch_mapsTo X Y v hp⟩
  · exact preimage_mono (oneNodeSewingPatch_thin_subset_region _ _ _)
  · intro p hp z hz
    exact oneNodeSewingPatch_nodal_region (reflectDiscLabels X) (reflectDiscLabels Y) v hp _
      (reflect_normalizedTriangle_surface hz)
  · exact fun p hp ↦ ⟨oneNodeSecondGauge v p, oneNodeSecondSewingPatch_eq_gauge X Y v hp⟩

/-- The actual image of the reflected cut chart. -/
def oneNodeSecondSewingPatchImage {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (p : SewingParameters 1 0) : Set ℂ :=
  (oneNodeSecondSewingPatch X Y v).embed p '' {z | (p, z) ∈ (oneNodeSecondSewingPatch X Y v).region}

private theorem oneNodeSecondSewingPatchImage_eq {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (p : SewingParameters 1 0) : oneNodeSecondSewingPatchImage X Y v p =
      (conj : ℂ → ℂ) '' oneNodeSewingPatchImage (reflectDiscLabels X) (reflectDiscLabels Y) v p := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨conj w, hw, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨conj w, ?_, ?_⟩
    · change (p, conj (conj w)) ∈ (firstPatchForSecond X Y v).region
      rw [conj_conj]
      exact hw
    · change conj ((firstPatchForSecond X Y v).embed p (conj (conj w))) = _
      rw [conj_conj]
      rfl

private theorem reflectQuadrilateral_image_surface (d : NormalizedDomain 3) :
    (conj : ℂ → ℂ) '' d.val.surface = (reflectQuadrilateral d).val.surface := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact reflectQuadrilateral_mapsTo_surface d hw
  · intro hz
    have h := reflectQuadrilateral_mapsTo_surface (reflectQuadrilateral d) hz
    rw [reflectQuadrilateral_reflect] at h
    exact ⟨conj z, h, conj_conj z⟩

/-- These two cut charts cover the entire actual positive quadrilateral. -/
theorem oneNodeSecondSewingPatch_covers {O : Type} (X Y : Fin 3 → O) {p : SewingParameters 1 0}
    (hp : SewingPositive p) : oneNodeSecondSewingPatchImage X Y 0 p ∪ oneNodeSecondSewingPatchImage X Y 1 p =
      (oneNodeSecondParentDomain p).surface := by
  rw [oneNodeSecondSewingPatchImage_eq, oneNodeSecondSewingPatchImage_eq, ← Set.image_union,
    oneNodeSewingPatch_covers _ _ hp]
  exact reflectQuadrilateral_image_surface ⟨oneNodeParentDomain p, oneNodeParentDomain_normalized p⟩

end JainFirst.NativeInterface.V2
