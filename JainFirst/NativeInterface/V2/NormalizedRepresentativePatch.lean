module

public import JainFirst.NativeInterface.V2.NormalizedDomainChart
public import JainFirst.NativeInterface.V2.StableNormalization
public import JainFirst.Floer.V4.RelativeRescaling
import JainFirst.NativeInterface.V2.ComponentAngleConvergence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V4.Coherence
import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.V5.Cards.ClassInvariantDomains
import JainFirst.Floer.Cards.ClassInvariantExtension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interior coordinate patches for stable disc representatives

A fixed change from normalized coordinates to a limiting representative has an
increasing boundary lift. Anchor that lift at the representative's output angle.
The last normalized angle is fixed, so all the lifted angles remain within the
actual angle range of the representative as the parent coordinates vary.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2

open Floer

private def boundaryLift (g : DiscAutomorphism) : ℝ → ℝ :=
  Classical.choose (Floer.V5.positiveLift g)

private theorem boundaryLift_spec (g : DiscAutomorphism) :
    Continuous (boundaryLift g) ∧ StrictMono (boundaryLift g) ∧
      (∀ θ, boundaryLift g (θ + 2 * Real.pi) = boundaryLift g θ + 2 * Real.pi) ∧
      ∀ θ, g.toFun (Circle.exp θ) = (Circle.exp (boundaryLift g θ) : ℂ) :=
  Classical.choose_spec (Floer.V5.positiveLift g)

private def anchoredAngle (g : DiscAutomorphism) (a θ : ℝ) : ℝ :=
  boundaryLift g θ - (boundaryLift g 0 - a)

private theorem anchoredAngle_zero (g : DiscAutomorphism) (a : ℝ) :
    anchoredAngle g a 0 = a := by
  unfold anchoredAngle
  ring

private theorem anchoredAngle_strictMono (g : DiscAutomorphism) (a : ℝ) :
    StrictMono (anchoredAngle g a) := fun _ _ h ↦
  sub_lt_sub_right ((boundaryLift_spec g).2.1 h) _

private theorem anchoredAngle_continuous (g : DiscAutomorphism) (a : ℝ) :
    Continuous (anchoredAngle g a) :=
  (boundaryLift_spec g).1.sub continuous_const

private theorem anchoredAngle_period (g : DiscAutomorphism) (a θ : ℝ) :
    anchoredAngle g a (θ + 2 * Real.pi) = anchoredAngle g a θ + 2 * Real.pi := by
  unfold anchoredAngle
  rw [(boundaryLift_spec g).2.2.1]
  ring

private theorem anchoredAngle_mem (g : DiscAutomorphism) (a : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    anchoredAngle g a θ ∈ Ico a (a + 2 * Real.pi) := by
  have h₀ := (boundaryLift_spec g).2.1.monotone hθ.1
  have h₁ := (boundaryLift_spec g).2.1 hθ.2
  have hperiod := (boundaryLift_spec g).2.2.1 0
  rw [zero_add] at hperiod
  constructor <;> unfold anchoredAngle <;> linarith

private theorem anchoredAngle_phase (g : DiscAutomorphism) {a : ℝ}
    (h₀ : g.toFun (Circle.exp 0) = (Circle.exp a : ℂ)) (θ : ℝ) :
    g.toFun (Circle.exp θ) = (Circle.exp (anchoredAngle g a θ) : ℂ) := by
  have hl := (boundaryLift_spec g).2.2.2
  have hout : Circle.exp (boundaryLift g 0) = Circle.exp a :=
    Subtype.ext ((hl 0).symm.trans h₀)
  have hshift : Circle.exp (boundaryLift g 0 - a) = 1 := by
    rw [Circle.exp_sub, hout, div_self']
  rw [anchoredAngle, Circle.exp_sub, hshift, div_one]
  exact hl θ

private theorem reference_output {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i) :
    g.toFun (Circle.exp 0) = (Circle.exp (d.angle 0) : ℂ) := by
  have h := hg 0
  change g.toFun (Circle.exp (e.val.angle 0)) = (Circle.exp (d.angle 0) : ℂ) at h
  rwa [e.property.1] at h

private theorem anchoredAngle_at_reference {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i)
    (i : Fin (n + 1)) : anchoredAngle g (d.angle 0) (e.val.angle i) = d.angle i := by
  have he := anchoredAngle_mem g (d.angle 0) ⟨e.val.angle_nonneg i, e.val.angle_lt i⟩
  have hd : d.angle i ∈ Ico (d.angle 0) (d.angle 0 + 2 * Real.pi) :=
    ⟨d.ordered.monotone (Fin.zero_le _), by linarith [d.angle_lt i, d.angle_nonneg 0]⟩
  apply Circle.exp_injOn_Ico (by ring_nf; exact le_rfl) he hd
  apply Subtype.ext
  exact (anchoredAngle_phase g (reference_output d e g hg) (e.val.angle i)).symm.trans (hg i)

/-- Transport every normalized parent to the fixed representative coordinates.
The output and last angle remain fixed, and the middle angles preserve their order. -/
def pullbackNormalizedDomain {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i)
    (p : NormalizedDomain n) : Domain n where
  angle i := anchoredAngle g (d.angle 0) (p.val.angle i)
  angle_nonneg i := by
    have h := (anchoredAngle_strictMono g (d.angle 0)).monotone (p.val.angle_nonneg i)
    rw [anchoredAngle_zero] at h
    exact (d.angle_nonneg 0).trans h
  angle_lt i := by
    have h := (anchoredAngle_strictMono g (d.angle 0)).monotone
      (p.val.ordered.monotone (Fin.le_last i))
    have hl : anchoredAngle g (d.angle 0) (p.val.angle (Fin.last n)) = d.angle (Fin.last n) := by
      rw [p.property.2.1, ← e.property.2.1]
      exact anchoredAngle_at_reference d e g hg _
    rw [hl] at h
    exact h.trans_lt (d.angle_lt _)
  ordered := (anchoredAngle_strictMono g (d.angle 0)).comp p.val.ordered

/-- The representative component's punctures are the actual images of the parent marks. -/
theorem pullbackNormalizedDomain_puncture {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i)
    (p : NormalizedDomain n) (i : Fin (n + 1)) :
    g.toFun (p.val.puncture i) = (pullbackNormalizedDomain d e g hg p).puncture i := by
  exact anchoredAngle_phase g (reference_output d e g hg) (p.val.angle i)

/-- Each open boundary side, including the wrapped output side, maps onto the
corresponding side of the transported domain. -/
theorem pullbackNormalizedDomain_image_side {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i)
    (p : NormalizedDomain n) (i : Fin (n + 1)) :
    g.toFun '' p.val.side i = (pullbackNormalizedDomain d e g hg p).side i := by
  let A := anchoredAngle g (d.angle 0)
  let q := pullbackNormalizedDomain d e g hg p
  have hstart : A (Floer.V5.sideStart p.val i) = Floer.V5.sideStart q i := by
    unfold Floer.V5.sideStart
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      change A (p.val.angle (Fin.last n) - 2 * Real.pi) = A (p.val.angle (Fin.last n)) - _
      have h := anchoredAngle_period g (d.angle 0) (p.val.angle (Fin.last n) - 2 * Real.pi)
      rw [sub_add_cancel] at h
      change A (p.val.angle (Fin.last n)) = A (p.val.angle (Fin.last n) - 2 * Real.pi) + _ at h
      linarith
    · simp only [hi, ite_false]
      rfl
  let phase (θ : ℝ) : ℂ := Circle.exp θ
  change g.toFun '' (phase '' Ioo (Floer.V5.sideStart p.val i) (p.val.angle i)) =
    phase '' Ioo (Floer.V5.sideStart q i) (q.angle i)
  have hmaps : (fun θ ↦ g.toFun (phase θ)) = (fun θ ↦ phase (A θ)) :=
    funext fun θ ↦ anchoredAngle_phase g (reference_output d e g hg) θ
  rw [Set.image_image, hmaps, ← Set.image_image,
    (anchoredAngle_continuous g (d.angle 0)).image_Ioo_of_strictMono
      (anchoredAngle_strictMono g (d.angle 0))]
  change phase '' Ioo (A (Floer.V5.sideStart p.val i)) (A (p.val.angle i)) = _
  rw [hstart]
  rfl

private theorem domain_eq_of_angles {n : ℕ} {d e : Domain n} (h : d.angle = e.angle) : d = e := by
  cases d
  cases e
  cases h
  rfl

theorem pullbackNormalizedDomain_self {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i) :
    pullbackNormalizedDomain d e g hg e = d := by
  apply domain_eq_of_angles
  exact funext (anchoredAngle_at_reference d e g hg)

/-- The pulled-back domains vary continuously in their actual angle topology. -/
theorem continuous_pullbackNormalizedDomain {n : ℕ} (d : Domain n) (e : NormalizedDomain n)
    (g : DiscAutomorphism) (hg : ∀ i, g.toFun (e.val.puncture i) = d.puncture i) :
    Continuous (pullbackNormalizedDomain d e g hg) := by
  apply continuous_induced_rng.mpr
  have ha : Continuous (fun p : NormalizedDomain n ↦ p.val.angle) :=
    (show Continuous (fun p : Domain n ↦ p.angle) from continuous_induced_dom).comp
      continuous_subtype_val
  exact continuous_pi fun i ↦ (anchoredAngle_continuous g (d.angle 0)).comp
    ((continuous_apply i).comp ha)

private theorem stableArity (k : ℕ) : 2 ≤ k + 2 := by omega

private def representativeDomain {k : ℕ} (d : Domain (k + 2))
    (p : NormalizedDomain (k + 2)) : Domain (k + 2) :=
  pullbackNormalizedDomain d (stableNormalizedDomain (stableArity k) d)
    (stableNormalizer (stableArity k) d).symm
    (stableNormalizer_inv_puncture (stableArity k) d) p

private theorem representativeDomain_self {k : ℕ} (d : Domain (k + 2)) :
    representativeDomain d (stableNormalizedDomain (stableArity k) d) = d :=
  pullbackNormalizedDomain_self d (stableNormalizedDomain (stableArity k) d)
    (stableNormalizer (stableArity k) d).symm
    (stableNormalizer_inv_puncture (stableArity k) d)

private theorem continuous_representativeDomain {k : ℕ} (d : Domain (k + 2)) :
    Continuous (representativeDomain d) :=
  continuous_pullbackNormalizedDomain d (stableNormalizedDomain (stableArity k) d)
    (stableNormalizer (stableArity k) d).symm
    (stableNormalizer_inv_puncture (stableArity k) d)

/-- The zero-edge patch written in the coordinates of an arbitrary limiting representative.
Both the parent and component domains vary, with a fixed marked conformal embedding. -/
def normalizedRepresentativeSewingPatch {O : Type} {k : ℕ} (X Y : Fin (k + 3) → O)
    (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ)) :
    SewingPatch O 0 k (k + 2) (k + 2) where
  parentLabels := X
  componentLabels := Y
  parentDomain p := (normalizedInteriorChart k p).val
  componentDomain p := representativeDomain d (normalizedInteriorChart k p)
  region := {w | w.2 ∈ (representativeDomain d (normalizedInteriorChart k w.1)).surface}
  thin := thin
  embed _ := (stableNormalizer (stableArity k) d).toFun

theorem normalizedRepresentativeSewingPatch_embed_puncture {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ))
    (p : SewingParameters 0 k) (i : Fin (k + 3)) :
    let C := normalizedRepresentativeSewingPatch X Y d thin
    C.embed p ((C.componentDomain p).puncture i) = (C.parentDomain p).puncture i := by
  let f := stableNormalizer (stableArity k) d
  let e := stableNormalizedDomain (stableArity k) d
  let h := stableNormalizer_inv_puncture (stableArity k) d
  exact f.symm.inv_puncture (pullbackNormalizedDomain_puncture d e f.symm h
    (normalizedInteriorChart k p)) i

/-- The fixed embedding carries each open component side onto the matching parent side. -/
theorem normalizedRepresentativeSewingPatch_embed_image_side {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ))
    (p : SewingParameters 0 k) (i : Fin (k + 3)) :
    let C := normalizedRepresentativeSewingPatch X Y d thin
    C.embed p '' (C.componentDomain p).side i = (C.parentDomain p).side i := by
  let f := stableNormalizer (stableArity k) d
  let e := stableNormalizedDomain (stableArity k) d
  let h := stableNormalizer_inv_puncture (stableArity k) d
  let q := normalizedInteriorChart k p
  change f.toFun '' (pullbackNormalizedDomain d e f.symm h q).side i = q.val.side i
  rw [← pullbackNormalizedDomain_image_side d e f.symm h q i]
  exact f.inverse.2.image_image' (fun _ hz ↦ (q.val.side_subset_surface i hz).1)

/-- On each parameter fibre the patch is the marked surface homeomorphism of its gauge. -/
def normalizedRepresentativeSewingPatch_surfaceHomeomorph {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ))
    (p : SewingParameters 0 k) :
    let C := normalizedRepresentativeSewingPatch X Y d thin
    (C.componentDomain p).surface ≃ₜ (C.parentDomain p).surface :=
  (stableNormalizer (stableArity k) d).surfaceHomeomorph
    (normalizedRepresentativeSewingPatch_embed_puncture X Y d thin p)

/-- The patch has the genuine positive source and the prescribed parent domains. -/
theorem normalizedRepresentativeSewingPatch_coordinates {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (d : Domain (k + 2)) (thin : Set (SewingParameters 0 k × ℂ)) :
    0 + k = (k + 2) - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 0 k) (NormalizedDomain (k + 2)),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧
          (normalizedRepresentativeSewingPatch X Y d thin).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (normalizedRepresentativeSewingPatch X Y d thin).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  refine ⟨by simp, normalizedInteriorChart k, normalizedInteriorChart_source k, ?_, ?_⟩
  · intro p _
    exact ⟨fun i ↦ Fin.elim0 i, rfl⟩
  · intro p _ _ _
    apply subset_closure
    rw [normalizedInteriorChart_source]
    exact fun i ↦ Fin.elim0 i

private theorem continuous_domain_puncture {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun d : Domain n ↦ d.puncture i) :=
  Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    ((continuous_apply i).comp continuous_induced_dom)).mul continuous_const)

/-- Same-arity limits of normalized parents are recovered on the zero-edge
patch of the given component representative, with compact relative-jet convergence. -/
theorem normalizedRepresentativeSewingPatch_recovers {O : Type} {k : ℕ}
    (X Y : Fin (k + 3) → O) (ds : ℕ → Domain (k + 2)) (d : Domain (k + 2))
    (φ : ℕ → DiscAutomorphism) (π : Fin (k + 3) → Fin (k + 3))
    (thin : Set (SewingParameters 0 k × ℂ))
    (hφ : V4.ComponentLimit X Y ds d φ π)
    (hds : ∀ j, ds j ∈ NormalizedDomain (k + 2)) :
    ∃ (params : ℕ → SewingParameters 0 k) (ψ : ℕ → DiscAutomorphism),
      let C := normalizedRepresentativeSewingPatch X Y d thin
      C.parentLabels = X ∧ C.componentLabels = Y ∧
      (∀ᶠ j in atTop, SewingPositive (params j) ∧ C.parentDomain (params j) = ds j) ∧
      Tendsto (fun j ↦ C.componentDomain (params j)) atTop (𝓝 d) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
        (∀ᶠ j in atTop, ∀ z ∈ K,
          (params j, z) ∈ C.region ∧ C.embed (params j) z = (ψ j).toFun z) ∧
        ∀ r : ℕ, TendstoUniformlyOn
          (fun j ↦ iteratedFDerivWithin ℝ r ((φ j).invFun ∘ (ψ j).toFun) d.surface)
          (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K := by
  have hπ := componentLimit_same_arity_cluster_eq_id (n := k + 1) X Y ds d φ π hφ
  have hnorm : Tendsto (fun j ↦ (⟨ds j, hds j⟩ : NormalizedDomain (k + 2))) atTop
      (𝓝 (stableNormalizedDomain (stableArity k) d)) :=
    tendsto_subtype_rng.2 (normalizedParents_tendsto_of_componentLimit_same_arity
      (n := k + 1) (by omega) X Y ds d φ π hφ hds)
  let e := normalizedInteriorChart k
  let ds' (j : ℕ) : NormalizedDomain (k + 2) := ⟨ds j, hds j⟩
  let params (j : ℕ) := e.symm (ds' j)
  let f := stableNormalizer (stableArity k) d
  let C := normalizedRepresentativeSewingPatch X Y d thin
  have hparams (j : ℕ) : e (params j) = ds' j :=
    e.right_inv (by simp [e, normalizedInteriorChart_target])
  have hparent (j : ℕ) : C.parentDomain (params j) = ds j :=
    congrArg Subtype.val (hparams j)
  have hcomponent (j : ℕ) : C.componentDomain (params j) = representativeDomain d (ds' j) := by
    change representativeDomain d (e (params j)) = _
    rw [hparams]
  have hlim : Tendsto (fun j ↦ C.componentDomain (params j)) atTop (𝓝 d) := by
    have h := ((continuous_representativeDomain d).tendsto _).comp hnorm
    simpa only [representativeDomain_self] using h.congr (fun j ↦ (hcomponent j).symm)
  have hpunct (i : Fin (k + 3)) :
      Tendsto (fun j ↦ (C.componentDomain (params j)).puncture i) atTop (𝓝 (d.puncture i)) :=
    ((continuous_domain_puncture i).tendsto d).comp hlim
  refine ⟨params, fun _ ↦ f, rfl, rfl,
    Eventually.of_forall (fun j ↦ ⟨fun i ↦ Fin.elim0 i, hparent j⟩), hlim, ?_⟩
  intro K hK hKS
  have hav (i : Fin (k + 3)) : ∀ᶠ j in atTop, (C.componentDomain (params j)).puncture i ∉ K :=
    (hpunct i).eventually (hK.isClosed.isOpen_compl.mem_nhds fun hi ↦ (hKS hi).2 ⟨i, rfl⟩)
  refine ⟨(eventually_all.2 hav).mono ?_, ?_⟩
  · intro j hj z hz
    refine ⟨⟨(hKS hz).1, ?_⟩, rfl⟩
    rintro ⟨i, hi⟩
    exact hj i (hi.symm ▸ hz)
  intro r
  let idx (i : Fin 3) : Fin (k + 3) := ⟨i.val, i.isLt.trans_le (by omega)⟩
  have hidx : Injective idx := fun _ _ h ↦ Fin.ext (congrArg (fun j : Fin (k + 3) ↦ j.val) h)
  let F (j : ℕ) := f.trans (φ j).symm
  let x (j : ℕ) (i : Fin 3) := (C.componentDomain (params j)).puncture (idx i)
  let y (j : ℕ) (i : Fin 3) := (φ j).invFun ((ds j).puncture (idx i))
  let p (i : Fin 3) := d.puncture (idx i)
  have hy (i : Fin 3) : Tendsto (fun j ↦ y j i) atTop (𝓝 (p i)) := by
    simpa only [y, p, hπ, id_eq] using hφ.2.2.1 (idx i)
  have hmatch (j : ℕ) (i : Fin 3) : (F j).toFun (x j i) = y j i := by
    change (φ j).invFun (C.embed (params j) ((C.componentDomain (params j)).puncture (idx i))) = _
    rw [normalizedRepresentativeSewingPatch_embed_puncture X Y d thin, hparent]
  exact V4.discAutomorphism_tendsto_jets_of_three_matches (S := d.surface) F x y p
    ((V4.polygonDomain_puncture_injective d).comp hidx) (fun i ↦ hpunct (idx i)) hy
    (fun j i ↦ sphere_subset_closedBall ((C.componentDomain (params j)).puncture_mem_discBoundary
      (idx i))) hmatch (fun _ hz ↦ hz.1) d.uniqueDiffOn_surface hK hKS r

end JainFirst.NativeInterface.V2
