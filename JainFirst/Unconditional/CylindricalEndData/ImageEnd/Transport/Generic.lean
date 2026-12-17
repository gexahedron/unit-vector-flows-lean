module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.ChartTransport
public import JainFirst.Pairwise.HamiltonianImageStripMaps
import all JainFirst.Pairwise.HamiltonianImageStripData
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Regularity in the final frame and in the original frame, both directions (agent `ift`, package FT, generic)

Plan: `research/agents/cyl_end_data/image_end/survey/PLAN.md` (§4 row FT and §6 "FT is generic and is needed in the
opposite direction by `diagonal-split-transfer`"). Nothing here mentions the image ends. For an arbitrary strip datum
`A` on a compact boundaryless manifold with a symplectic form, its exact final-frame transport
`chordFinalFrameData A` (`HamiltonianImageStripData.lean`), arbitrary branes `lower`, `upper` of the original pair and
branes `lower'`, `upper'` of the final-frame pair whose tangents correspond under the flow derivative (the lower brane
is moved by the time-one flow, the upper brane is unchanged; the corollaries `…_moved` take literally
`movedBrane lower (chordFlow A 0 1)` and `upper`):

* `actualStripStateRegular_of_finalFrame`: a realized regular chart of the final-frame strip `v` with
  `v.map = chordToFinalMap A u.map` gives a realized regular chart of the original strip `u`
  (maps `chordFromFinalMap A ∘ c.map`, frames composed with the inverse flow derivative, same section map);
* `actualStripStateRegular_finalFrame_of_original`: the converse (maps `chordToFinalMap A ∘ c.map`).

The only analytic hypothesis is a two-sided bound `K` on the flow derivative `chordFinalFrameTransport A _ z t`,
`t ∈ [0, 1]`, in the model norms (`ChordFrameNormBound`); on the round sphere product with a height Hamiltonian it holds
with `K = 1` (the flow is a product of rotations). The residual identities are the covariance of the Floer equation
(`chordFromFinalMap_derivatives`), re-proved here pointwise for every smooth compactified map.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## Branes moved by a map -/

section Branes

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Brane tangency read through the parametrization: a preimage point and a tangent vector of the source. -/
theorem braneData_tangentAt_iff_exists (b : BraneData I M) (z : M) (v : TangentSpace I z) :
    b.TangentAt z v ↔
      ∃ y : b.carrier, b.embedding y = z ∧
        ∃ a : TangentSpace b.model y, (mfderiv b.model I b.embedding y a : E) = v := by
  constructor
  · rintro ⟨y, hy, hv⟩
    obtain ⟨c, ⟨a, rfl⟩, hc⟩ := Submodule.mem_map.1 hv
    exact ⟨y, hy, a, hc⟩
  · rintro ⟨y, hy, a, ha⟩
    exact ⟨y, hy, Submodule.mem_map.2 ⟨_, ⟨a, rfl⟩, ha⟩⟩

/-- Tangent images of a composite `g ∘ f` at a point of `g`'s image correspond to tangent images of `f` under the
injective differential of an injective `g`. -/
theorem exists_mfderiv_comp_iff {F G N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
    (f : N → M) (hf : ∀ y, MDifferentiableAt J I f y) (g : M → M) (hg : Injective g)
    (hgd : ∀ p, MDifferentiableAt I I g p) (hDg : ∀ p, Injective (mfderiv I I g p))
    {z p : M} {v w : E} (hp : g p = z) (hw : (mfderiv I I g p w : E) = v) :
    (∃ y : N, (g ∘ f) y = z ∧ ∃ a : TangentSpace J y, (mfderiv J I (g ∘ f) y a : E) = v) ↔
      (∃ y : N, f y = p ∧ ∃ a : TangentSpace J y, (mfderiv J I f y a : E) = w) := by
  constructor
  · rintro ⟨y, hy, a, ha⟩
    have hfy : f y = p := hg (hy.trans hp.symm)
    refine ⟨y, hfy, a, ?_⟩
    subst hfy
    have hc := DFunLike.congr_fun (mfderiv_comp y (hgd (f y)) (hf y)) a
    exact hDg (f y) ((hc.symm.trans ha).trans hw.symm)
  · rintro ⟨y, hy, a, ha⟩
    subst hy
    refine ⟨y, hp, a, ?_⟩
    have hc := DFunLike.congr_fun (mfderiv_comp y (hgd (f y)) (hf y)) a
    exact hc.trans ((congrArg (mfderiv I I g (f y)) ha).trans hw)

/-- The brane `b` moved by a map `g`: the same model and carrier, the embedding `g ∘ b.embedding`. -/
def movedBrane (b : BraneData I M) (g : M → M) : BraneData I M :=
  { b with embedding := g ∘ b.embedding }

theorem movedBrane_embedding (b : BraneData I M) (g : M → M) :
    (movedBrane b g).embedding = g ∘ b.embedding := rfl

theorem movedBrane_support (b : BraneData I M) (g : M → M) :
    (movedBrane b g).support = g '' b.support := by
  change range (g ∘ b.embedding) = g '' range b.embedding
  rw [range_comp]

/-- **Tangents of a moved brane.** For an injective differentiable `g` with injective differentials, the moved
brane is tangent to `v = dg_p w` at `z = g p` exactly when `b` is tangent to `w` at `p`. -/
theorem movedBrane_tangentAt_iff (b : BraneData I M)
    (hb : ∀ y, MDifferentiableAt b.model I b.embedding y) (g : M → M) (hg : Injective g)
    (hgd : ∀ p, MDifferentiableAt I I g p) (hDg : ∀ p, Injective (mfderiv I I g p))
    {z p : M} {v w : E} (hp : g p = z) (hw : (mfderiv I I g p w : E) = v) :
    (movedBrane b g).TangentAt z v ↔ b.TangentAt p w :=
  (braneData_tangentAt_iff_exists (movedBrane b g) z v).trans
    ((exists_mfderiv_comp_iff b.embedding hb g hg hgd hDg hp hw).trans
      (braneData_tangentAt_iff_exists b p w).symm)

end Branes

/-! ## The final-frame transport -/

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

section Flow

variable (A : StripData form) (hform : form.IsNondegenerate)

include hform

/-- The time maps of the chord flow are injective. -/
theorem chordFlow_injective (s t : ℝ) : Injective (chordFlow A s t) := fun p q h ↦ by
  have hp := chordFlow_trans A hform s t s p
  have hq := chordFlow_trans A hform s t s q
  rw [chordFlow_self] at hp hq
  rw [← hp, ← hq, h]

/-- The flow from time `1` is jointly smooth in the final time and the point. -/
theorem contMDiff_chordFlow_fromOne :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry fun t : ℝ ↦ chordFlow A 1 t) :=
  (chordFlow_contMDiff A hform).comp
    (((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)

/-- The flow to time `1` is jointly smooth in the initial time and the point. -/
theorem contMDiff_chordFlow_toOne :
    ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry fun t : ℝ ↦ chordFlow A t 1) :=
  (chordFlow_contMDiff A hform).comp
    ((contMDiff_fst.prodMk (contMDiff_const (c := (1 : ℝ)))).prodMk contMDiff_snd)

theorem mdifferentiableAt_chordFlow (s t : ℝ) (p : M) : MDifferentiableAt I I (chordFlow A s t) p :=
  (((chordFlow_contMDiff A hform).comp
    ((contMDiff_const (c := (s, t))).prodMk contMDiff_id)) p).mdifferentiableAt (by simp)

/-- On the closed strip, the final-frame map of a compactified strip flows each time slice to time one. -/
theorem stripMap_chordToFinalMap (u : C(Square, M)) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    stripMap (chordToFinalMap A hform u) z = chordFlow A z.2 1 (stripMap u z) := by
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (show chordParameter z.2 = ⟨z.2, hz⟩ from projIcc_of_mem zero_le_one hz)
  change chordFlow A (chordParameter z.2 : ℝ) 1 (stripMap u z) = _
  rw [ht]

/-- The flow derivative from time one is the identity at time one. -/
theorem chordFinalFrameTransport_one (z : M) (v : TangentSpace I z) :
    (chordFinalFrameTransport A hform z 1 v : E) = v := by
  rw [chordFinalFrameTransport_apply]
  have h : chordFlow A 1 1 = id := funext (chordFlow_self A 1)
  rw [h, mfderiv_id]
  rfl

/-- The flow derivative from time `t` to time one, as a linear equivalence (the inverse of
`chordFinalFrameTransport` at the flowed point). -/
def chordToFinalTransport (t : ℝ) (z : M) :
    TangentSpace I z ≃L[ℝ] TangentSpace I (chordFlow A t 1 z) :=
  (chordFinalFrameTransport A hform (chordFlow A t 1 z) t).symm

theorem chordToFinalTransport_apply (t : ℝ) (z : M) (v : TangentSpace I z) :
    chordToFinalTransport A hform t z v = mfderiv I I (chordFlow A t 1) z v :=
  (chordFinalFrameTransport_symm_apply A hform (chordFlow A t 1 z) t v).trans
    (mfderiv_apply_congr_point (I := I) (chordFlow A t 1)
      ((chordFlow_trans A hform t 1 t z).trans (chordFlow_self A t z)) v)

theorem chordToFinalTransport_one (z : M) (v : TangentSpace I z) :
    (chordToFinalTransport A hform 1 z v : E) = v := by
  let T := chordFinalFrameTransport A hform (chordFlow A 1 1 z) 1
  have h := chordFinalFrameTransport_one A hform (chordFlow A 1 1 z) (T.symm v)
  exact h.symm.trans (T.apply_symm_apply v)

/-- The differentials of the time maps are injective. -/
theorem injective_mfderiv_chordFlow_toOne (t : ℝ) (p : M) : Injective (mfderiv I I (chordFlow A t 1) p) :=
  fun a b h ↦ (chordToFinalTransport A hform t p).injective
    ((chordToFinalTransport_apply A hform t p a).trans (h.trans (chordToFinalTransport_apply A hform t p b).symm))

end Flow

section Residual

variable [I.Boundaryless] (A : StripData form) (hω : form.IsSymplectic)

/-- **Covariance of the residual (final frame → original frame).** For every compactified map `v` smooth on the
closed strip, at every interior point the residual of `chordFromFinalMap A v` in `A` is the flow derivative of the
residual of `v` in `chordFinalFrameData A` (pointwise form of `chordFromFinalMap_residual_eq_zero_iff`). -/
theorem chordFromFinalMap_stripResidual (v : C(Square, M))
    (hv : ContMDiffOn S I ∞ (stripMap v) closedStrip) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (stripResidual A (chordFromFinalMap A hω.isNondegenerate v) z : E) =
      chordFinalFrameTransport A hω.isNondegenerate (stripMap v z) z.2
        (stripResidual (chordFinalFrameData A hω) v z) := by
  let e : E ≃L[ℝ] E := chordFinalFrameTransport A hω.isNondegenerate (stripMap v z) z.2
  obtain ⟨hs, ht⟩ := chordFromFinalMap_derivatives A hω.isNondegenerate v hv hz
  have hp := stripMap_chordFromFinalMap A hω.isNondegenerate v (Ioo_subset_Icc_self hz)
  unfold stripResidual
  rw [chordFinalFrameData_timeDerivative, map_add]
  change _ = _ + e (e.symm (A.complexStructure.tangentEndomorphism
    (z.2, chordFlow A 1 z.2 (stripMap v z)) (e (mfderiv S I (stripMap v) z (0, 1)))))
  rw [e.apply_symm_apply]
  have he : (stripMap (chordFromFinalMap A hω.isNondegenerate v) z,
      (mfderiv S I (stripMap (chordFromFinalMap A hω.isNondegenerate v)) z (1, 0) : E),
      (stripTimeDerivative A (chordFromFinalMap A hω.isNondegenerate v) z : E)) =
      (chordFlow A 1 z.2 (stripMap v z), e (mfderiv S I (stripMap v) z (1, 0)),
        e (mfderiv S I (stripMap v) z (0, 1))) :=
    Prod.ext hp (Prod.ext hs ht)
  exact congrArg (fun q : M × E × E ↦ Add.add (α := E) q.2.1
    (A.complexStructure.tangentEndomorphism (z.2, q.1) q.2.2)) he

/-- **Covariance of the residual (original frame → final frame).** -/
theorem chordToFinalMap_stripResidual (u : C(Square, M))
    (hu : ContMDiffOn S I ∞ (stripMap u) closedStrip) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (stripResidual (chordFinalFrameData A hω) (chordToFinalMap A hω.isNondegenerate u) z : E) =
      chordToFinalTransport A hω.isNondegenerate z.2 (stripMap u z) (stripResidual A u z) := by
  let m := chordToFinalMap A hω.isNondegenerate u
  let T := chordFinalFrameTransport A hω.isNondegenerate (stripMap m z) z.2
  have hm := chordToFinalMap_smooth A hω.isNondegenerate u hu
  have h := chordFromFinalMap_stripResidual A hω m hm hz
  have h' : (show E from stripResidual A u z) = T (stripResidual (chordFinalFrameData A hω) m z) :=
    (congrArg (fun m' ↦ show E from stripResidual A m' z)
      (chordFromFinalMap_toFinal A hω.isNondegenerate u)).symm.trans h
  have hpt : chordFlow A 1 z.2 (stripMap m z) = stripMap u z := by
    rw [stripMap_chordToFinalMap A hω.isNondegenerate u (Ioo_subset_Icc_self hz),
      chordFlow_trans A hω.isNondegenerate, chordFlow_self]
  calc (show E from stripResidual (chordFinalFrameData A hω) m z)
      = T.symm (T (stripResidual (chordFinalFrameData A hω) m z)) := (T.symm_apply_apply _).symm
    _ = T.symm (stripResidual A u z) := congrArg T.symm h'.symm
    _ = mfderiv I I (chordFlow A z.2 1) (chordFlow A 1 z.2 (stripMap m z)) (stripResidual A u z) :=
      chordFinalFrameTransport_symm_apply A hω.isNondegenerate (stripMap m z) z.2 _
    _ = mfderiv I I (chordFlow A z.2 1) (stripMap u z) (stripResidual A u z) :=
      mfderiv_apply_congr_point (I := I) (chordFlow A z.2 1) hpt _
    _ = _ := (chordToFinalTransport_apply A hω.isNondegenerate z.2 (stripMap u z) _).symm

/-- **The norm hypothesis.** A two-sided bound `K` on the flow derivatives from time one, `t ∈ [0, 1]`, in the model
norms of the tangent spaces. -/
def ChordFrameNormBound (K : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ (z : M) (v : TangentSpace I z),
    ‖tangentSpaceCastModel I (chordFlow A 1 t z) (chordFinalFrameTransport A hω.isNondegenerate z t v)‖ ≤
        K * ‖tangentSpaceCastModel I z v‖ ∧
      ‖tangentSpaceCastModel I z v‖ ≤
        K * ‖tangentSpaceCastModel I (chordFlow A 1 t z) (chordFinalFrameTransport A hω.isNondegenerate z t v)‖

/-- The same bound for the inverse transports `chordToFinalTransport`. -/
theorem chordToFinalTransport_normBound {K : ℝ} (hK : ChordFrameNormBound A hω K) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ (z : M) (v : TangentSpace I z),
      ‖tangentSpaceCastModel I (chordFlow A t 1 z) (chordToFinalTransport A hω.isNondegenerate t z v)‖ ≤
          K * ‖tangentSpaceCastModel I z v‖ ∧
        ‖tangentSpaceCastModel I z v‖ ≤
          K * ‖tangentSpaceCastModel I (chordFlow A t 1 z) (chordToFinalTransport A hω.isNondegenerate t z v)‖ := by
  intro t ht z v
  let x := chordFlow A t 1 z
  let T := chordFinalFrameTransport A hω.isNondegenerate x t
  obtain ⟨h₁, h₂⟩ := hK t ht x (T.symm v)
  have hv : (show E from T (T.symm v)) = v := T.apply_symm_apply v
  have n₁ : ‖tangentSpaceCastModel I (chordFlow A 1 t x)
      (chordFinalFrameTransport A hω.isNondegenerate x t (T.symm v))‖ = ‖tangentSpaceCastModel I z v‖ :=
    congrArg norm hv
  constructor
  · calc ‖tangentSpaceCastModel I (chordFlow A t 1 z) (chordToFinalTransport A hω.isNondegenerate t z v)‖
        = ‖tangentSpaceCastModel I x (T.symm v)‖ := rfl
      _ ≤ K * ‖tangentSpaceCastModel I (chordFlow A 1 t x)
          (chordFinalFrameTransport A hω.isNondegenerate x t (T.symm v))‖ := h₂
      _ = K * ‖tangentSpaceCastModel I z v‖ := congrArg (fun r ↦ K * r) n₁
  · calc ‖tangentSpaceCastModel I z v‖
        = ‖tangentSpaceCastModel I (chordFlow A 1 t x)
          (chordFinalFrameTransport A hω.isNondegenerate x t (T.symm v))‖ := n₁.symm
      _ ≤ K * ‖tangentSpaceCastModel I x (T.symm v)‖ := h₁
      _ = K * ‖tangentSpaceCastModel I (chordFlow A t 1 z)
          (chordToFinalTransport A hω.isNondegenerate t z v)‖ := rfl

/-! ## Both directions -/

variable {L₀ L₁ L₀' L₁' : Set M} {x y : HamiltonianChord A L₀ L₁}
  {x' y' : HamiltonianChord (chordFinalFrameData A hω) L₀' L₁'} {δ : ℝ}

/-- **Final frame → original frame.** Let `lower`, `upper` be branes of the original pair (supports `L₀`, `L₁`) and
`lower'`, `upper'` branes of the final-frame pair whose tangents correspond: at the lower side through the flow
derivative from time one to time zero, at the upper side identically. If the final-frame strip `v` with
`v.map = chordToFinalMap A u.map` is regular in a realized chart, so is the original strip `u` (chart maps
`chordFromFinalMap A ∘ c.map`, frames composed with the inverse flow derivative, the same section map and core point). -/
theorem actualStripStateRegular_of_finalFrame (lower upper lower' upper' : BraneData I M)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hlow : ∀ (z : M) (v : TangentSpace I z), lower'.TangentAt z v ↔
      lower.TangentAt (chordFlow A 1 0 z) (chordFinalFrameTransport A hω.isNondegenerate z 0 v))
    (hup : ∀ (z : M) (v : TangentSpace I z), upper'.TangentAt z v ↔ upper.TangentAt z v)
    (hK : ∃ K, 0 < K ∧ ChordFrameNormBound A hω K)
    (u : Strip A x y) (v : Strip (chordFinalFrameData A hω) x' y')
    (hv : v.map = chordToFinalMap A hω.isNondegenerate u.map)
    (hreg : ActualStripStateRegular lower' upper' δ v) :
    ActualStripStateRegular lower upper δ u := by
  obtain ⟨K, hK, hnorm⟩ := hK
  refine actualStripStateRegular_of_transport (fun t ↦ chordFlow A 1 t)
    (fun t z ↦ chordFinalFrameTransport A hω.isNondegenerate z t) (chordFromFinalMap A hω.isNondegenerate)
    lower upper lower' upper' (contMDiff_chordFlow_fromOne A hω.isNondegenerate)
    (fun t ↦ chordFlow_injective A hω.isNondegenerate 1 t)
    (fun t z v ↦ chordFinalFrameTransport_apply A hω.isNondegenerate z t v)
    (fun m w hw ↦ stripMap_chordFromFinalMap A hω.isNondegenerate m hw)
    (fun m hm w hw ↦ chordFromFinalMap_stripResidual A hω m hm hw) hlow
    (fun z w ↦ (hup z w).trans (braneData_tangentAt_congr upper (chordFlow_self A 1 z).symm
      (chordFinalFrameTransport_one A hω.isNondegenerate z w).symm))
    hK hnorm hL₀ hL₁ u v ?_ hreg
  rw [hv, chordFromFinalMap_toFinal]

/-- **Original frame → final frame** (the converse; needed by the diagonal split transfer). Same tangent hypotheses;
the supports are those of the final-frame branes. -/
theorem actualStripStateRegular_finalFrame_of_original (lower upper lower' upper' : BraneData I M)
    (hL₀' : lower'.support = L₀') (hL₁' : upper'.support = L₁')
    (hlow : ∀ (z : M) (v : TangentSpace I z), lower'.TangentAt z v ↔
      lower.TangentAt (chordFlow A 1 0 z) (chordFinalFrameTransport A hω.isNondegenerate z 0 v))
    (hup : ∀ (z : M) (v : TangentSpace I z), upper'.TangentAt z v ↔ upper.TangentAt z v)
    (hK : ∃ K, 0 < K ∧ ChordFrameNormBound A hω K)
    (u : Strip A x y) (v : Strip (chordFinalFrameData A hω) x' y')
    (hv : v.map = chordToFinalMap A hω.isNondegenerate u.map)
    (hreg : ActualStripStateRegular lower upper δ u) :
    ActualStripStateRegular lower' upper' δ v := by
  obtain ⟨K, hK, hnorm⟩ := hK
  have hlow' (z : M) (w : TangentSpace I z) : lower.TangentAt z w ↔
      lower'.TangentAt (chordFlow A 0 1 z) (chordToFinalTransport A hω.isNondegenerate 0 z w) := by
    let T := chordFinalFrameTransport A hω.isNondegenerate (chordFlow A 0 1 z) 0
    refine ((hlow _ _).trans (braneData_tangentAt_congr lower ?_ ?_)).symm
    · exact (chordFlow_trans A hω.isNondegenerate 0 1 0 z).trans (chordFlow_self A 0 z)
    · exact T.apply_symm_apply w
  have hup' (z : M) (w : TangentSpace I z) : upper.TangentAt z w ↔
      upper'.TangentAt (chordFlow A 1 1 z) (chordToFinalTransport A hω.isNondegenerate 1 z w) :=
    (braneData_tangentAt_congr upper (chordFlow_self A 1 z).symm
      (chordToFinalTransport_one A hω.isNondegenerate z w).symm).trans (hup _ _).symm
  exact actualStripStateRegular_of_transport (fun t ↦ chordFlow A t 1)
    (fun t z ↦ chordToFinalTransport A hω.isNondegenerate t z) (chordToFinalMap A hω.isNondegenerate)
    lower' upper' lower upper (contMDiff_chordFlow_toOne A hω.isNondegenerate)
    (fun t ↦ chordFlow_injective A hω.isNondegenerate t 1)
    (fun t z w ↦ chordToFinalTransport_apply A hω.isNondegenerate t z w)
    (fun m w hw ↦ stripMap_chordToFinalMap A hω.isNondegenerate m hw)
    (fun m hm w hw ↦ chordToFinalMap_stripResidual A hω m hm hw) hlow' hup'
    hK (chordToFinalTransport_normBound A hω hnorm) hL₀' hL₁' v u hv.symm hreg

/-! ## The moved-brane corollaries -/

/-- The lower tangent correspondence of the brane moved by the time-one flow. -/
theorem movedBrane_chordFlow_tangentAt_iff (lower : BraneData I M)
    (hb : ∀ y, MDifferentiableAt lower.model I lower.embedding y) (z : M) (v : TangentSpace I z) :
    (movedBrane lower (chordFlow A 0 1)).TangentAt z v ↔
      lower.TangentAt (chordFlow A 1 0 z) (chordFinalFrameTransport A hω.isNondegenerate z 0 v) := by
  apply movedBrane_tangentAt_iff lower hb (chordFlow A 0 1) (chordFlow_injective A hω.isNondegenerate 0 1)
    (mdifferentiableAt_chordFlow A hω.isNondegenerate 0 1)
    (injective_mfderiv_chordFlow_toOne A hω.isNondegenerate 0)
  · exact (chordFlow_trans A hω.isNondegenerate 1 0 1 z).trans (chordFlow_self A 1 z)
  · exact ((chordFinalFrameTransport_symm_apply A hω.isNondegenerate z 0 _).symm).trans
      ((chordFinalFrameTransport A hω.isNondegenerate z 0).symm_apply_apply v)

/-- **Final frame → original frame, moved branes.** For arbitrary branes `lower`, `upper` of the original pair (the
lower embedding differentiable), regularity of `v` with the moved lower brane `movedBrane lower (chordFlow A 0 1)`
and the same upper brane gives regularity of `u` with `lower`, `upper`. -/
theorem actualStripStateRegular_of_finalFrame_moved (lower upper : BraneData I M)
    (hb : ∀ y, MDifferentiableAt lower.model I lower.embedding y)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (hK : ∃ K, 0 < K ∧ ChordFrameNormBound A hω K)
    (u : Strip A x y) (v : Strip (chordFinalFrameData A hω) x' y')
    (hv : v.map = chordToFinalMap A hω.isNondegenerate u.map)
    (hreg : ActualStripStateRegular (movedBrane lower (chordFlow A 0 1)) upper δ v) :
    ActualStripStateRegular lower upper δ u :=
  actualStripStateRegular_of_finalFrame A hω lower upper (movedBrane lower (chordFlow A 0 1)) upper hL₀ hL₁
    (movedBrane_chordFlow_tangentAt_iff A hω lower hb) (fun _ _ ↦ Iff.rfl) hK u v hv hreg

/-- **Original frame → final frame, moved branes.** The converse of `actualStripStateRegular_of_finalFrame_moved`;
the final-frame supports are `chordFlow A 0 1 '' lower.support = L₀'` and `upper.support = L₁'`. -/
theorem actualStripStateRegular_finalFrame_of_original_moved (lower upper : BraneData I M)
    (hb : ∀ y, MDifferentiableAt lower.model I lower.embedding y)
    (hL₀' : chordFlow A 0 1 '' lower.support = L₀') (hL₁' : upper.support = L₁')
    (hK : ∃ K, 0 < K ∧ ChordFrameNormBound A hω K)
    (u : Strip A x y) (v : Strip (chordFinalFrameData A hω) x' y')
    (hv : v.map = chordToFinalMap A hω.isNondegenerate u.map)
    (hreg : ActualStripStateRegular lower upper δ u) :
    ActualStripStateRegular (movedBrane lower (chordFlow A 0 1)) upper δ v :=
  actualStripStateRegular_finalFrame_of_original A hω lower upper (movedBrane lower (chordFlow A 0 1)) upper
    ((movedBrane_support lower _).trans hL₀') hL₁' (movedBrane_chordFlow_tangentAt_iff A hω lower hb)
    (fun _ _ ↦ Iff.rfl) hK u v hv hreg

end Residual

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport
