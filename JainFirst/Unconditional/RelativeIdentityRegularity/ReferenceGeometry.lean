module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Reference geometry for the original certified identity chart

The supplied tube retains its coordinate map, radius, frame, full endpoint
paths and boundary supports. The regional trace proof follows the canonical
completed trace reader and smooth-core density.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

section SpatialTube

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- The inverse vertical frame is determined by the actual fibre map. -/
theorem spatialTube_eq_of_coordinates
    (S T : SpatialStripTube I (M := M) δ planes)
    (hvalue : S.value = T.value) (hradius : S.radius = T.radius)
    (htube : S.tube = T.tube) (hcompact : S.compactTube = T.compactTube) :
    S = T := by
  rcases S with ⟨sv, svs, sr, srp, st, sc, scc, scp, sts, sti, sf, sfs⟩
  rcases T with ⟨tv, tvs, tr, trp, tt, tc, tcc, tcp, tts, tti, tf, tfs⟩
  dsimp only at hvalue hradius htube hcompact
  subst tv
  subst tr
  subst tt
  subst tc
  have hf : sf = tf := by
    funext z v hv
    have hs : (sf z v hv).symm = (tf z v hv).symm := by
      apply ContinuousLinearEquiv.ext
      funext a
      exact (sfs z v hv a).trans (tfs z v hv a).symm
    simpa only [ContinuousLinearEquiv.symm_symm] using
      congrArg (fun e : E ≃L[ℝ] TangentSpace I (st (z,v)) ↦ e.symm) hs
  subst tf
  rfl

variable [FiniteDimensional ℝ E]

omit [IsManifold I ∞ M] in
/-- Every regional value has the original curved trace plane. This extends
the canonical smooth-core equality by continuity on the same region. -/
theorem spatialTube_value_mem_plane
    (S : SpatialStripTube I (M := M) δ planes) (hδ : 0 ≤ δ)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region) (side : Bool) (s : ℝ) :
    S.value b ⟨(s, if side then 1 else 0), by cases side <;> simp [Floer.closedStrip]⟩
      ∈ planes side s := by
  obtain ⟨read, hread, hTrace⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  have hEq : S.core ⊆ {b | S.value b = read b} := by
    intro c hc
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hc
    apply ZeroAtInftyContinuousMap.ext
    intro z
    exact (S.value_smooth ξ c hξ hjet z).trans (hread ξ c hξ hjet z).symm
  have hClosed : IsClosed {b | S.value b = read b} :=
    isClosed_eq S.value.continuous read.continuous
  have hbEq : S.value b = read b :=
    closure_minimal hEq hClosed (S.region_subset_closure_core hb)
  rw [hbEq]
  exact hTrace b side s

end SpatialTube

section ReferenceGauge

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))

/-- The zero reference gauge preserves the entire supplied tube record,
including its state reader, radius and inverse vertical frame. -/
theorem relativeMovingTube_eq_reference
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes) (T : ℝ) :
    relativeMovingTube W forward S T T = S := by
  apply spatialTube_eq_of_coordinates
  · rfl
  · rfl
  · funext p
    change sectionGaugeMotion W forward T T
      (stripParameter p.1.1, chordParameter p.1.2) (S.tube p) = S.tube p
    exact sectionGaugeMotion_reference W forward T _ _
  · funext p
    exact sectionGaugeMotion_reference W forward T p.1 (S.compactTube p)

end ReferenceGauge

section CertifiedGeometry

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} (Fr : CobordismFixedBoundaryAmbientFrame i u₀)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr.matrix)
  (h₀ : ∀ c, u₀ (c,chordStart) ∈ range j₀)
  (h₁ : ∀ c, u₀ (c,chordFinish) ∈ range j₁)
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr.frame h₀ h₁

variable (C : CobordismFixedBoundarySpatialSectionData (F := Fr) A T δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr.frame h₀ h₁))
  {R : ℝ} {O : Set W} (Q : CertifiedReferenceReadout (F := Fr) C R O)

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Restriction fixes both full endpoint paths, for every completed state. -/
theorem certifiedReference_ends (b : StripW1p δ planes 4) (t : ChordInterval) :
    SpatialStripTube.map (δ := δ) («planes» := planes) (CertifiedReferenceReadout.restrictedTube (F := Fr) (C := C) («planes» := planes) Q)
        b (chordStart,t) = u₀ (chordStart,t) ∧
      SpatialStripTube.map (δ := δ) («planes» := planes) (CertifiedReferenceReadout.restrictedTube (F := Fr) (C := C) («planes» := planes) Q)
        b (chordFinish,t) = u₀ (chordFinish,t) := by
  constructor
  · rw [Q.restrictedTube.map_at_start, Q.restrictedTube_compactTube, C.compactTube_eq]
    exact T.center_eq _
  · rw [Q.restrictedTube.map_at_finish, Q.restrictedTube_compactTube, C.compactTube_eq]
    exact T.center_eq _

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The same restricted original chart satisfies its exact lower and upper
supports on the whole coordinate region, not only on its smooth core. -/
theorem certifiedReference_sides (hδ : 0 ≤ δ)
    (b : StripW1p δ planes 4)
    (hb : b ∈ SpatialStripTube.region (δ := δ) («planes» := planes) (CertifiedReferenceReadout.restrictedTube (F := Fr) (C := C) («planes» := planes) Q)) (s : ℝ) :
    SpatialStripTube.map (δ := δ) («planes» := planes) (CertifiedReferenceReadout.restrictedTube (F := Fr) (C := C) («planes» := planes) Q)
        b (stripParameter s,chordStart) ∈ range j₀ ∧
      SpatialStripTube.map (δ := δ) («planes» := planes) (CertifiedReferenceReadout.restrictedTube (F := Fr) (C := C) («planes» := planes) Q)
        b (stripParameter s,chordFinish) ∈ range j₁ := by
  let S : SpatialStripTube I (M := M) δ planes := (CertifiedReferenceReadout.restrictedTube (F := Fr) (C := C) («planes» := planes) Q)
  have hTube (z : Point) (v : E) :
      S.tube (z,v) = T.tube ((stripParameter z.1,chordParameter z.2),v) := by
    rw [← S.compactTube_pullback, Q.restrictedTube_compactTube, C.compactTube_eq]
  have hc₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hc₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  let z₀ : ClosedStripDomain := ⟨(s,0), by simp [Floer.closedStrip]⟩
  let z₁ : ClosedStripDomain := ⟨(s,1), by simp [Floer.closedStrip]⟩
  have hv₀ := S.value_ball hb z₀
  have hv₁ := S.value_ball hb z₁
  have he₀ := S.stripMap_eq_tube hb z₀.property
  have he₁ := S.stripMap_eq_tube hb z₁.property
  rw [hTube] at he₀ he₁
  change S.map b (stripParameter s,chordParameter 0) =
    T.tube ((stripParameter s,chordParameter 0),S.value b z₀) at he₀
  change S.map b (stripParameter s,chordParameter 1) =
    T.tube ((stripParameter s,chordParameter 1),S.value b z₁) at he₁
  rw [hc₀] at he₀
  rw [hc₁] at he₁
  rw [he₀,he₁]
  have hm₀ := spatialTube_value_mem_plane S hδ b hb false s
  have hm₁ := spatialTube_value_mem_plane S hδ b hb true s
  simp only [cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ite_false, ite_true,
    Submodule.mem_comap] at hm₀ hm₁
  obtain ⟨a₀,ha₀⟩ := hm₀
  obtain ⟨a₁,ha₁⟩ := hm₁
  let x₀ := (h₀ (stripParameter s)).choose
  let x₁ := (h₁ (stripParameter s)).choose
  have hx₀ : j₀ x₀ = u₀ (stripParameter s,chordStart) := (h₀ _).choose_spec
  have hx₁ : j₁ x₁ = u₀ (stripParameter s,chordFinish) := (h₁ _).choose_spec
  refine ⟨T.lower_exact _ _ (ball_subset_ball Q.radius_le_compact hv₀) x₀ hx₀ ⟨a₀,?_⟩,
    T.upper_exact _ _ (ball_subset_ball Q.radius_le_compact hv₁) x₁ hx₁ ⟨a₁,?_⟩⟩
  · let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ,W) i x
    let a : E := Fr.frame (stripParameter s,chordStart) (S.value b z₀)
    have ha' : (mfderiv I₀ I j₀ x₀ a₀ : E) = a := ha₀
    calc
      _ = D (u₀ (stripParameter s,chordStart)) a := Fr.matrix_eq _ _
      _ = D (j₀ x₀) a := congrArg (fun x : M ↦ D x a) hx₀.symm
      _ = D (j₀ x₀) (mfderiv I₀ I j₀ x₀ a₀) := congrArg (D (j₀ x₀)) ha'.symm
      _ = _ := (mfderiv_comp_apply x₀ (i.contMDiff.mdifferentiableAt (by simp))
        (j₀.contMDiff.mdifferentiableAt (by simp)) a₀).symm
  · let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ,W) i x
    let a : E := Fr.frame (stripParameter s,chordFinish) (S.value b z₁)
    have ha' : (mfderiv I₁ I j₁ x₁ a₁ : E) = a := ha₁
    calc
      _ = D (u₀ (stripParameter s,chordFinish)) a := Fr.matrix_eq _ _
      _ = D (j₁ x₁) a := congrArg (fun x : M ↦ D x a) hx₁.symm
      _ = D (j₁ x₁) (mfderiv I₁ I j₁ x₁ a₁) := congrArg (D (j₁ x₁)) ha'.symm
      _ = _ := (mfderiv_comp_apply x₁ (i.contMDiff.mdifferentiableAt (by simp))
        (j₁.contMDiff.mdifferentiableAt (by simp)) a₁).symm

end CertifiedGeometry
end JainFirst.Unconditional.RelativeIdentityRegularity
