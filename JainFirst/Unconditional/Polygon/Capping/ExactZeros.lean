module

public import JainFirst.Unconditional.Polygon.Capping.SelectedLocalModel
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeRecovery
public import JainFirst.NativeInterface.PolygonClassicalJet
public import JainFirst.NativeInterface.PolygonValueTubeTransportResidual
public import JainFirst.NativeInterface.V2.HarmonicSourceInterior

/-!
# Exact zeros of the selected native local model on a value-controlled region

`SelectedLocalModel.exists_valueRadius`: there is `ρv > 0` such that every point `b` of the region
of the model with `‖T.read b.1‖ < ρv` whose transported tube map agrees on the transported surface
with a native polygon `w` of `D⋆ param` (any ends) is a zero of the literal section at `param`.

Proof: the inverse tube `GraphPolygonReferenceField.exists_tube_recovery` (radius `T.radius`), the
uniform continuity of the ambient tube formula `graphPolygonTransportAmbient` on the compact feature
range times a ball, and `T.tube_injective` show that the value field `T.valueAt b.1` is the smooth
function `Q (A.features ·, incl (w ∘ τ) - incl u)`; then `valueAt_rawJet_of_contDiffOn`, the
residual identity of the model and `w.equation` give the zero.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace JainFirst.Unconditional.Polygon.Capping

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem compactSpace_rotations : CompactSpace SO₃ := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
  exact ⟨by simpa only [image_univ, e.surjective.range_eq] using
    isCompact_univ.image e.continuous⟩

/-- **Uniform closeness of the ambient tube formula on a compact feature set.** -/
theorem exists_ambient_close {F R : Type} [NormedAddCommGroup F] [NormedAddCommGroup R]
    {P : Type} [MetricSpace P] (f : P × F → R) (hf : Continuous f)
    {K : Set P} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∀ q ∈ K, ∀ v : F, ‖v‖ < ε → ‖f (q, v) - f (q, 0)‖ < ρ := by
  let O : Set (P × F) := {p | ‖f p - f (p.1, 0)‖ < ρ}
  have hO : IsOpen O := isOpen_lt
    ((hf.sub (hf.comp (continuous_fst.prodMk continuous_const))).norm) continuous_const
  have hKO : K ×ˢ ({0} : Set F) ⊆ O := by
    rintro ⟨q, v⟩ ⟨-, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    simp only [O, mem_ofPred_eq, sub_self, norm_zero]
    exact hρ
  obtain ⟨ε, hε, hsub⟩ := (hK.prod isCompact_singleton).exists_thickening_subset_open hO hKO
  refine ⟨ε, hε, fun q hq v hv ↦ ?_⟩
  have hmem : (q, v) ∈ Metric.thickening ε (K ×ˢ ({0} : Set F)) := by
    rw [Metric.mem_thickening_iff]
    refine ⟨(q, 0), ⟨hq, mem_singleton _⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg v)]
    exact hv
  exact hsub hmem

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "incl" => sphereProductInclusion (Dart E)

namespace SelectedLocalModel

/-- **Exact zeros on a value-controlled region.** There is a value radius `ρv > 0` such that
every point `b` of the region with `‖T.read b.1‖ < ρv`, whose transported tube map agrees on the
transported surface with a native polygon of `D⋆ param` (any ends), is a zero of the literal
section at `param`. -/
theorem exists_valueRadius (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ ρv > (0 : ℝ), ∀ b ∈ M.region, ‖M.T.read b.1‖ < ρv → ∀ param : Λ,
      ∀ (e : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere))
        (w : Floer.Polygon ((selectedGeometry G φ param).polygonData n X ((Src).domain b.2))
          ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e),
        EqOn w.toFun (M.T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).domain b.2).surface →
        M.sectionMap (param, b) = 0 := by
  classical
  obtain ⟨ρ, Uf, Q, hρ, -, hRange, hQ, -, hRec⟩ :=
    GraphPolygonReferenceField.exists_tube_recovery G φ (FloerGeometry.sideLabels X) M.A
      M.T.radius_pos
  have := compactSpace_rotations
  have hK : IsCompact (range (graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E))) :=
    isCompact_range graphPolygonRotationParameters.continuous
  obtain ⟨ε, hε, hclose⟩ := exists_ambient_close
    (graphPolygonTransportAmbient G φ (FloerGeometry.sideLabels X) (u.toFun 0))
    (contDiff_graphPolygonTransportAmbient G φ (FloerGeometry.sideLabels X) (u.toFun 0)).continuous
    hK hρ
  refine ⟨ε, hε, ?_⟩
  intro b hb hread param e w hEq
  have hbT := M.region_subset hb
  have hp : b.2 ∈ (Src).transportParameters := hbT.2
  obtain ⟨hbij, hleft, -, -, hτs, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
  have hval : ∀ y ∈ d₀.val.surface,
      M.T.valueAt b.1 y = Q (M.A.features y,
        incl (w.toFun ((Src).discTransport b.2 y)) - incl (u.toFun y)) ∧
      (M.A.features y, incl (w.toFun ((Src).discTransport b.2 y)) - incl (u.toFun y)) ∈
        Uf ×ˢ ball 0 ρ := by
    intro y hy
    have hball := M.T.valueAt_ball hbT hy
    have hsmall : ‖M.T.valueAt b.1 y‖ < ε := by
      rw [M.T.valueAt_eq hy]
      exact ((M.T.read b.1).norm_coe_le_norm _).trans_lt hread
    have hmap : M.T.map b.1 y = w.toFun ((Src).discTransport b.2 y) := by
      have h1 := hEq (hbij.mapsTo hy)
      rw [h1, Function.comp_apply, hleft hy]
    have hT : M.T.map b.1 y = M.A.tube G φ (FloerGeometry.sideLabels X) (y, M.T.valueAt b.1 y) := by
      change M.T.tube (y, M.T.valueAt b.1 y) = _
      rw [M.tube_eq]
    have hamb : ∀ v, incl (M.A.tube G φ (FloerGeometry.sideLabels X) (y, v)) =
        graphPolygonTransportAmbient G φ (FloerGeometry.sideLabels X) (u.toFun 0)
          (M.A.features y, v) := fun v ↦
      (congrFun (M.A.transportAmbient_eq_tube G φ (FloerGeometry.sideLabels X) y) v).symm
    have hfeat : M.A.features y ∈ range (graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E)) :=
      M.A.features_range_subset ⟨y, rfl⟩
    have hlt : ‖incl (w.toFun ((Src).discTransport b.2 y)) - incl (u.toFun y)‖ < ρ := by
      rw [← hmap, hT, ← M.A.tube_zero G φ (FloerGeometry.sideLabels X) hy, hamb, hamb]
      exact hclose _ hfeat _ hsmall
    obtain ⟨hv'ball, htube'⟩ := hRec y hy (w.toFun ((Src).discTransport b.2 y)) hlt
    refine ⟨?_, hRange ⟨y, rfl⟩, mem_ball_zero_iff.2 hlt⟩
    symm
    apply M.T.tube_injective y hy hv'ball hball
    change M.T.tube (y, _) = M.T.tube (y, M.T.valueAt b.1 y)
    rw [M.tube_eq]
    exact htube'.trans (hmap.symm.trans hT)
  have hw : ContDiffOn ℝ ∞ (fun y ↦ incl (w.toFun y)) ((Src).domain b.2).surface :=
    contMDiffOn_iff_contDiffOn.1
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn w.smooth)
  have hu : ContDiffOn ℝ ∞ (fun y ↦ incl (u.toFun y)) d₀.val.surface :=
    contMDiffOn_iff_contDiffOn.1
      ((sphereProductInclusion_contMDiff (Dart E)).comp_contMDiffOn u.smooth)
  have hg : ContDiffOn ℝ ∞ (fun y ↦ (M.A.features y,
      incl (w.toFun ((Src).discTransport b.2 y)) - incl (u.toFun y))) d₀.val.surface :=
    M.A.contDiffOn_features.prodMk ((hw.comp hτs hbij.mapsTo).sub hu)
  have hsm : ContDiffOn ℝ ∞ (M.T.valueAt b.1) d₀.val.surface :=
    (hQ.comp hg fun y hy ↦ (hval y hy).2).congr fun y hy ↦ (hval y hy).1
  have hraw := M.T.valueAt_rawJet_of_contDiffOn
    (harmonicPolygonSobolevData_valid d₀.val hn (selectedWeight G φ)) b.1 hsm
  obtain ⟨-, hres⟩ := M.residual b hb _ hsm hraw param
  have hN : EqOn (M.T.map b.1 ∘ (Src).discTransportInverse b.2) w.toFun
      ((Src).domain b.2).surface := fun y hy ↦ (hEq hy).symm
  have hτo := harmonicSourceTransport_mapsTo_openDisc hn d₀ b.2
  have htr := M.T.transportedWeightedNativeResidual_ae
    ((selectedGeometry G φ param).polygonData n X ((Src).domain b.2)) b.1 hτo hN
  apply Lp.ext
  filter_upwards [hres, htr, ae_mem_polygonOpenDisc
      (S := harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)),
    Lp.coeFn_zero (Dart E → EuclideanSpace ℝ (Fin 2)) 4
      (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)).measure] with y h1 h2 hy h0
  rw [h0, h1]
  change _ = (0 : Dart E → EuclideanSpace ℝ (Fin 2))
  have hzero : ((selectedGeometry G φ param).polygonData n X ((Src).domain b.2)).residualAlong
      w.toFun ((Src).discTransport b.2 y)
      (polygonSourceDirection (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) d₀.val
        ((Src).discTransport b.2) y) = 0 := by
    rw [PolygonData.residualAlong_eq_crDirectionChange, PolygonData.residualAlong_one,
      sub_eq_zero.mpr (w.equation _ (hτo hy)), map_zero]
  refine Eq.trans h2.symm ?_
  change _ • (M.T.frame b.1 y)
    (((selectedGeometry G φ param).polygonData n X ((Src).domain b.2)).residualAlong
      w.toFun ((Src).discTransport b.2 y)
      (polygonSourceDirection (harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)) d₀.val
        ((Src).discTransport b.2) y)) = _
  rw [hzero, map_zero, smul_zero]

end SelectedLocalModel

end JainFirst.Unconditional.Polygon.Capping
