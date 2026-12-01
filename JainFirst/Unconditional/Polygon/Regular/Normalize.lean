module

public import JainFirst.Unconditional.Polygon.Regular.NormalizeClose
public import JainFirst.Unconditional.Polygon.Orbit.SelectedNormalize
public import JainFirst.Unconditional.Polygon.Lift.QuotientChart
public import JainFirst.Unconditional.Polygon.Lift.Slice
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-!
# Continuity of the normalization of polygon configurations

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9e–9g (the moduli space of
stable discs is the quotient by the automorphisms, realized by fixing three boundary points;
the topology of the moduli spaces of maps is that of the compactified sources); McDuff–Salamon,
*J-holomorphic curves and symplectic topology*, §6.2 and Theorem 3.1.6 (the quotient chart).

For the selected geometry `D⋆ q` and a configuration `v` of stable arity, `normalizedSolution q v`
is the normalized universal solution obtained by the stable normalizer of the domain of `v` (the
construction of `Orbit.exists_normalized_configuration`).

* `UniversalSolution.toConfiguration`: the configuration of a universal solution (its filling).
* `moduliPoint_eq_of_eqOn`: same domain and same solution on the surface give the same moduli point.
* `eq_of_moduliPoint_eq_normalized`: two configurations on normalized domains with the same moduli
  point have the same domain and the same solution on the surface (slice rigidity
  `Lift.normalized_rigid`).
* `moduliPoint_normalizedSolution`: the normalized solution represents the moduli point of `v`.
* **`continuousAt_normalizedSolution`**: the normalization is continuous from the configuration
  topology (angles, filled maps on the expanded disc) to the universal topology (seed, angles,
  filled maps): `eventually_normalizer_expand_close` and `Orbit.selected_hE` at the centre of the
  normalized source of the normalized domain of `v`.
-/

public noncomputable section

open Filter Function Metric Set Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.DiscBoundaryExpansion JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Centre

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

section General

variable {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label}

/-- **The configuration of a universal solution** (its filling over the explicit expansion). -/
@[expose] def _root_.JainFirst.Unconditional.Polygon.Cover.UniversalSolution.toConfiguration (s : UniversalSolution G φ hn X) :
    (selectedGeometry G φ s.a).Configurations X s.x s.z :=
  ⟨⟨s.d.val, Classical.choose s.exists_filled⟩, fun h ↦ absurd h (by omega)⟩

theorem _root_.JainFirst.Unconditional.Polygon.Cover.UniversalSolution.toConfiguration_domain (s : UniversalSolution G φ hn X) :
    s.toConfiguration.val.1 = s.d.val := rfl

theorem _root_.JainFirst.Unconditional.Polygon.Cover.UniversalSolution.toConfiguration_solution (s : UniversalSolution G φ hn X) :
    s.toConfiguration.val.2.solution = s.u :=
  Classical.choose_spec s.exists_filled

/-- **Same domain and same solution on the surface give the same moduli point.** -/
theorem moduliPoint_eq_of_eqOn {a : Λ}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
    (w₁ w₂ : (selectedGeometry G φ a).Configurations X x z) (hd : w₁.val.1 = w₂.val.1)
    (hs : EqOn w₁.val.2.solution.toFun w₂.val.2.solution.toFun w₁.val.1.surface) :
    moduliPoint (selectedGeometry G φ a) X x z w₁ = moduliPoint (selectedGeometry G φ a) X x z w₂ := by
  rw [Lift.moduliPoint_eq_iff]
  have hrel : (polygonReparametrization ((selectedGeometry G φ a).polygonData n X)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)).r
      ((selectedGeometry G φ a).forgetExpansion X x z w₁)
      ((selectedGeometry G φ a).forgetExpansion X x z w₂) := by
    refine ⟨DiscAutomorphism.refl, fun i ↦ ?_, fun y hy ↦ hs hy⟩
    change w₁.val.1.puncture i = w₂.val.1.puncture i
    rw [hd]
  exact ⟨hrel, (selectedGeometry G φ a).classInvariant n X x z _ _ hrel⟩

/-- **Slice rigidity of normalized representatives.** -/
theorem eq_of_moduliPoint_eq_normalized (hn : 2 ≤ n) {a : Λ}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
    (w₁ w₂ : (selectedGeometry G φ a).Configurations X x z)
    (h₁ : w₁.val.1 ∈ NormalizedDomain n) (h₂ : w₂.val.1 ∈ NormalizedDomain n)
    (h : moduliPoint (selectedGeometry G φ a) X x z w₁ =
      moduliPoint (selectedGeometry G φ a) X x z w₂) :
    w₁.val.1 = w₂.val.1 ∧
      EqOn w₁.val.2.solution.toFun w₂.val.2.solution.toFun w₁.val.1.surface := by
  obtain ⟨⟨f, hf, hu⟩, -⟩ := (Lift.moduliPoint_eq_iff _ _ _ _ w₁ w₂).1 h
  obtain ⟨hid, hdd⟩ := Lift.normalized_rigid hn h₁ h₂ f hf
  refine ⟨hdd, fun y hy ↦ ?_⟩
  have h' := hu hy
  rw [Function.comp_apply, hid hy.1] at h'
  exact h'

theorem continuous_configuration_domain {a : Λ}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))} :
    Continuous (fun v : (selectedGeometry G φ a).Configurations X x z ↦ v.val.1) := by
  have hg : IsInducing (fun u : (selectedGeometry G φ a).Configurations X x z ↦
      ((u.val.1.angle, u.val.2.map) : (Fin (n + 1) → ℝ) × C(closedDisc, Dart E → UnitSphere))) :=
    ⟨rfl⟩
  exact continuous_induced_rng.2 (continuous_fst.comp hg.continuous)

theorem continuous_configuration_map {a : Λ}
    {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))} :
    Continuous (fun v : (selectedGeometry G φ a).Configurations X x z ↦ v.val.2.map) := by
  have hg : IsInducing (fun u : (selectedGeometry G φ a).Configurations X x z ↦
      ((u.val.1.angle, u.val.2.map) : (Fin (n + 1) → ℝ) × C(closedDisc, Dart E → UnitSphere))) :=
    ⟨rfl⟩
  exact continuous_snd.comp hg.continuous

end General

section Normalize

variable {m : ℕ} {hn : 2 ≤ m + 2} {X : Fin (m + 3) → Label}

theorem normalizer_hp (d : PolygonDomain (m + 2)) (i : Fin (m + 3)) :
    (stableNormalizer hn d).symm.toFun ((stableNormalizedDomain hn d).val.puncture i) =
      d.puncture i :=
  stableNormalizer_inv_puncture hn d i

theorem normalizer_hside (d : PolygonDomain (m + 2)) (i : Fin (m + 3)) :
    MapsTo (stableNormalizer hn d).symm.toFun ((stableNormalizedDomain hn d).val.side i)
      (d.side i) := by
  intro y hy
  rw [← stableNormalizer_image_side hn d i] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  change (stableNormalizer hn d).invFun ((stableNormalizer hn d).toFun w) ∈ d.side i
  rw [(stableNormalizer hn d).inverse.1 (d.side_subset_surface i hw).1]
  exact hw

variable (G φ) in
/-- **The normalized universal solution of a configuration** of `D⋆ q` (stable normalizer). -/
@[expose] def normalizedSolution (q : Λ)
    {x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2)))}
    (v : (selectedGeometry G φ q).Configurations X x z) : UniversalSolution G φ hn X where
  a := q
  d := stableNormalizedDomain hn v.val.1
  x := x
  z := z
  u := Orbit.polygonTransport v.val.2.solution (stableNormalizer hn v.val.1).symm
    (normalizer_hp v.val.1) (normalizer_hside v.val.1)
    (fun w hw y u ↦ by
      have heq := Orbit.selectedGeometry_positiveAutEquivariance G φ q (m + 1) X
        (stableNormalizedDomain hn v.val.1).val v.val.1 (stableNormalizer hn v.val.1).symm
        (normalizer_hp v.val.1)
      rw [PolygonData.hamiltonianForm_apply, PolygonData.hamiltonianForm_apply]
      exact (heq w hw y).1 u)
    (fun w hw y ↦ (Orbit.selectedGeometry_positiveAutEquivariance G φ q (m + 1) X
        (stableNormalizedDomain hn v.val.1).val v.val.1 (stableNormalizer hn v.val.1).symm
        (normalizer_hp v.val.1) w hw y).2)
    (fun i q' hq ↦ Orbit.selectedGeometry_endChart_equivariant G φ q hn X
      (stableNormalizedDomain hn v.val.1).val v.val.1 (stableNormalizer hn v.val.1).symm
      (normalizer_hp v.val.1) i hq)

variable {q : Λ} {x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2)))}

theorem normalizedSolution_u_toFun (v : (selectedGeometry G φ q).Configurations X x z) :
    (normalizedSolution G φ (hn := hn) q v).u.toFun =
      v.val.2.solution.toFun ∘ (stableNormalizer hn v.val.1).invFun :=
  rfl

/-- **The normalized solution represents the moduli point of the configuration.** -/
theorem moduliPoint_normalizedSolution (v : (selectedGeometry G φ q).Configurations X x z) :
    moduliPoint (selectedGeometry G φ q) X x z
        (normalizedSolution G φ (hn := hn) q v).toConfiguration =
      moduliPoint (selectedGeometry G φ q) X x z v := by
  rw [Lift.moduliPoint_eq_iff]
  have hrel : (polygonReparametrization ((selectedGeometry G φ q).polygonData (m + 2) X)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ q).endPaths X x z)).r
      ((selectedGeometry G φ q).forgetExpansion X x z
        (normalizedSolution G φ (hn := hn) q v).toConfiguration)
      ((selectedGeometry G φ q).forgetExpansion X x z v) := by
    refine ⟨(stableNormalizer hn v.val.1).symm, normalizer_hp v.val.1, fun y _ ↦ ?_⟩
    change (normalizedSolution G φ (hn := hn) q v).toConfiguration.val.2.solution.toFun y = _
    rw [UniversalSolution.toConfiguration_solution]
    rfl
  exact ⟨hrel, (selectedGeometry G φ q).classInvariant (m + 2) X x z _ _ hrel⟩

set_option maxHeartbeats 1600000 in
/-- **The filled maps of the normalized solutions converge.** -/
theorem eventually_dist_filledMap_normalizedSolution
    (v : (selectedGeometry G φ q).Configurations X x z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v' in 𝓝 v, dist (normalizedSolution G φ (hn := hn) q v').filledMap
      (normalizedSolution G φ (hn := hn) q v).filledMap ≤ 3 * (ε / 4) := by
  have hD := continuous_configuration_domain (G := G) (φ := φ) (a := q) (X := X) (x := x) (z := z)
  set d := v.val.1 with hd
  set e := stableNormalizedDomain hn d with he
  set Src := harmonicNormalizedSource hn e with hSrc
  set c₀ := harmonicNormalizedSourceCenter hn e with hc₀
  have hc₀T : c₀ ∈ Src.transportParameters := harmonicNormalizedSource_center_mem hn e
  set F₀ := (normalizedSolution G φ (hn := hn) q v).filledMap with hF₀
  obtain ⟨η₁, hη₁, hu₁⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F₀.continuous) (ε / 4) (by positivity)
  obtain ⟨η₂, hη₂, hu₂⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous v.val.2.map.continuous) (ε / 4) (by positivity)
  have hdomT : Tendsto (fun v' : (selectedGeometry G φ q).Configurations X x z ↦ v'.val.1) (𝓝 v)
      (𝓝 d) := hD.tendsto v
  have hpar : Tendsto (fun v' : (selectedGeometry G φ q).Configurations X x z ↦
      domainParameter hn (stableNormalizedDomain hn v'.val.1)) (𝓝 v) (𝓝 c₀) := by
    rw [hc₀, ← domainParameter_self]
    exact (((continuous_domainParameter hn).comp (continuous_stableNormalizedDomain hn)).comp
      hD).tendsto v
  have hK := hdomT.eventually (eventually_normalizer_expand_close hn d hη₂)
  have hE := hpar.eventually (Orbit.selected_hE _ hn e c₀ hc₀T η₁ hη₁)
  have hM : ∀ᶠ v' in 𝓝 v, dist (v'.val.2.map) (v.val.2.map) < ε / 4 :=
    ((continuous_configuration_map (G := G) (φ := φ) (a := q) (X := X) (x := x)
      (z := z)).tendsto v).eventually (ball_mem_nhds _ (by positivity))
  filter_upwards [hK, hE, hM] with v' hKv hEv hMv
  obtain ⟨hp', hKz⟩ := hKv
  set d' := v'.val.1 with hd'
  set e' := stableNormalizedDomain hn d' with he'
  set p' := domainParameter hn e' with hp'def
  have hdom' : Src.domain p' = e'.val := source_domain_domainParameter hn e e'
  have hdom₀ : Src.domain c₀ = e.val := by
    rw [hc₀, ← domainParameter_self]
    exact source_domain_domainParameter hn e e
  have hbij := Src.discTransport_bijOn hp'
  show dist (normalizedSolution G φ (hn := hn) q v').filledMap F₀ ≤ 3 * (ε / 4)
  refine (ContinuousMap.dist_le (by positivity)).2 fun y ↦ ?_
  have hs : IsClosed {y : closedDisc | dist ((normalizedSolution G φ (hn := hn) q v').filledMap y)
      (F₀ y) ≤ 3 * (ε / 4)} :=
    isClosed_le (((normalizedSolution G φ (hn := hn) q v').filledMap.continuous).dist
      F₀.continuous) continuous_const
  refine closure_minimal ?_ hs
    (((selectedGeometry G φ q).expand (m + 2) X e'.val).dense_range_embed y)
  rintro _ ⟨w, rfl⟩
  -- the reference point of `w`
  have hwP : w.val ∈ (Src.domain p').surface := by rw [hdom']; exact w.property
  obtain ⟨z₀, hz₀, hz₀w⟩ := hbij.surjOn hwP
  have hleft : Src.discTransportInverse p' w.val = z₀ := by
    rw [← hz₀w]
    exact Src.discTransportInverse_left hp' hz₀
  have hcid : Src.discTransport c₀ z₀ = z₀ := harmonicNormalizedSource_center_id hn e hz₀
  -- the points of the original surfaces
  have hh'w : (stableNormalizer hn d').invFun w.val ∈ d'.surface :=
    PolygonDomain.mapsTo_surface_of_punctures (stableNormalizer hn d').symm
      (normalizer_hp d') w.property
  have hhz : (stableNormalizer hn d).invFun z₀ ∈ d.surface :=
    PolygonDomain.mapsTo_surface_of_punctures (stableNormalizer hn d).symm
      (normalizer_hp d) hz₀
  have hz₀e : z₀ ∈ e.val.surface := hz₀
  -- the values
  have h1 : (normalizedSolution G φ (hn := hn) q v').filledMap
      (((selectedGeometry G φ q).expand (m + 2) X e'.val).embed w) =
        v'.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d').embed ⟨_, hh'w⟩) := by
    have h1a : (normalizedSolution G φ (hn := hn) q v').filledMap
        (((selectedGeometry G φ q).expand (m + 2) X e'.val).embed w) =
          (normalizedSolution G φ (hn := hn) q v').u.toFun w.val :=
      (normalizedSolution G φ (hn := hn) q v').filledMap_embed w
    rw [h1a, v'.val.2.map_eq]
    rfl
  have h2 : F₀ (((selectedGeometry G φ q).expand (m + 2) X e.val).embed ⟨z₀, hz₀e⟩) =
      v.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d).embed ⟨_, hhz⟩) := by
    have h2a : F₀ (((selectedGeometry G φ q).expand (m + 2) X e.val).embed ⟨z₀, hz₀e⟩) =
          (normalizedSolution G φ (hn := hn) q v).u.toFun z₀ :=
      (normalizedSolution G φ (hn := hn) q v).filledMap_embed ⟨z₀, hz₀e⟩
    rw [h2a, v.val.2.map_eq]
    rfl
  -- the three estimates
  have hA : dist (v'.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d').embed ⟨_, hh'w⟩))
      (v.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d').embed ⟨_, hh'w⟩)) < ε / 4 :=
    (ContinuousMap.dist_apply_le_dist (f := v'.val.2.map) (g := v.val.2.map) _).trans_lt hMv
  have hB : dist (v.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d').embed ⟨_, hh'w⟩))
      (v.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d).embed ⟨_, hhz⟩)) < ε / 4 := by
    apply hu₂
    rw [Subtype.dist_eq, Orbit.selectedGeometry_expand_embed G φ q hn X,
      Orbit.selectedGeometry_expand_embed G φ q hn X, dist_eq_norm]
    have h := hKz z₀ hz₀e
    rw [hz₀w] at h
    exact h
  have hC : dist (F₀ (((selectedGeometry G φ q).expand (m + 2) X e.val).embed ⟨z₀, hz₀e⟩))
      (F₀ (((selectedGeometry G φ q).expand (m + 2) X e'.val).embed w)) < ε / 4 := by
    apply hu₁
    rw [Subtype.dist_eq, Orbit.selectedGeometry_expand_embed G φ q hn X,
      Orbit.selectedGeometry_expand_embed G φ q hn X, dist_eq_norm]
    have h := hEv w.val hwP
    rw [hleft, hcid, hdom₀, hdom'] at h
    exact h
  change dist ((normalizedSolution G φ (hn := hn) q v').filledMap
    (((selectedGeometry G φ q).expand (m + 2) X e'.val).embed w))
    (F₀ (((selectedGeometry G φ q).expand (m + 2) X e'.val).embed w)) ≤ 3 * (ε / 4)
  rw [h1]
  have := dist_triangle4
    (v'.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d').embed ⟨_, hh'w⟩))
    (v.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d').embed ⟨_, hh'w⟩))
    (v.val.2.map (((selectedGeometry G φ q).expand (m + 2) X d).embed ⟨_, hhz⟩))
    (F₀ (((selectedGeometry G φ q).expand (m + 2) X e'.val).embed w))
  rw [← h2] at this hB
  linarith

/-- **Continuity of the normalization.** -/
theorem continuousAt_normalizedSolution (v : (selectedGeometry G φ q).Configurations X x z) :
    ContinuousAt (fun v' ↦ normalizedSolution G φ (hn := hn) q v') v := by
  have hI : IsInducing (UniversalSolution.coords (G := G) (φ := φ) (hn := hn) (X := X)) := ⟨rfl⟩
  refine hI.continuousAt_iff.2 ?_
  have hD := continuous_configuration_domain (G := G) (φ := φ) (a := q) (X := X) (x := x) (z := z)
  have ha : ∀ v' : (selectedGeometry G φ q).Configurations X x z,
      (normalizedSolution G φ (hn := hn) q v').a = q := fun _ ↦ rfl
  have hd : ∀ v' : (selectedGeometry G φ q).Configurations X x z,
      (normalizedSolution G φ (hn := hn) q v').d = stableNormalizedDomain hn v'.val.1 :=
    fun _ ↦ rfl
  change ContinuousAt (fun v' ↦ ((normalizedSolution G φ (hn := hn) q v').a,
    (normalizedSolution G φ (hn := hn) q v').d.val.angle,
    (normalizedSolution G φ (hn := hn) q v').filledMap)) v
  simp only [ha, hd]
  refine continuousAt_const.prodMk (ContinuousAt.prodMk ?_ ?_)
  · exact ((continuous_pi fun i ↦ continuous_stableNormalizedDomain_angle hn i).comp hD).continuousAt
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_dist_filledMap_normalizedSolution v hε] with v' hv'
  have h3 : 3 * (ε / 4) < ε := by linarith
  exact hv'.trans_lt h3

end Normalize

end JainFirst.Unconditional.Polygon.Regular
