module

public import JainFirst.Floer.V5.Flow2NativeEnds
public import JainFirst.Floer.V5.Cards.Morse2Transversality
public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import Mathlib.Topology.Order.ExtendFrom
import all JainFirst.Floer.V5.FlowMorseBreaking
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5_1.FlowCoherence

/-!
# Native pure solutions from connecting orbits

Every nonconstant connecting orbit of the actual pure support flow has the precise
logarithmic compactification required by the native equation. Conversely the native
solution determines that orbit and its compactification uniquely. This supplies the
native membership and reconstruction steps needed to apply pure breaking and gluing.
The separate Morse--Smale and disc-incidence problems are not addressed by this result.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

private def logParameter (t : ℝ) : ℝ := Real.log (t / (1 - t))

private theorem continuousOn_logParameter : ContinuousOn logParameter (Ioo 0 1) := by
  have hd : ContinuousOn (fun t : ℝ ↦ t / (1 - t)) (Ioo 0 1) :=
    continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun t ht ↦ ne_of_gt (sub_pos.mpr ht.2))
  exact hd.log fun t ht ↦ ne_of_gt (div_pos ht.1 (sub_pos.mpr ht.2))

private theorem tendsto_logParameter_zero : Tendsto logParameter (𝓝[>] 0) atBot := by
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
  have hc : Tendsto (fun t : ℝ ↦ -Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp harg).neg
  apply (Real.tendsto_log_nhdsGT_zero.atBot_add hc).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t ht₀ ht₁
  rw [logParameter, Real.log_div (ne_of_gt ht₀) (ne_of_gt (sub_pos.mpr ht₁))]
  rfl

private theorem tendsto_logParameter_one : Tendsto logParameter (𝓝[<] 1) atTop := by
  have hi : Tendsto (fun t : ℝ ↦ t) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have harg : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hc : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
    simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have hn := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp harg)
  apply (hc.add_atTop hn).congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with t ht₁ ht₀
  rw [logParameter, Real.log_div (ne_of_gt ht₀) (ne_of_gt (sub_pos.mpr ht₁))]
  rfl

private theorem exists_compactified_orbit {M : Type*} [TopologicalSpace M]
    [T2Space M] [RegularSpace M] (f : Flow ℝ M) {p q a : M}
    (ha : a ∈ f.unstableSet p ∩ f.stableSet q) :
    ∃ c : C(ChordInterval, M), c 0 = p ∧ c 1 = q ∧
      ∀ t : ChordInterval, (t : ℝ) ∈ Ioo 0 1 →
        c t = f (Real.log ((t : ℝ) / (1 - (t : ℝ)))) a := by
  let b := fun t : ℝ ↦ f (logParameter t) a
  have hb : ContinuousOn b (Ioo 0 1) :=
    (f.continuous continuous_id continuous_const).comp_continuousOn
      continuousOn_logParameter
  have h₀ : Tendsto b (𝓝[>] 0) (𝓝 p) :=
    (Flow.mem_unstableSet.1 ha.1).comp tendsto_logParameter_zero
  have h₁ : Tendsto b (𝓝[<] 1) (𝓝 q) :=
    (Flow.mem_stableSet.1 ha.2).comp tendsto_logParameter_one
  let c : C(ChordInterval, M) :=
    ⟨fun t ↦ extendFrom (Ioo 0 1) b (t : ℝ),
      (continuousOn_Icc_extendFrom_Ioo hb h₀ h₁).comp_continuous
        continuous_subtype_val (fun t ↦ t.property)⟩
  exact ⟨c, eq_lim_at_left_extendFrom_Ioo zero_lt_one h₀,
    eq_lim_at_right_extendFrom_Ioo zero_lt_one h₁,
    fun t ht ↦ extendFrom_extends hb t ht⟩

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E}
  (D : HybridFloerGeometry G g) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {F : FlowData (V := V) (E := E)}
  {X Y : Option V2.Label} (hXY : V2.decoration X = V2.decoration Y)
  {p q : Critical D.morse (V2.decoration X)}

/-- Every connecting point with distinct critical endpoints gives an actual native
pure solution, with its specified compactified path and its original initial point. -/
theorem exists_nativePure_of_connecting (hF : SmoothFlows F)
    (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration X))
      (pureModelVector F (V2.decoration X)))
    (hpq : p.val ≠ q.val) {a : braneSpace V E (V2.decoration X)}
    (ha : a ∈ (pureSupportFlow hA).unstableSet p.val ∩
      (pureSupportFlow hA).stableSet q.val) :
    ∃ u : PureMap (V := V) (E := E) X Y,
      IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) u ∧
      u.trajectory 0 = a := by
  let A := V2.decoration X
  let Iₗ := braneModel V E A
  let L := braneSpace V E A
  let : RegularSpace L := inferInstance
  obtain ⟨c, hc₀, hc₁, hct⟩ := exists_compactified_orbit (pureSupportFlow hA) ha
  let γ := fun t : ℝ ↦ pureSupportFlow hA t a
  have hs : ContMDiff Iₗ Iₗ.tangent ∞
      (fun b ↦ (⟨b, pureSupportVector F A b⟩ : TangentBundle Iₗ L)) := by
    simpa only [pureSupportVector, V2.decoration] using hF.1 (some A)
  have hcomplete : IsCompleteVectorField (pureSupportVector F A) := hF.complete_pure (some A)
  have hsflow := contMDiffOn_flowOf (n := ⊤) (by simp) hs
  rw [hcomplete.flowDomain_eq_univ, contMDiffOn_univ] at hsflow
  have hγ : ContMDiff 𝓘(ℝ) Iₗ ∞ γ := by
    convert hsflow.comp (contMDiff_id.prodMk (contMDiff_const (c := a))) using 1
    funext t
    exact (pureSupportFlow_eq_flowOf hF hA t a).symm
  let u : PureMap (V := V) (E := E) X Y :=
    ⟨⟨γ, (pureSupportFlow hA).continuous continuous_id continuous_const⟩,
      ⟨fun t ↦ placedParam G φ g A (c t),
        (contMDiff_placedParam G φ g A).continuous.comp c.continuous⟩⟩
  have hP : F.pure X = pureSupportVector F A := by
    change F.pure X = F.pure (some (V2.decoration X))
    exact eq_of_heq (hC.1 _ _ rfl)
  refine ⟨u, ⟨hXY, hγ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s
    have he := ((Manifold.isMIntegralCurve_iff_curveVelocity_eq).1
      (isMIntegralCurve_pureSupportFlow hA a) s).2
    rw [Manifold.curveVelocity_apply] at he
    simpa only [u, γ, hP, ContinuousMap.coe_mk] using he
  · intro t
    have hm : placedParam G φ g A (c t) ∈ placedLabels G g A := by
      rw [← range_placedParam G φ g A]
      exact ⟨c t, rfl⟩
    refine ⟨hm, ?_⟩
    change placedParam G φ g A (c t) ∈ placedLabels G g (V2.decoration Y)
    rw [← hXY]
    exact hm
  · change placedParam G φ g A (c 0) = placedParam G φ g A p.val
    rw [hc₀]
  · change placedParam G φ g A (c 1) = placedParam G φ g A q.val
    rw [hc₁]
  · intro t ht
    exact congrArg (placedParam G φ g A) (hct t ht)
  · refine ⟨0, 1, ?_⟩
    exact fun h ↦ zero_ne_one
      (Flow.orbit_injective_of_ne_of_mem_unstableSet_inter_stableSet hpq ha h)
  · exact Flow.map_zero_apply _ a

/-- A native pure map is determined by its point at time zero. Both its full
trajectory and its continuous ambient compactification are retained in this statement. -/
theorem nativePure_eq_of_initial_eq (hF : SmoothFlows F) (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration X))
      (pureModelVector F (V2.decoration X)))
    {u v : PureMap (V := V) (E := E) X Y}
    (hu : IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) u)
    (hv : IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) v)
    (hzero : u.trajectory 0 = v.trajectory 0) : u = v := by
  have htraj : u.trajectory = v.trajectory := by
    apply ContinuousMap.ext
    intro s
    rw [hu.eq_pureSupportFlow D φ hXY hF hC hA s,
      hv.eq_pureSupportFlow D φ hXY hF hC hA s, hzero]
  have hpath : u.path = v.path := by
    apply ContinuousMap.ext
    intro t
    by_cases ht₀ : t = 0
    · subst t
      exact hu.2.2.2.2.1.trans hv.2.2.2.2.1.symm
    by_cases ht₁ : t = 1
    · subst t
      exact hu.2.2.2.2.2.1.trans hv.2.2.2.2.2.1.symm
    have ht : (t : ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne t.property.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht₀)),
        lt_of_le_of_ne t.property.2 (Subtype.coe_ne_coe.mpr ht₁)⟩
    rw [hu.2.2.2.2.2.2.1 t ht, hv.2.2.2.2.2.2.1 t ht, htraj]
  cases u
  cases v
  cases htraj
  cases hpath
  rfl

/-- The initial points of actual native pure solutions are exactly the nonconstant
connecting points. Native membership and native reconstruction are both proved. -/
theorem nativePure_initial_iff_connecting (hF : SmoothFlows F)
    (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration X))
      (pureModelVector F (V2.decoration X)))
    (hpq : p.val ≠ q.val) (a : braneSpace V E (V2.decoration X)) :
    (∃ u : PureMap (V := V) (E := E) X Y,
      IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) u ∧
      u.trajectory 0 = a) ↔
    a ∈ (pureSupportFlow hA).unstableSet p.val ∩ (pureSupportFlow hA).stableSet q.val := by
  constructor
  · rintro ⟨u, hu, hz⟩
    exact hz ▸ hu.mem_pureSupportFlow D φ hXY hF hC hA
  · exact exists_nativePure_of_connecting D φ hXY hF hC hA hpq

omit hXY in
/-- On one common family, MOR2's adaptedness construction discharges the smoothness,
metric, coherence and adaptedness inputs to the native pure realization theorem.
The only datum hypothesis is the stated Morse admissibility on the actual branes. -/
theorem exists_nativePure_realization (hm : MorseAdmissible D.morse) :
    ∃ F : FlowData (V := V) (E := E),
      SmoothFlows F ∧ MorseFlows D F ∧ V5_1.FlowCoherence F ∧
      ∀ X : Option V2.Label,
        ∃ hA : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration X))
          (pureModelVector F (V2.decoration X)),
        ∀ (p q : Critical D.morse (V2.decoration X)), p.val ≠ q.val →
          ∀ a : braneSpace V E (V2.decoration X),
          (∃ u : PureMap (V := V) (E := E) X X,
            IsPureSolution D φ F X X (.inl ⟨q, rfl⟩) (.inl ⟨p, rfl⟩) u ∧
            u.trajectory 0 = a) ↔
          a ∈ (pureSupportFlow hA).unstableSet p.val ∩
            (pureSupportFlow hA).stableSet q.val := by
  obtain ⟨F, hF, hM, hC, hA⟩ := exists_smooth_morse_coherent_pureModel_flows D hm
  exact ⟨F, hF, hM, hC, fun X ↦ ⟨hA _, fun _ _ hpq a ↦
    nativePure_initial_iff_connecting D φ rfl hF hC (hA _) hpq a⟩⟩

end JainFirst.Floer.V5
