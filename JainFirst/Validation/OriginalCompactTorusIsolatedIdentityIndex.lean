module

public import JainFirst.Pairwise.NativeBaseStageOriginalPacketIsolatedIndex
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros
public import JainFirst.Analysis.RegularZeroCoordinates
public import JainFirst.Unconditional.FixedContinuationFiniteness.Isolation
public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.CompactStripShift
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Pairwise.StageBraneGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isolated crossings on the first ordinary torus identity face

For the same nonstationary native strip, compare the retained base product
and the fixed-state operator of the supplied regular identity chart.
An isolated quotient point supplies an entire translation orbit locally.
The compact-open separation estimate makes its real clock continuous.
A small kernel sphere cannot inject continuously into that clock if the
kernel dimension exceeds one. Local regularity and freeness exclude zero.
No identification of different sections, choice of new chart, or new
weight is made.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
open JainFirst.Unconditional.FixedContinuationFiniteness (isolated_regular_zero)
open JainFirst.Pairwise
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData JainFirst.Native.StripAnalysis
  Pairwise.NativeSelectedContinuationSection Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14800000
set_option synthInstance.maxSize 1024

private theorem torus_finrank_le_one_of_local_clock
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {U : Set K} (hU : U ∈ 𝓝 (0 : K)) (f : K → ℝ)
    (hf : ContinuousOn f U) (hi : InjOn f U) : Module.finrank ℝ K ≤ 1 := by
  by_contra! h
  have hrank : 1 < Module.rank ℝ K := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  let S := Metric.sphere (0 : K) (r / 2)
  have hS : IsConnected S := isConnected_sphere hrank 0 (half_pos hr).le
  have hsub : S ⊆ U := by
    intro x hx
    exact hball (Metric.mem_ball.mpr ((Metric.mem_sphere.mp hx).trans_lt (half_lt_self hr)))
  have hneg : MapsTo (fun x : K ↦ -x) S S := by
    intro x hx
    simpa only [S,mem_sphere_iff_norm,sub_zero,norm_neg] using hx
  have h₁ := hf.mono hsub
  have h₂ : ContinuousOn (fun x ↦ f (-x)) S :=
    h₁.comp continuous_neg.continuousOn hneg
  obtain ⟨a,ha⟩ := hS.nonempty
  have hz : ∃ z ∈ S, f z = f (-z) := by
    rcases le_total (f a) (f (-a)) with hle | hle
    · exact hS.isPreconnected.intermediate_value₂ ha (hneg ha) h₁ h₂ hle
        (by simpa only [neg_neg] using hle)
    · exact hS.isPreconnected.intermediate_value₂ (hneg ha) ha h₁ h₂
        (by simpa only [neg_neg] using hle) hle
  obtain ⟨z,hzS,he⟩ := hz
  have hzneg := hi (hsub hzS) (hsub (hneg hzS)) he
  have hz2 : (2 : ℝ) • z = 0 := by
    rw [two_smul]
    exact (congrArg (fun w ↦ z + w) hzneg).trans (add_neg_cancel z)
  have hz0 := (smul_eq_zero.mp hz2).resolve_left two_ne_zero
  exact Metric.ne_of_mem_sphere hzS (half_pos hr).ne' hz0

local notation "Square" => ChordInterval × ChordInterval

section NativeOrbit

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {i o : HamiltonianChord A L₀ L₁}

private theorem torus_native_orbit_clock (v : Strip A i o) (hn : v.Nonstationary) :
    let γ := fun a : ℝ ↦ compactStripShift a v.map
    ContinuousOn (invFun γ) (range γ) ∧ InjOn (invFun γ) (range γ) := by
  intro γ
  have hread : ∀ m ∈ range γ, compactStripShift (invFun γ m) v.map = m :=
    fun _ hm ↦ invFun_eq (f := γ) hm
  refine ⟨?_,fun x hx y hy hxy ↦ (hread x hx).symm.trans
    ((congrArg (fun t ↦ compactStripShift t v.map) hxy).trans (hread y hy))⟩
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r,hr,hsep⟩ := v.exists_dist_compactStripShift_ge hn hε
  refine ⟨r,hr,?_⟩
  intro y hy hd
  rw [Real.dist_eq]
  by_contra! hle
  have hs := hsep (invFun γ y - invFun γ x) hle
  have hback : compactStripShift (-(invFun γ x)) x = v.map := by
    calc
      _ = compactStripShift (-(invFun γ x)) (compactStripShift (invFun γ x) v.map) :=
        congrArg (compactStripShift (-(invFun γ x))) (hread x hx).symm
      _ = _ := by rw [← compactStripShift_add,neg_add_cancel,compactStripShift_zero]
  rw [sub_eq_add_neg,add_comm,compactStripShift_add,hread y hy,← hback] at hs
  exact hd.not_ge (hs.trans (dist_compactStripShift_le (-(invFun γ x)) y x))

private theorem torus_native_whole_orbit (v : Strip A i o) (hn : v.Nonstationary)
    (hq : IsOpen (Set.singleton (stripPoint A i o ⟨v,hn⟩) : Set (Floer.StripModuli i o))) :
    ∃ W : Set C(Square,M), IsOpen W ∧ v.map ∈ W ∧
      ∀ w : Strip A i o, w.map ∈ W → w.map ∈ range (fun a : ℝ ↦ compactStripShift a v.map) := by
  have hpre := hq.preimage (isQuotientMap_stripPoint A i o).continuous
  obtain ⟨U,hU,hpreU⟩ := isOpen_induced_iff.mp hpre
  obtain ⟨V,hV,hpreV⟩ := isOpen_induced_iff.mp hU
  have hmem (w : Strip A i o) (hw : w.Nonstationary) :
      w.map ∈ V ↔ stripPoint A i o ⟨w,hw⟩ = stripPoint A i o ⟨v,hn⟩ := by
    change w ∈ (fun u : Strip A i o ↦ u.map) ⁻¹' V ↔ _
    rw [hpreV]
    change (⟨w,hw⟩ : {u : Strip A i o // u.Nonstationary}) ∈ Subtype.val ⁻¹' U ↔ _
    simp only [hpreU,mem_preimage]
    exact Iff.rfl
  have hmv := (hmem v hn).mpr rfl
  have hnon := hn
  obtain ⟨s,s',t,hne⟩ := hnon
  let W := {m : C(Square,M) | m (stripParameter s,t) ≠ m (stripParameter s',t)}
  have hW : IsOpen W := isOpen_ne_fun
    (continuous_eval_const (stripParameter s,t)) (continuous_eval_const (stripParameter s',t))
  refine ⟨V ∩ W,hV.inter hW,⟨hmv,hne⟩,?_⟩
  intro w hw
  have hns : w.Nonstationary := ⟨s,s',t,hw.2⟩
  have he := (hmem w hns).mp hw.1
  have hRel : (stripTranslation i o).r ⟨w,hns⟩ ⟨v,hn⟩ := Quotient.exact he
  obtain ⟨a,ha⟩ := hRel
  refine ⟨a,?_⟩
  apply compactStripMap_ext
  intro r t'
  rw [compactStripShift_finite]
  exact (ha r t').symm

end NativeOrbit

/-- Freeze the entire parameter coordinate before taking kernel coordinates.
The joint homeomorphism is used in both directions at that same parameter. -/
private theorem torus_fixed_state_index_of_orbit
    {X Y Λ M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [TopologicalSpace Λ] [TopologicalSpace M]
    (p : Λ) (f : X × Λ → Y) (g : X → M) (native : Λ × M → Prop)
    {N : Set (X × Λ)} {O : Set (Λ × M)}
    (hN : IsOpen N) (h0 : ((0 : X),p) ∈ N) (hO : IsOpen O)
    (e : {x : X × Λ // x ∈ N ∧ f x = 0} ≃ₜ {y : Λ × M // y ∈ O ∧ native y})
    (he : ∀ x, (e x).val = (x.val.2, g x.val.1))
    {U : Set X} (hU : IsOpen U) (h0U : (0 : X) ∈ U)
    (hDiff : ContDiffOn ℝ ∞ (fun x ↦ f (x,p)) U) (hg : ContinuousOn g U)
    (hz : f (0,p) = 0)
    (hF : (fderiv ℝ (fun x ↦ f (x,p)) 0).IsFredholm)
    (hOn : Surjective (fderiv ℝ (fun x ↦ f (x,p)) 0))
    (γ : ℝ → M) (hγ : Continuous γ) (hγ0 : γ 0 = g 0)
    (hsol : ∀ a, native (p,γ a)) (hfree : ∀ a, γ a = γ 0 → a = 0)
    (hclock : ContinuousOn (invFun γ) (range γ)) (hinv : InjOn (invFun γ) (range γ))
    {W : Set M} (hW : IsOpen W) (hm : g 0 ∈ W)
    (hfull : ∀ m ∈ W, native (p,m) → m ∈ range γ) :
    (fderiv ℝ (fun x ↦ f (x,p)) 0).index = 1 := by
  let D := fderiv ℝ (fun x ↦ f (x,p)) 0
  have hD : D.IsFredholm := hF
  have hOnto : D.range = ⊤ := LinearMap.range_eq_top.2 hOn
  have : FiniteDimensional ℝ D.ker := hD.finite_ker
  have hd := hDiff.contDiffAt (hU.mem_nhds h0U)
  let V := (U ∩ g ⁻¹' W) ∩ (fun x : X ↦ (x,p)) ⁻¹' N
  have hV : IsOpen V := (hg.isOpen_inter_preimage hU hW).inter
    (hN.preimage (continuous_id.prodMk continuous_const))
  have h0V : (0 : X) ∈ V := ⟨⟨h0U,hm⟩,h0⟩
  obtain ⟨R⟩ := exists_regularZeroCoordinates (D := D) hV h0V
    (hDiff.mono (show V ⊆ U from fun _ hx ↦ hx.1.1))
    (hd.hasStrictFDerivAt_fderiv (by simp)) hOnto hD.closedComplemented_ker hz
  let Z := {x : X × Λ // x ∈ N ∧ f x = 0}
  let φ := fun k : D.ker ↦ (R.chart.symm k).val
  have hφ : MapsTo φ R.chart.target V := by
    intro k hk
    apply R.neighborhood_subset
    have hs := R.chart.map_target hk
    rw [R.chart_source] at hs
    exact hs
  let z (k : D.ker) (hk : k ∈ R.chart.target) : Z :=
    ⟨(φ k,p),(hφ hk).2,(R.chart.symm k).property⟩
  have hez (k : D.ker) (hk : k ∈ R.chart.target) :
      (e (z k hk)).val = (p,g (φ k)) := he (z k hk)
  have himg : MapsTo (fun k ↦ g (φ k)) R.chart.target (range γ) := by
    intro k hk
    apply hfull _ (hφ hk).1.2
    rw [← hez k hk]
    exact (e (z k hk)).property.2
  have hmap : ContinuousOn (fun k ↦ g (φ k)) R.chart.target :=
    hg.comp R.inverse_smooth.continuousOn (fun k hk ↦ (hφ hk).1.1)
  have h0t : (0 : D.ker) ∈ R.chart.target := by
    have hs : (⟨0,hz⟩ : {x : X // f (x,p) = 0}) ∈ R.chart.source := by
      rw [R.chart_source]
      exact R.neighborhood_zero
    exact R.chart_origin ▸ R.chart.map_source hs
  have hupper : Module.finrank ℝ D.ker ≤ 1 := by
    refine torus_finrank_le_one_of_local_clock (R.chart.open_target.mem_nhds h0t)
      (fun k ↦ invFun γ (g (φ k))) (hclock.comp hmap himg) ?_
    intro k hk l hl hkl
    have hsame := hinv (himg hk) (himg hl) hkl
    have hzkl : z k hk = z l hl := by
      apply e.injective
      apply Subtype.ext
      rw [hez k hk,hez l hl]
      exact Prod.ext rfl hsame
    have hstate : φ k = φ l := congrArg (fun q : Z ↦ q.val.1) hzkl
    exact R.chart.symm.injOn hk hl (Subtype.ext hstate)
  have hlower : D.index ≠ 0 := by
    intro hzero
    obtain ⟨B,hB,hB₀,hInj⟩ := isolated_regular_zero hd hF hOn hzero
    let z₀ : Z := ⟨(0,p),h0,hz⟩
    let S : Set Z := (fun x : Z ↦ x.val.1) ⁻¹' B
    obtain ⟨V',hV',heS⟩ := isOpen_induced_iff.mp
      (e.isOpenMap S (hB.preimage (continuous_fst.comp continuous_subtype_val)))
    have hbase : (p,γ 0) ∈ O ∩ V' := by
      have he0 : (e z₀).val = (p,γ 0) := (he z₀).trans (Prod.ext rfl hγ0.symm)
      rw [← he0]
      refine ⟨(e z₀).property.1,?_⟩
      change e z₀ ∈ Subtype.val ⁻¹' V'
      rw [heS]
      exact ⟨z₀,hB₀,rfl⟩
    have hcurve : Continuous (fun a : ℝ ↦ (p,γ a)) := continuous_const.prodMk hγ
    have hnear₀ : ∀ᶠ a in 𝓝 (0 : ℝ), (p,γ a) ∈ O ∩ V' :=
      (hcurve.tendsto 0) ((hO.inter hV').mem_nhds hbase)
    have hnear : ∀ᶠ a in 𝓝[>] (0 : ℝ), (p,γ a) ∈ O ∩ V' :=
      hnear₀.filter_mono nhdsWithin_le_nhds
    obtain ⟨a,ha,ha'⟩ := (hnear.and self_mem_nhdsWithin).exists
    let y : {b : Λ × M // b ∈ O ∧ native b} := ⟨(p,γ a),ha.1,hsol a⟩
    have hy : y ∈ e '' S := by
      rw [← heS]
      exact ha.2
    obtain ⟨x,hx,hxy⟩ := hy
    have hr : (x.val.2,g x.val.1) = (p,γ a) := (he x).symm.trans (congrArg Subtype.val hxy)
    have hu : f (x.val.1,p) = 0 := by
      rw [← show x.val.2 = p from congrArg Prod.fst hr]
      exact x.property.2
    have hstate : x.val.1 = 0 := hInj hx hB₀ (hu.trans hz.symm)
    have ha0 := hfree a ((congrArg Prod.snd hr).symm.trans ((congrArg g hstate).trans hγ0.symm))
    exact (show 0 < a from ha').ne' ha0
  have heq : D.index = (Module.finrank ℝ D.ker : ℤ) := D.index_of_surjective hOn
  change D.index = 1
  omega

open Pairwise.NativeBaseStage Unconditional.OrdinaryStage Unconditional.PSS
  Unconditional.RelativeIdentityRegularity TrineAmbient GraphCoefficients OrdinaryStageBase

local instance compactIsolatedTorusLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance compactIsolatedTorusStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) (P₀ : OrdinaryStageFamily G φ axes F aL)

local notation "Target" => (Dart E → UnitSphere)
local notation "Model" => sphereProductModel (Dart E)
local notation "Vertex" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Torus" => nativeStageBrane (∅ : Finset E)
local notation "Parameter" => ℝ × HilbertParameters

/-- Use the supplied identity chart on the original empty-stage crossing.
The derivative on the left keeps both the neck and the perturbation fixed;
on the right the original product is evaluated at its own retained centre. -/
theorem isolated_first_torus_identity_index
    {rate δ : ℝ} (hPacket : OriginalLocalPacket ε P₀.local_pos P₀.local_lt_pi rate δ F aL)
    {i o : HamiltonianChord (P₀.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))}
    {v : Strip (P₀.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P₀ δ i o v) (hn : v.Nonstationary)
    (hq : IsOpen (Set.singleton (stripPoint (P₀.data ∅) i o ⟨v,hn⟩) : Set (Floer.StripModuli i o)))
    {B : StripData (sphereProductForm (Dart E))}
    (IU : CompactContinuationFamily (E := E) (P₀.data ∅) B)
    (RU : CompactContinuationFamily (E := E) B (P₀.data ∅))
    (bu' bu c : HilbertParameters)
    (j₀ : SmoothEmbedding (Vertex).model Model ∞ (Vertex).carrier Target)
    (j₁ : SmoothEmbedding (Torus).model Model ∞ (Torus).carrier Target)
    (u : ContinuationStrip (selectedCompactRelativeData IU RU bu' bu 0 c)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (P : RetainedCompactSectionConstruction IU RU bu' bu (0,c) j₀ j₁ u δ)
    (hu : u.map = v.map) (hF : P.linearization.IsFredholm)
    (hChart : CompactJointZeroChart P G.vertexConstraint (edgeStage (∅ : Finset E)) v.map)
    (hOnto : Surjective (fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦
      P.sectionMap (x,(0,c))) 0)) :
    let D := fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,c))) 0
    D.index = (fderiv ℝ Q.chart.sectionMap Q.center).index ∧ D.index = 1 := by
  intro D
  have hOld := RetainedBaseProductChoice.isolated_index_one_of_originalLocalPacket
    G φ F aL P₀ hPacket Q hn hq
  suffices h : D.index = 1 from ⟨h.trans hOld.2.symm,h⟩
  let _ : CompleteSpace (StripW1p δ P.reference.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨_,hSmooth,hZero,hD,_⟩ := P.nativeSection
  have hDiff : ContDiffOn ℝ ∞
      (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,c))) P.reference.tube.region :=
    hSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hx ↦ ⟨hx,mem_univ _⟩)
  have hFred : D.IsFredholm := by
    rw [show D = P.linearization from hD.fderiv]
    exact hF
  obtain ⟨N,O,hN,h0,_,hO,_,e,he⟩ := hChart
  let native := fun y : Parameter × C(Square,Target) ↦
    ∃ w : ContinuationStrip (selectedCompactRelativeData IU RU bu' bu y.1.1 y.1.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage (∅ : Finset E)) i.val o.val, w.map = y.2
  let γ := fun a : ℝ ↦ compactStripShift a v.map
  have hγ : Continuous γ :=
    continuous_compactStripShift.comp (continuous_id.prodMk continuous_const)
  have hbase : P.reference.tube.map 0 = v.map := P.reference.map_zero.trans hu
  have hγ0 : γ 0 = P.reference.tube.map 0 := (compactStripShift_zero v.map).trans hbase.symm
  have hsol : ∀ a, native ((0,c),γ a) := by
    intro a
    change ∃ w : ContinuationStrip (selectedCompactRelativeData IU RU bu' bu 0 c)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage (∅ : Finset E)) i.val o.val,
      w.map = compactStripShift a v.map
    rw [selectedCompactRelativeData_identity]
    exact ⟨(v.longitudinalShift a).toContinuation,v.longitudinalShift_map a⟩
  have hfree : ∀ a, γ a = γ 0 → a = 0 := fun a ha ↦
    (v.compactStripShift_eq_self_iff hn a).mp (ha.trans (compactStripShift_zero v.map))
  obtain ⟨W,hW,hvW,hfull⟩ := torus_native_whole_orbit v hn hq
  obtain ⟨hclock,hinv⟩ := torus_native_orbit_clock v hn
  refine torus_fixed_state_index_of_orbit ((0,c) : Parameter) P.sectionMap P.reference.tube.map
    native hN h0 hO e he P.reference.tube.region_isOpen P.reference.tube.zero_mem_region
    hDiff P.reference.tube.continuousOn_map hZero hFred hOnto γ hγ hγ0 hsol hfree hclock hinv
    hW (hbase.symm ▸ hvW) ?_
  intro m hm hnat
  change ∃ w : ContinuationStrip (selectedCompactRelativeData IU RU bu' bu 0 c)
    (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage (∅ : Finset E)) i.val o.val, w.map = m at hnat
  rw [selectedCompactRelativeData_identity] at hnat
  obtain ⟨w,rfl⟩ := hnat
  let a := identityToStrip (input := i) (output := o) w
  have ha : a.map = w.map := identityToStrip_map (input := i) (output := o) w
  rw [← ha]
  exact hfull a (ha.symm ▸ hm)

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.isolated_first_torus_identity_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.isolated_first_torus_identity_index
