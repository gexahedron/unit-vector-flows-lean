module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBoundaryTree
public import JainFirst.Floer.StableDiscs
public import JainFirst.J0TriangleSphereArea
import all JainFirst.J0TriangleSphereArea
import all JainFirst.RelativeAreaValues
import all JainFirst.TrineRelativeArea

/-!
# Stable first-entry trees in the product triangle

The parametrized source uses the existing native disc-and-sphere tree, with a
second boundary mark and the two actual half-trajectories. At Maslov index two
the stable source reduces to one disc. The energy identity uses the precise
integral relative class attached to every component by the native tree.
-/

public noncomputable section

open CategoryTheory Filter Function HomologicalComplex Set TauCeti
open JainFirst.Floer
open scoped BigOperators Classical ContDiff Manifold Simplicial Topology TauCeti.ComplexManifold

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree

open FirstUnaryCarrier MorseCarriers
open FirstUnaryBoundaryTree (flagCount edgeVertex)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

abbrev Component := StableDiscComponent (I := triangleModel) triangle triangleProductStructure
abbrev NativeTree := MarkedDiscTree (I := triangleModel) triangle triangleProductStructure

/-- The affine integral of the actual sphere measures its exact native component class. -/
theorem sphere_area_eq_relativeArea (u : HolomorphicSphere triangleProductStructure) :
    u.area trineProductForm = trineRelativeArea (StableDiscComponent.sphere (L := triangle) u).relClass := by
  obtain ⟨z, hzclass, hzarea⟩ := exists_smoothSphereCycle_area
  have hf : ContMDiff (𝓡 2) Iℂ ∞ roundRiemannSphere.symm :=
    roundRiemannSphere.symm.contMDiff.of_le (by simp)
  let G := SSet.chainComplexMap (smoothSingularSubcomplexMap roundRiemannSphere.symm hf) Zₘ
  let w := cyclesMap G 2 z
  have hinv : mpullback (𝓡 2) Iℂ roundRiemannSphere.symm
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val) = sphereAreaForm.val := by
    rw [← SmoothForm.smul_toRoughForm, ← mpullback_roundRiemannSphere_sphereAreaForm,
      ← mpullback_comp (roundRiemannSphere.symm.mdifferentiable (by simp))
        (roundRiemannSphere.mdifferentiable (by simp)),
      show (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘ roundRiemannSphere.symm = _root_.id
        from funext roundRiemannSphere.apply_symm_apply, mpullback_id]
  have hw : integrationIntCochain OnePoint.fubiniStudyForm.val
      ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 w) = 1 := by
    apply mul_left_cancel₀ (show (4 * Real.pi : ℝ) ≠ 0 by positivity)
    rw [mul_one, ← SphereAreaComparison.integration_smul]
    change integrationIntCochain ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)
      ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 (cyclesMap G 2 z)) = _
    rw [moduleCat_iCycles_cyclesMap_apply, ← ModuleCat.comp_apply,
      integrationIntCochain_naturality hf, hinv]
    exact hzarea
  let f : C(UnitSphere, TrineProduct) := ⟨u.val ∘ roundRiemannSphere.symm,
    (u.property.1.comp hf).continuous⟩
  let a := ContinuousMap.singularHomologyMap ℤ 2 f orientedSphereClass
  have hperiod := relativeArea_singularHomologyπ_map_of_smooth_cycle
    contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel (u.property.1.comp hf) z
  rw [hzclass] at hperiod
  change trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom a) = _ at hperiod
  have hf' : (⟨fun x ↦ u.val (OnePoint.homeomorphSphere.symm x),
        u.property.1.continuous.comp OnePoint.homeomorphSphere.symm.continuous⟩ :
        C(UnitSphere, TrineProduct)) = f := by
    apply ContinuousMap.ext
    intro x
    exact (congrArg u.val (roundRiemannSphere_symm_apply x)).symm
  have hfclass : trineRelativeArea (StableDiscComponent.sphere (L := triangle) u).relClass =
      integrationIntCochain (mpullback (𝓡 2) triangleModel
        (u.val ∘ roundRiemannSphere.symm) trineProductForm.val)
        ((Cₘ (𝓡 2) UnitSphere).iCycles 2 z) := by
    change trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨_, _⟩ orientedSphereClass)) = _
    rw [hf']
    exact hperiod
  let φ := SmoothForm.mpullback u.val u.property.1 trineProductForm
  have hφ : φ.val = mpullback Iℂ triangleModel u.val trineProductForm.val :=
    SmoothForm.coe_mpullback _ _ _
  rw [HolomorphicSphere.area, ← SphereAreaComparison.integral_eq_affine_area
    trineProductForm u.property.1, ← hφ, SphereAreaComparison.integral_eq_cycle w hw,
    hfclass, hφ]
  change integrationIntCochain (mpullback Iℂ triangleModel u.val trineProductForm.val)
    ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 (cyclesMap G 2 z)) = _
  rw [moduleCat_iCycles_cyclesMap_apply, ← ModuleCat.comp_apply,
    integrationIntCochain_naturality hf,
    ← mpullback_comp (hf.mdifferentiable (by simp)) (u.property.1.mdifferentiable (by simp))]

/-- The native stable-area sum evaluates the native integral relative class. -/
theorem energy_eq_relativeArea (T : NativeTree) :
    T.energy trineProductForm = trineRelativeArea T.relClass := by
  rw [MarkedDiscTree.energy, MarkedDiscTree.relClass, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  cases T.component v with
  | disc d => exact j0R4_triangleDisc_area_eq_relativeArea d.val
  | sphere u => exact sphere_area_eq_relativeArea u

private theorem sphere_area_zero_of_constant (u : HolomorphicSphere triangleProductStructure)
    (h : ∀ x y, u.val x = u.val y) : u.area trineProductForm = 0 := by
  have hconst : (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) = fun _ ↦ u.val OnePoint.infty :=
    funext fun w ↦ h _ _
  rw [HolomorphicSphere.area, hconst]
  calc
    _ = ∫ _ : ℂ, (0 : ℝ) := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [boundaryAreaDensity, mfderivWithin_const]
      exact SmoothBundleForm.eval₂_zero_left trineProductForm (u.val OnePoint.infty) 0
    _ = 0 := by simp

private theorem component_area_nonneg (v : Component) : 0 ≤ v.area trineProductForm := by
  cases v with
  | disc d => exact d.area_nonneg triangleProductStructure_tames
  | sphere u =>
    change 0 ≤ u.area trineProductForm
    by_cases hu : ∃ x y, u.val x ≠ u.val y
    · exact (triangleProduct_sphere_area_pos u hu).le
    · push Not at hu
      rw [sphere_area_zero_of_constant u hu]

private theorem sphere_constant_of_energy_le (T : NativeTree)
    (henergy : T.energy trineProductForm ≤ 2 * Real.pi) {v} {u}
    (hu : T.component v = .sphere u) : ∀ x y, u.val x = u.val y := by
  intro x y
  by_contra hxy
  have hle : (T.component v).area trineProductForm ≤ T.energy trineProductForm :=
    Finset.single_le_sum (fun j _ ↦ component_area_nonneg (T.component j)) (Finset.mem_univ v)
  rw [hu] at hle
  exact (not_lt_of_ge (hle.trans henergy)) (triangleProduct_two_pi_lt_sphere_area u ⟨x, y, hxy⟩)

/-- The second outer mark and ray on the native rooted disc-and-sphere tree. The native
first mark is the output. Stability counts both outer marks. -/
structure Tree where
  tree : NativeTree
  inputVertex : Fin (tree.nodes + 1)
  inputMark : (tree.component inputVertex).boundary
  input_distinct_flags : ∀ e : FirstUnaryBoundaryTree.EdgeFlag tree.nodes,
    edgeVertex tree.parent e = inputVertex → (tree.flag e : OnePoint ℂ) ≠ inputMark
  marks_distinct : tree.markedVertex = inputVertex → (tree.mark : OnePoint ℂ) ≠ inputMark
  stable : ∀ v, (∃ x, ∀ z ∈ (tree.component v).source, (tree.component v).toFun z = x) →
    3 ≤ (if v = tree.markedVertex then 1 else 0) + (if v = inputVertex then 1 else 0) +
      ∑ e : FirstUnaryBoundaryTree.EdgeFlag tree.nodes,
        if edgeVertex tree.parent e = v then
          if (tree.component v).boundary.Nonempty ∧
            (tree.flag e : OnePoint ℂ) ∉ (tree.component v).boundary then 2 else 1
        else 0
  output : BackwardEdge trineShearMorseField tree.eval (trineShearMorsePoint 0)
  input : ForwardEdge trineShearMorseField
    ⟨(tree.component inputVertex).toFun inputMark,
      (tree.component inputVertex).eval_mem inputMark.property⟩ (trineShearMorsePoint 1)

private theorem boundary_nonempty (d : TrineDisc) :
    (StableDiscComponent.disc d).boundary.Nonempty := by
  refine ⟨((1 : ℂ) : OnePoint ℂ), (1 : ℂ), ?_, rfl⟩
  simp

namespace Tree

variable (U : Tree)

/-- A stable sphere branch must carry positive energy. A terminal sphere has one nodal flag
and neither boundary mark, so a tree of constant spheres cannot be stable. -/
theorem no_sphere_of_energy_le (henergy : U.tree.energy trineProductForm ≤ 2 * Real.pi) :
    ∀ v u, U.tree.component v ≠ .sphere u := by
  classical
  let T := U.tree
  let S := (Finset.univ : Finset (Fin (T.nodes + 1))).filter
    (fun v ↦ ∃ u, T.component v = .sphere u)
  intro v₀ u₀ hv₀
  have hS : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hv₀⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S Fin.val hS
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
  have hb : (T.component v).boundary = ∅ := by rw [hu, StableDiscComponent.boundary]
  have hvroot : v ≠ 0 := by
    intro h
    have hnon := T.root_disc
    rw [← h, hb] at hnon
    exact hnon.ne_empty rfl
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hvroot
  have hleaf (k : Fin T.nodes) : T.parent k ≠ v := by
    intro hk
    have hks : ∃ s, T.component k.succ = .sphere s := by
      cases h : T.component k.succ with
      | sphere s => exact ⟨s, rfl⟩
      | disc d =>
        have hnb : (T.component k.succ).boundary.Nonempty := h.symm ▸ boundary_nonempty d
        have hp := (T.boundary_iff k).2 (T.disc_attaches_at_boundary k hnb)
        rw [hk, hb] at hp
        exact hp.elim
    have hkS : k.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩
    have hlt : v.val < k.succ.val := hk ▸ T.parent_lt k
    exact (not_lt_of_ge (hmax k.succ hkS)) hlt
  have hout : v ≠ T.markedVertex := by
    intro h
    have hx : (T.component T.markedVertex).boundary.Nonempty := ⟨T.mark.val, T.mark.property⟩
    rw [← h, hb] at hx
    exact hx.ne_empty rfl
  have hin : v ≠ U.inputVertex := by
    intro h
    have hx : (T.component U.inputVertex).boundary.Nonempty := ⟨U.inputMark.val, U.inputMark.property⟩
    rw [← h, hb] at hx
    exact hx.ne_empty rfl
  have hconst : ∃ x, ∀ z ∈ (T.component v).source, (T.component v).toFun z = x := by
    rw [hu]
    exact ⟨u.val OnePoint.infty, fun z _ ↦ sphere_constant_of_energy_le T henergy hu z _⟩
  have hstable := U.stable v hconst
  change 3 ≤ (if v = T.markedVertex then 1 else 0) + (if v = U.inputVertex then 1 else 0) +
    ∑ e : FirstUnaryBoundaryTree.EdgeFlag T.nodes,
      if edgeVertex T.parent e = v then
        if (T.component v).boundary.Nonempty ∧
          (T.flag e : OnePoint ℂ) ∉ (T.component v).boundary then 2 else 1
      else 0 at hstable
  have hempty : ¬ (T.component v).boundary.Nonempty := by simp [hb]
  simp only [hout, hin, ite_false, zero_add, hempty, false_and] at hstable
  have hflag : (∑ e : FirstUnaryBoundaryTree.EdgeFlag T.nodes,
    if edgeVertex T.parent e = v then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single (Sum.inr j)]
    · simp [edgeVertex, hj]
    · intro e _ he
      cases e with
      | inl k => simp [edgeVertex, hleaf k]
      | inr k =>
        have hneq : k.succ ≠ v := fun h ↦ he (congrArg Sum.inr (Fin.succ_injective _ (h.trans hj.symm)))
        simp [edgeVertex, hneq]
    · simp
  omega

/-- At total Maslov index two every actual component is a disc, including on a putative
stable limit with sphere branches. -/
theorem exists_disc_components (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    ∀ v, ∃ d : TrineDisc, U.tree.component v = .disc d := by
  have hE : U.tree.energy trineProductForm ≤ 2 * Real.pi := by
    rw [energy_eq_relativeArea, trineRelativeArea_eq_pi_mul_maslov, hμ]
    norm_num [mul_comm]
  intro v
  cases h : U.tree.component v with
  | disc d => exact ⟨d, rfl⟩
  | sphere u => exact (U.no_sphere_of_energy_le hE v u h).elim

private def markedVertex (a : Fin 2) : Fin (U.tree.nodes + 1) :=
  Fin.cases U.tree.markedVertex (fun _ ↦ U.inputVertex) a

private def nativeMark (a : Fin 2) : (U.tree.component (U.markedVertex a)).boundary :=
  Fin.cases (motive := fun a ↦ (U.tree.component (U.markedVertex a)).boundary)
    U.tree.mark (fun _ ↦ U.inputMark) a

private theorem flag_mem_boundary_of_discs (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) (e : FirstUnaryBoundaryTree.EdgeFlag U.tree.nodes) :
    (U.tree.flag e : OnePoint ℂ) ∈ (U.tree.component (edgeVertex U.tree.parent e)).boundary := by
  have h (j : Fin U.tree.nodes) := U.tree.disc_attaches_at_boundary j
    ((hd j.succ).symm ▸ boundary_nonempty (d j.succ))
  rcases e with j | j
  · exact (U.tree.boundary_iff j).2 (h j)
  · exact h j

private def boundaryPoint {p : OnePoint ℂ} (hp : p ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary) :
    discBoundary := ⟨hp.choose, hp.choose_spec.1⟩

private theorem coe_boundaryPoint {p : OnePoint ℂ}
    (hp : p ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary) :
    ((boundaryPoint hp : ℂ) : OnePoint ℂ) = p := hp.choose_spec.2

private theorem boundary_mem_of_disc {c : Component} {d : TrineDisc} {p : OnePoint ℂ}
    (hd : c = .disc d) (hp : p ∈ c.boundary) :
    p ∈ (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary := by
  rw [hd] at hp
  exact hp

private theorem toFun_eq_disc {c : Component} {d : TrineDisc} (hd : c = .disc d) (p : ℂ) :
    c.toFun (p : OnePoint ℂ) = d.val p := by
  cases hd
  rfl

private theorem nativeMark_distinct (a b : Fin 2) (hv : U.markedVertex a = U.markedVertex b)
    (hp : (U.nativeMark a : OnePoint ℂ) = U.nativeMark b) : a = b := by
  fin_cases a <;> fin_cases b
  · rfl
  · exact (U.marks_distinct hv hp).elim
  · exact (U.marks_distinct hv.symm hp.symm).elim
  · rfl

private theorem nativeMark_flag_distinct (a : Fin 2) (e : FirstUnaryBoundaryTree.EdgeFlag U.tree.nodes)
    (hv : U.markedVertex a = edgeVertex U.tree.parent e) :
    (U.nativeMark a : OnePoint ℂ) ≠ U.tree.flag e := by
  fin_cases a
  · exact Ne.symm (U.tree.mark_distinct e hv.symm)
  · exact Ne.symm (U.input_distinct_flags e hv.symm)

private def boundaryTree (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) :
    FirstUnaryBoundaryTree.Tree U.tree.nodes := by
  let f (e : FirstUnaryBoundaryTree.EdgeFlag U.tree.nodes) :=
    boundaryPoint (boundary_mem_of_disc (hd _) (U.flag_mem_boundary_of_discs d hd e))
  have hf (e : FirstUnaryBoundaryTree.EdgeFlag U.tree.nodes) :
      ((f e : ℂ) : OnePoint ℂ) = U.tree.flag e := coe_boundaryPoint _
  let m (a : Fin 2) := boundaryPoint (boundary_mem_of_disc (hd _) (U.nativeMark a).property)
  have hm (a : Fin 2) : ((m a : ℂ) : OnePoint ℂ) = U.nativeMark a := coe_boundaryPoint _
  have heFlag (e : FirstUnaryBoundaryTree.EdgeFlag U.tree.nodes) :
      (d (edgeVertex U.tree.parent e)).val (f e) =
        (U.tree.component (edgeVertex U.tree.parent e)).toFun (U.tree.flag e) := by
    exact (toFun_eq_disc (hd _) _).symm.trans (congrArg _ (hf e))
  have heMark (a : Fin 2) : (d (U.markedVertex a)).val.eval (m a) =
      ⟨(U.tree.component (U.markedVertex a)).toFun (U.nativeMark a),
        (U.tree.component (U.markedVertex a)).eval_mem (U.nativeMark a).property⟩ := by
    apply Subtype.ext
    change (d (U.markedVertex a)).val (m a) = _
    exact (toFun_eq_disc (hd _) _).symm.trans (congrArg _ (hm a))
  refine ⟨d, U.tree.parent, U.tree.parent_lt, f, ?_, ?_, U.markedVertex, m, ?_, ?_, ?_, ?_, ?_⟩
  · intro e g hv hp
    apply U.tree.distinct e g hv
    rw [← hf e, ← hf g, hp]
  · intro j
    apply Subtype.ext
    change (d (edgeVertex U.tree.parent (.inl j))).val (f (.inl j)) =
      (d (edgeVertex U.tree.parent (.inr j))).val (f (.inr j))
    exact (heFlag (.inl j)).trans ((U.tree.node_eq j).trans (heFlag (.inr j)).symm)
  · intro a b hv hp
    apply U.nativeMark_distinct a b hv
    rw [← hm a, ← hm b, hp]
  · intro a e hv hp
    apply U.nativeMark_flag_distinct a e hv
    rw [← hm a, ← hf e, hp]
  · intro v hnon
    have hc : ∃ x, ∀ z ∈ (U.tree.component v).source, (U.tree.component v).toFun z = x := by
      rw [hd]
      refine ⟨(d v).val 0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      by_contra hz0
      exact hnon ⟨⟨z, hz⟩, ⟨0, Metric.mem_closedBall_self zero_le_one⟩, hz0⟩
    have h := U.stable v hc
    have hflags : (∑ e : FirstUnaryBoundaryTree.EdgeFlag U.tree.nodes,
        if edgeVertex U.tree.parent e = v then
          if (U.tree.component v).boundary.Nonempty ∧
            (U.tree.flag e : OnePoint ℂ) ∉ (U.tree.component v).boundary then 2 else 1
        else 0) = flagCount (edgeVertex U.tree.parent) v := by
      unfold flagCount
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : edgeVertex U.tree.parent e = v
      · have hb := U.flag_mem_boundary_of_discs d hd e
        rw [he] at hb
        simp [he, hb]
      · simp [he]
    have hmarks : flagCount U.markedVertex v =
        (if v = U.tree.markedVertex then 1 else 0) + (if v = U.inputVertex then 1 else 0) := by
      rw [flagCount, Fin.sum_univ_two]
      change (if U.tree.markedVertex = v then 1 else 0) + (if U.inputVertex = v then 1 else 0) = _
      simp only [eq_comm (a := v)]
    rw [hflags, ← hmarks] at h
    exact h.trans_eq (Nat.add_comm _ _)
  · exact (heMark 0).symm ▸ U.output
  · exact (heMark 1).symm ▸ U.input

private theorem boundaryTree_relClass (d : Fin (U.tree.nodes + 1) → TrineDisc)
    (hd : ∀ v, U.tree.component v = .disc (d v)) :
    (U.boundaryTree d hd).relClass = U.tree.relClass := by
  change (∑ v, (d v).val.relClass) = ∑ v, (U.tree.component v).relClass
  apply Finset.sum_congr rfl
  intro v _
  rw [hd]
  rfl

/-- Reduce a native trine stable tree at Maslov index two to the checked boundary-only
carrier. The projections retain the actual component maps and flags. -/
def toBoundaryTree (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    FirstUnaryBoundaryTree.Tree U.tree.nodes :=
  U.boundaryTree (fun v ↦ (U.exists_disc_components hμ v).choose)
    (fun v ↦ (U.exists_disc_components hμ v).choose_spec)

theorem toBoundaryTree_relClass (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    (U.toBoundaryTree hμ).relClass = U.tree.relClass := U.boundaryTree_relClass _ _

/-- The actual native tree has a single vertex at the first positive index. -/
theorem nodes_eq_zero (hμ : trineRelativeMaslov U.tree.relClass = 2) : U.tree.nodes = 0 :=
  (U.toBoundaryTree hμ).nodes_eq_zero ((U.toBoundaryTree_relClass hμ).symm ▸ hμ)

private theorem vertex_eq_root (h : U.tree.nodes = 0) (v : Fin (U.tree.nodes + 1)) : v = 0 := by
  apply Fin.ext
  have hv : v.val < 1 := v.isLt.trans_le (by omega)
  exact Nat.lt_one_iff.mp hv

private theorem halfTrajectory_curve_transport {s : Set ℝ} {hzero : 0 ∈ s} {F : Filter ℝ}
    {p q x : TrineLevel} (h : p = q)
    (u : HalfTrajectory trineShearMorseField s hzero F p x) :
    (h ▸ u : HalfTrajectory trineShearMorseField s hzero F q x).curve = u.curve := by
  subst q
  rfl

private def recoverRawData (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    {r : Raw U.tree.relClass // U.tree.component 0 = .disc r.disc.map ∧
      (∀ a, ((r.disc.mark a : ℂ) : OnePoint ℂ) = U.nativeMark a) ∧
      r.output.curve = U.output.curve ∧ r.input.curve = U.input.curve} := by
  let d := (U.exists_disc_components hμ 0).choose
  have hd : U.tree.component 0 = .disc d := (U.exists_disc_components hμ 0).choose_spec
  have hr := U.vertex_eq_root (U.nodes_eq_zero hμ)
  have hd' (a : Fin 2) : U.tree.component (U.markedVertex a) = .disc d :=
    (congrArg U.tree.component (hr (U.markedVertex a))).trans hd
  let m (a : Fin 2) := boundaryPoint (boundary_mem_of_disc (hd' a) (U.nativeMark a).property)
  have hm (a : Fin 2) : ((m a : ℂ) : OnePoint ℂ) = U.nativeMark a := coe_boundaryPoint _
  have hclass : d.val.relClass = U.tree.relClass := by
    have hs : (Finset.univ : Finset (Fin (U.tree.nodes + 1))) = {0} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ 0, fun v _ ↦ hr v⟩
    rw [MarkedDiscTree.relClass, hs, Finset.sum_singleton, hd]
    rfl
  let marked : TwoMarkedDisc U.tree.relClass := ⟨d, hclass, ⟨m, fun a b h ↦
    U.nativeMark_distinct a b ((hr _).trans (hr _).symm) ((hm a).symm.trans
      ((congrArg (fun z : discBoundary ↦ (z.val : OnePoint ℂ)) h).trans (hm b)))⟩⟩
  have he (a : Fin 2) : markedEval marked a =
      ⟨(U.tree.component (U.markedVertex a)).toFun (U.nativeMark a),
        (U.tree.component (U.markedVertex a)).eval_mem (U.nativeMark a).property⟩ := by
    apply Subtype.ext
    exact (toFun_eq_disc (hd' a) _).symm.trans (congrArg _ (hm a))
  let r : Raw U.tree.relClass := ⟨marked, (he 0).symm ▸ U.output, (he 1).symm ▸ U.input⟩
  exact ⟨r, hd, hm, halfTrajectory_curve_transport (he 0).symm U.output,
    halfTrajectory_curve_transport (he 1).symm U.input⟩

/-- The surviving actual disc with its two marks and both original outer ray maps. -/
def recoverRaw (hμ : trineRelativeMaslov U.tree.relClass = 2) : Raw U.tree.relClass :=
  (U.recoverRawData hμ).val

theorem recoverRaw_root (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    U.tree.component 0 = .disc (U.recoverRaw hμ).disc.map := (U.recoverRawData hμ).property.1

theorem recoverRaw_marks (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    (((U.recoverRaw hμ).disc.mark 0 : ℂ) : OnePoint ℂ) = U.tree.mark ∧
    (((U.recoverRaw hμ).disc.mark 1 : ℂ) : OnePoint ℂ) = U.inputMark :=
  ⟨(U.recoverRawData hμ).property.2.1 0, (U.recoverRawData hμ).property.2.1 1⟩

theorem recoverRaw_rays (hμ : trineRelativeMaslov U.tree.relClass = 2) :
    (U.recoverRaw hμ).output.curve = U.output.curve ∧
    (U.recoverRaw hμ).input.curve = U.input.curve := (U.recoverRawData hμ).property.2.2

end Tree

/-- A parametrized one-disc pearl gives the one-vertex native stable tree, with the
same map, ordered marks and original half-trajectories. -/
def ofRaw {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) (u : Raw B) :
    Tree := by
  let mark (a : Fin 2) : (StableDiscComponent.disc u.disc.map).boundary :=
    ⟨((u.disc.mark a).val : OnePoint ℂ), (u.disc.mark a).val, (u.disc.mark a).property, rfl⟩
  let noFlags (e : FirstUnaryBoundaryTree.EdgeFlag 0) : False := e.elim Fin.elim0 Fin.elim0
  let T : NativeTree := {
    nodes := 0
    component := fun _ ↦ .disc u.disc.map
    parent := Fin.elim0
    parent_lt := fun i ↦ i.elim0
    flag := fun e ↦ (noFlags e).elim
    distinct := fun e _ _ _ ↦ (noFlags e).elim
    boundary_iff := fun i ↦ i.elim0
    disc_attaches_at_boundary := fun i ↦ i.elim0
    sphere_attaches_at_infty := fun i ↦ i.elim0
    node_eq := fun i ↦ i.elim0
    root_disc := boundary_nonempty u.disc.map
    markedVertex := 0
    mark := mark 0
    mark_distinct := fun e _ ↦ (noFlags e).elim }
  refine ⟨T, 0, mark 1, fun e _ ↦ (noFlags e).elim, ?_, ?_, u.output, u.input⟩
  · intro _ h
    exact (by decide : (0 : Fin 2) ≠ 1)
      (u.disc.mark.injective (Subtype.ext (OnePoint.coe_injective h)))
  · intro v hc
    exfalso
    have hnc : u.disc.map.val.Nonconstant := by
      by_contra h
      have hzero := (triangleDisc_maslov_nonneg_and_zero_iff_constant
        triangleProductStructure_tames u.disc.map).2.mpr h
      rw [u.disc.class_eq, hμ] at hzero
      norm_num at hzero
    obtain ⟨x, hx⟩ := hc
    obtain ⟨z, w, hzw⟩ := hnc
    exact hzw ((hx (z.val : OnePoint ℂ) ⟨z.val, z.property, rfl⟩).trans
      (hx (w.val : OnePoint ℂ) ⟨w.val, w.property, rfl⟩).symm)

theorem ofRaw_relClass {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2)
    (u : Raw B) : (ofRaw hμ u).tree.relClass = B := by
  change (∑ _ : Fin 1, u.disc.map.val.relClass) = B
  rw [Fin.sum_univ_one, u.disc.class_eq]

abbrev ClassTree (B : IntegralTrineRelativeSecondHomology) := {U : Tree // U.tree.relClass = B}

namespace ClassTree

variable {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2)

/-- Recover with the fixed integral label on the class fibre. -/
def recoverRaw (U : ClassTree B) : Raw B :=
  U.property ▸ U.val.recoverRaw (U.property.symm ▸ hμ)

private theorem recoverRaw_root (U : ClassTree B) :
    U.val.tree.component 0 = .disc (recoverRaw hμ U).disc.map := by
  obtain ⟨U, h⟩ := U
  subst B
  exact U.recoverRaw_root hμ

private theorem recoverRaw_marks (U : ClassTree B) :
    (((recoverRaw hμ U).disc.mark 0 : ℂ) : OnePoint ℂ) = U.val.tree.mark ∧
    (((recoverRaw hμ U).disc.mark 1 : ℂ) : OnePoint ℂ) = U.val.inputMark := by
  obtain ⟨U, h⟩ := U
  subst B
  exact U.recoverRaw_marks hμ

private theorem recoverRaw_rays (U : ClassTree B) :
    (recoverRaw hμ U).output.curve = U.val.output.curve ∧
    (recoverRaw hμ U).input.curve = U.val.input.curve := by
  obtain ⟨U, h⟩ := U
  subst B
  exact U.recoverRaw_rays hμ

/-- At the first index the tree reparametrization is the single surviving component's
ordinary physical disc reparametrization. There are no vertices left to permute. -/
def reparametrization : Setoid (ClassTree B) :=
  (Raw.reparametrization B).comap (recoverRaw hμ)

theorem reparametrization_iff (U V : ClassTree B) :
    reparametrization hμ U V ↔
      (recoverRaw hμ U).disc.Reparametrized (recoverRaw hμ V).disc ∧
      U.val.output.curve = V.val.output.curve ∧ U.val.input.curve = V.val.input.curve := by
  change Raw.reparametrization B (recoverRaw hμ U) (recoverRaw hμ V) ↔ _
  rw [Raw.reparametrization_iff, (recoverRaw_rays hμ U).1, (recoverRaw_rays hμ U).2,
    (recoverRaw_rays hμ V).1, (recoverRaw_rays hμ V).2]

private def fromRaw (u : Raw B) : ClassTree B := ⟨ofRaw hμ u, ofRaw_relClass hμ u⟩

private theorem fromRaw_related (u : Raw B) :
    Raw.reparametrization B (recoverRaw hμ (fromRaw hμ u)) u := by
  let U := fromRaw hμ u
  have hdisc : (recoverRaw hμ U).disc.map = u.disc.map := by
    have h := recoverRaw_root hμ U
    change (StableDiscComponent.disc u.disc.map) = .disc (recoverRaw hμ U).disc.map at h
    exact (StableDiscComponent.disc.inj h).symm
  have hmm := recoverRaw_marks hμ U
  change (recoverRaw hμ U).disc.Reparametrized u.disc
  refine ⟨DiscAutomorphism.refl, fun z _ ↦ congrArg (fun d : TrineDisc ↦ d.val z) hdisc, ?_⟩
  intro a
  change ((recoverRaw hμ U).disc.mark a).val = (u.disc.mark a).val
  apply OnePoint.coe_injective
  fin_cases a
  · exact hmm.1
  · exact hmm.2

end ClassTree

abbrev ClassFibre {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) :=
  Quotient (ClassTree.reparametrization hμ)

/-- The stable native source quotient agrees with the actual one-disc quotient in every
Maslov-two class. The inverse inserts the same map and half-rays as a one-vertex tree. -/
def classEquivRaw {B : IntegralTrineRelativeSecondHomology} (hμ : trineRelativeMaslov B = 2) :
    ClassFibre hμ ≃ FirstUnaryCarrier.ClassFibre B := by
  let down : ClassFibre hμ → FirstUnaryCarrier.ClassFibre B :=
    Quotient.lift (fun U ↦ Quotient.mk _ (ClassTree.recoverRaw hμ U))
      (fun _ _ h ↦ Quotient.sound h)
  let up : FirstUnaryCarrier.ClassFibre B → ClassFibre hμ :=
    Quotient.lift (fun u ↦ Quotient.mk _ (ClassTree.fromRaw hμ u)) (by
      intro a b h
      apply Quotient.sound
      have hr := (Raw.reparametrization B).iseqv
      exact hr.trans (ClassTree.fromRaw_related hμ a) (hr.trans h (hr.symm
        (ClassTree.fromRaw_related hμ b))))
  refine ⟨down, up, ?_, ?_⟩
  · intro q
    refine Quotient.inductionOn q fun a ↦ ?_
    apply Quotient.sound
    exact ClassTree.fromRaw_related hμ (ClassTree.recoverRaw hμ a)
  · intro q
    refine Quotient.inductionOn q fun a ↦ ?_
    exact Quotient.sound (ClassTree.fromRaw_related hμ a)

/-- All stable first-entry classes before the diagonal class classification. -/
abbrev Fibre := Σ B : {B : IntegralTrineRelativeSecondHomology // trineRelativeMaslov B = 2},
  ClassFibre B.property

/-- The exhaustive stable fixed-structure carrier has the same actual incidence as the
unbroken one-disc carrier. This records no convergence of pearl strings. -/
def equivIncidence : Fibre ≃ Σ i : Fin 3, Incidence.TwoMarkedIncidenceFibre i :=
  (Equiv.sigmaCongrRight fun B ↦ classEquivRaw B.property).trans allMaslovTwoEquivIncidence

theorem equivIncidence_relClass (U : Fibre) :
    U.1.val = trineDiagonalBasis (equivIncidence U).1 :=
  allMaslovTwoEquivIncidence_class ((Equiv.sigmaCongrRight fun B ↦ classEquivRaw B.property) U)

theorem card_fibre : Nat.card Fibre = 3 := by
  exact (Nat.card_congr ((Equiv.sigmaCongrRight fun B ↦ classEquivRaw B.property).trans
    allMaslovTwoEquiv)).trans FirstUnaryCarrier.card_fibre

end JainFirst.PaperFaithful.Pearl2.FirstUnaryStableTree
