module

public import JainFirst.Pairwise.NativeStageDegreeArea
public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.EquatorDisc
import all JainFirst.Pairwise.NativeStageDegreeArea
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.CliffordSmithBridge
import all TauCeti.Topology.Category.TopPair

/-!
# Full hemisphere insertion classes on the original intermediate graph stage

One inactive dart varies through the actual round sphere and all other darts
stay at their given graph-stage point. The literal insertion and projection
are maps of the original pairs. Moving the complementary point through the
actual stage gives a pair homotopy, preserving the entire relative homology
map. The resulting hemisphere class therefore does not depend on that point.

These are full integral class statements. No native Maslov calibration or
completed analytic disc chart is assumed or inferred.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped Topology

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [DecidableEq E]

/-- Insert one actual equator sphere into an inactive original dart. -/
def graphStageEquatorFactor (s : Finset E) (e : E) (he : e ∉ s) (b : Bool)
    (p : edgeStage s) : equatorSpherePair ⟶ stagePair s := by
  let f : C(OnePoint ℂ, Dart E → UnitSphere) :=
    ⟨fun q ↦ Function.update p.val (e, b) (OnePoint.homeomorphSphere q), by
      apply continuous_pi
      intro d
      by_cases hd : d = (e, b)
      · subst d
        simpa only [Function.update_self] using OnePoint.homeomorphSphere.continuous
      · simpa only [Function.update_of_ne hd] using
          (continuous_const : Continuous (fun _ : OnePoint ℂ ↦ p.val d))⟩
  apply TopPair.ofSubsetMap (TopCat.ofHom f)
  intro q hq
  have hq' : (OnePoint.homeomorphSphere q : Vec3) 2 = 0 := by
    rcases hq with ⟨w, rfl⟩
    rw [OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe]
    change (1 + Complex.normSq (w : ℂ))⁻¹ * (Complex.normSq (w : ℂ) - 1) = 0
    simp [Complex.normSq_eq_norm_sq]
  change Function.update p.val (e, b) (OnePoint.homeomorphSphere q) ∈ edgeStage s
  intro a
  by_cases ha : a = e
  · subst a
    rw [ite_eq_right he]
    intro k
    by_cases hk : k = b
    · subst k
      simpa only [Function.update_self] using hq'
    · rw [Function.update_of_ne (by simp [hk])]
      have hp : ∀ k, (p.val (e, k) : Vec3) 2 = 0 := by
        simpa only [ite_eq_right he] using p.property e
      exact hp k
  · have h₀ : (a, false) ≠ (e, b) := fun h ↦ ha (congrArg Prod.fst h)
    have h₁ : (a, true) ≠ (e, b) := fun h ↦ ha (congrArg Prod.fst h)
    by_cases hs : a ∈ s
    · simpa only [ite_eq_left hs, Function.update_of_ne h₀,
        Function.update_of_ne h₁] using p.property a
    · rw [ite_eq_right hs]
      intro k
      rw [Function.update_of_ne (fun h ↦ ha (congrArg Prod.fst h))]
      have hp : ∀ k, (p.val (a, k) : Vec3) 2 = 0 := by
        simpa only [ite_eq_right hs] using p.property a
      exact hp k

/-- The ambient insertion is the literal update of the original dart map. -/
@[simp] theorem graphStageEquatorFactor_apply (s : Finset E) (e : E) (he : e ∉ s)
    (b : Bool) (p : edgeStage s) (q : OnePoint ℂ) :
    TopPair.Hom.fst (graphStageEquatorFactor s e he b p) q =
      Function.update p.val (e, b) (OnePoint.homeomorphSphere q) := by
  simp only [graphStageEquatorFactor, TopPair.ofSubsetMap_fst]
  exact TopCat.ofHom_apply _ q

/-- Reading the same inactive coordinate recovers the original equator pair. -/
theorem graphStageEquatorFactor_comp_projection (s : Finset E) (e : E) (he : e ∉ s)
    (b : Bool) (p : edgeStage s) :
    graphStageEquatorFactor s e he b p ≫ stageEquatorPairMap s e he b =
      𝟙 equatorSpherePair := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro q
  rw [TopPair.Hom.fst_comp, TopCat.comp_app]
  change OnePoint.homeomorphSphere.symm
    (Function.update p.val (e, b) (OnePoint.homeomorphSphere q) (e, b)) = q
  rw [Function.update_self, OnePoint.homeomorphSphere.symm_apply_apply]

/-- Both the original complementary point and moving sphere coordinate vary
continuously in the actual finite graph product. -/
theorem continuous_graphStageEquatorFactor_uncurry (s : Finset E) (e : E)
    (he : e ∉ s) (b : Bool) :
    Continuous (fun q : edgeStage s × OnePoint ℂ ↦
      TopPair.Hom.fst (graphStageEquatorFactor s e he b q.1) q.2) := by
  apply continuous_pi
  intro d
  by_cases hd : d = (e, b)
  · subst d
    simpa only [graphStageEquatorFactor_apply, Function.update_self, Function.comp_def] using
      OnePoint.homeomorphSphere.continuous.comp continuous_snd
  · simpa only [graphStageEquatorFactor_apply, Function.update_of_ne hd, Function.comp_def] using
      (continuous_apply d).comp (continuous_subtype_val.comp continuous_fst)

/-- A path in the literal stage preserves the whole relative homology map. -/
theorem graphStageEquatorFactor_homologyMap_eq_of_path (s : Finset E) (e : E)
    (he : e ∉ s) (b : Bool) {p q : edgeStage s} (γ : Path p q) (n : ℕ) :
    TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ n =
      TopPair.singularHomologyMap (graphStageEquatorFactor s e he b q) Zₘ n := by
  let f (r : edgeStage s) := TopPair.Hom.fst (graphStageEquatorFactor s e he b r)
  let H : (f p).hom.Homotopy (f q).hom :=
    { toFun := fun z ↦ f (γ z.1) z.2
      continuous_toFun := (continuous_graphStageEquatorFactor_uncurry s e he b).comp
        ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x ↦ congrArg (fun r ↦ f r x) γ.source
      map_one_left := fun x ↦ congrArg (fun r ↦ f r x) γ.target }
  have hH (t : unitInterval) (x : OnePoint ℂ) (hx : x ∈ sphereEquator) :
      H (t, x) ∈ edgeStage s :=
    (TopPair.Hom.snd (graphStageEquatorFactor s e he b (γ t)) ⟨x, hx⟩).property
  exact (TopPair.ofSubsetHomotopy
    (X := TopCat.of (OnePoint ℂ)) (Y := TopCat.of (Dart E → UnitSphere))
    (B := sphereEquator) (B' := edgeStage s) H hH).congr_singularHomologyMap Zₘ n

/-- Every choice of the constant complementary stage coordinates gives the
same full integral relative homology map. -/
theorem graphStageEquatorFactor_homologyMap_eq [Fintype E] (s : Finset E) (e : E)
    (he : e ∉ s) (b : Bool) (p q : edgeStage s) (n : ℕ) :
    TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ n =
      TopPair.singularHomologyMap (graphStageEquatorFactor s e he b q) Zₘ n := by
  let : PathConnectedSpace UnitSphere :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (E := Vec3)
      (by rw [← Module.finrank_eq_rank]; norm_num [Vec3]) 0
      (zero_le_one : (0 : ℝ) ≤ 1))
  have hi := ((contMDiff_nativeStageParam s).continuous.isClosedEmbedding
    (injective_nativeStageParam s)).isEmbedding
  let h := hi.toHomeomorph.trans (Homeomorph.setCongr (range_nativeStageParam s))
  let : PathConnectedSpace (edgeStage s) := h.pathConnectedSpace
  exact graphStageEquatorFactor_homologyMap_eq_of_path s e he b
    (Joined.somePath (PathConnectedSpace.joined p q)) n

/-- The entire original stage class of the indicated hemisphere insertion. -/
abbrev graphStageDiscClass (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (p : edgeStage s) : ↥((stagePair s).singularHomology Zₘ 2) :=
  TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ 2
    (EquatorDisc.standard k 1).relClass

/-- Moving the constant complementary coordinates changes no full class. -/
theorem graphStageDiscClass_eq [Fintype E] (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (p q : edgeStage s) :
    graphStageDiscClass s e he b k p = graphStageDiscClass s e he b k q :=
  ConcreteCategory.congr_hom (graphStageEquatorFactor_homologyMap_eq s e he b p q 2) _

/-- The active equator projection retains its actual standard hemisphere class. -/
theorem graphStageDiscClass_projection (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (p : edgeStage s) :
    TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2
      (graphStageDiscClass s e he b k p) = (EquatorDisc.standard k 1).relClass := by
  change (TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ 2 ≫
    TopPair.singularHomologyMap (stageEquatorPairMap s e he b) Zₘ 2) _ = _
  rw [← TopPair.singularHomologyMap_comp, graphStageEquatorFactor_comp_projection,
    TopPair.singularHomologyMap_id]
  rfl

end JainFirst.Floer.V4
