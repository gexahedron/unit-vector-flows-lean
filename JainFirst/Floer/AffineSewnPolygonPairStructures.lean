module

public import JainFirst.Floer.AffineMarginPairStructures
public import JainFirst.Floer.AffineMarginPolygonData
public import JainFirst.NativeInterface.V2.AffineMarginSpliceHamiltonianEnds
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds

/-! One actual sewn polygon with its inherited collars and prescribed compatible pair paths. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

section Transport

variable {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
  {C : AffineCutFamily A} {w : Fin (A.contraction.tree.edges + 1)} {j : Fin (A.contraction.tree.arity w + 1)}

/-- An inherited chart retains the prescribed pair structure under the exact cut pullback. -/
theorem AffineFibreEnd.structure_eq_prescribed (B : AffineFibreEnd C w j)
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (P : O × O → StripData form) (r : ℝ) (hr : 0 ≤ r)
    (hChart : B.sourceChart = ((D B.vertex).endChart B.index).deepen r hr)
    (J : ℂ → SmoothAlmostComplexStructure I M)
    (hJ : ∀ z ∈ C.region B.vertex,
      J ((A.gauge B.vertex).toFun z) = (D B.vertex).complexStructure z)
    (hD : let S := endHalfStrip (decide (B.index = 0))
      let G := (D B.vertex).endChart B.index
      ∀ q ∈ S, ∀ x, ((D B.vertex).complexStructure (G.toFun q)).toEndomorphism x =
        (P (T.punctureLabels B.vertex B.index)).complexStructure.tangentEndomorphism (q.2, x)) :
    ∀ q ∈ endHalfStrip (decide (j = 0)), ∀ x,
      (J (B.chart.toFun q)).toEndomorphism x =
        (P (A.contraction.tree.punctureLabels w j)).complexStructure.tangentEndomorphism (q.2, x) := by
  intro q hq x
  have hqS : q ∈ endHalfStrip (decide (B.index = 0)) := (decide_eq_decide.mpr B.direction).symm ▸ hq
  rw [B.chart_apply, hJ _ (B.source_in_cut hqS), hChart, StripLikeEnd.deepen_apply, ← B.labels]
  have h := hD _ (StripLikeEnd.lengthShift_mem hr hqS) x
  rwa [StripLikeEnd.lengthShift_snd] at h

end Transport

variable [FiniteDimensional ℝ E] {J₀ : SmoothAlmostComplexStructure I M}

/-- The literal positive affine splice admits actual polygon data with all the exact inherited
pair Hamiltonians and structures, and the common prescribed structure on every boundary side. -/
theorem exists_marginSewnPolygonWithPairStructures (T : DomainTree O) (hT : T.Valid)
    (a : Fin T.edges) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (R : ∀ v, AffineEndRadii (T.domain v) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v)))
    (P : O × O → StripData form) (h₀ : form.Compatible J₀)
    (hP₀ : ∀ l x, (P l).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x)
    (hP₁ : ∀ l x, (P l).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hRoot : outerRadius (T.domain (T.parent a)) (T.slot a) r +
      innerRadius (T.domain (T.parent a)) (T.slot a) r ≤ (R (T.parent a)).input (T.slot a))
    (hChild : ∀ j, 2 * (R a.succ).input j ≤ childInputMargin (T.domain (T.parent a)) (T.domain a.succ)
      (T.slot a) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ))) :
    let A := T.singleAffineContraction hT a r hr (hr'.trans (by norm_num))
    let C := T.singleAffineMarginCutFamily hT a r hr hr'
    let w := A.contraction.vertex (T.parent a)
    let d := A.contraction.tree.domain w
    ∃ (D : PolygonData d form) (B : ∀ j, AffineFibreEnd C w j),
      (∀ j, D.endChart j = (B j).chart ∧ (B j).chart.toFun '' endHalfStrip (decide (j = 0)) ⊆
        C.exclusiveImage (B j).vertex) ∧
      (∀ j, let U := endHalfStrip (decide (j = 0))
        let Q := P (A.contraction.tree.punctureLabels w j)
        let G := D.endChart j
        ∀ q ∈ U, ∀ x,
          (∀ v : ℝ × ℝ, D.hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun U q v) =
            v.2 * Q.hamiltonian (q.2, x)) ∧
          (D.complexStructure (G.toFun q)).toEndomorphism x = Q.complexStructure.tangentEndomorphism (q.2, x)) ∧
      ∀ j z, z ∈ d.side j → D.complexStructure z = J₀ ∧ ∀ x, D.hamiltonianForm z x (Complex.I * z) = 0 := by
  let A := singleAt T hT a r hr hr'
  let C := T.singleAffineMarginCutFamily hT a r hr hr'
  let w := A.contraction.vertex (T.parent a)
  let d := T.domain (T.parent a)
  let e := T.domain a.succ
  let i := T.slot a
  let hc := childArity_pos hT a
  let S := A.contraction.tree.domain w
  let Q (v : Fin (T.edges + 1)) := P ∘ T.punctureLabels v
  let Dsrc (v : Fin (T.edges + 1)) := (R v).polygonDataWithPairStructures (Q v) h₀
  let K := marginSewnHamiltonianForm d e i hc r hr (R (T.parent a)) (R a.succ)
    (Q (T.parent a)) (Q a.succ) J₀ h₀
  let J := marginSewnPairStructure d e i hc (R (T.parent a)) (R a.succ) (Q (T.parent a)) (Q a.succ) h₀ r
  have hPair : Q a.succ 0 = Q (T.parent a) i.succ := congrArg P (nodalInput_labels hT a).symm
  have hSurface : S.surface = (mergedDomain d e i hc r hr (hr'.trans (by norm_num))).surface :=
    singleSurface_parent T hT a r hr hr'
  have hPull (v : {v // A.contraction.vertex v = w}) (z : ℂ) (hz : z ∈ C.region v.val) :
      (∀ x τ, K ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z τ) =
        (Dsrc v.val).hamiltonianForm z x τ) ∧
      J ((A.gauge v.val).toFun z) = (Dsrc v.val).complexStructure z := by
    obtain ⟨v, hv⟩ := v
    change contractVertex hT a v = contractVertex hT a (T.parent a) at hv
    rcases (contractVertex_eq_iff hT a _ _).mp hv with he | ⟨_, he⟩ | ⟨he, _⟩
    · subst v
      change z ∈ (T.singleAffineMarginCutFamily hT a r hr hr').region (T.parent a) at hz
      rw [singleAffineMarginCutFamily_region_parent] at hz
      have hg : A.gauge (T.parent a) = outputFrame d := by
        change sewnGauge hT a r hr (T.parent a) = _
        rw [sewnGauge, ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
      change (∀ x τ, K ((A.gauge (T.parent a)).toFun z) x
          (fderivWithin ℝ (A.gauge (T.parent a)).toFun closedDisc z τ) = (Dsrc (T.parent a)).hamiltonianForm z x τ) ∧
        J ((A.gauge (T.parent a)).toFun z) = (Dsrc (T.parent a)).complexStructure z
      rw [hg]
      refine ⟨fun x τ ↦ ?_, marginSewnPairStructure_root d e i hc _ _ _ _ h₀ r hr hr' hChild hz⟩
      dsimp only [Dsrc]
      rw [AffineEndRadii.polygonDataWithPairStructures_form]
      exact marginSewnHamiltonianForm_root d e i hc r hr hr' _ _ _ _ J₀ h₀ hPair hChild hz x τ
    · exact ((hT.2.1 a).ne he).elim
    · subst v
      change z ∈ (T.singleAffineMarginCutFamily hT a r hr hr').region a.succ at hz
      rw [singleAffineMarginCutFamily_region_child] at hz
      have hg : A.gauge a.succ = childGauge d e i hc r hr := by
        change sewnGauge hT a r hr a.succ = _
        rw [sewnGauge, ite_eq_left rfl]
      change (∀ x τ, K ((A.gauge a.succ).toFun z) x
          (fderivWithin ℝ (A.gauge a.succ).toFun closedDisc z τ) = (Dsrc a.succ).hamiltonianForm z x τ) ∧
        J ((A.gauge a.succ).toFun z) = (Dsrc a.succ).complexStructure z
      rw [hg]
      refine ⟨fun x τ ↦ ?_, marginSewnPairStructure_child d e i hc _ _ _ _ h₀ r hr hr' hPair hRoot hz⟩
      dsimp only [Dsrc]
      rw [AffineEndRadii.polygonDataWithPairStructures_form]
      exact marginSewnHamiltonianForm_child d e i hc r hr _ _ _ _ J₀ h₀ hRoot hz x τ
  have hI := singleAffineMarginCutFamily_exclusiveInputGerms T hT a r hr hr'
  have hO := singleAffineMarginCutFamily_exclusiveOutputGerms T hT a r hr hr'
  choose B δ hδ hB using fun j ↦ exists_exclusivePrescribedEnd C (fun v ↦ (Dsrc v).endChart) hI hO w j
  have hK_smooth (τ : ℂ) : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : ℂ × M ↦ K q.1 q.2 τ) (S.surface ×ˢ univ) := by
    rw [hSurface]
    exact marginSewnHamiltonianForm_smooth d e i hc r hr hr' _ _ _ _ J₀ h₀ τ
  have hJ_smooth : ContMDiffOn (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2 ((J q.1).toEndomorphism q.2))
        (S.surface ×ˢ univ) := by
    exact (marginSewnPairStructure_smooth d e i hc _ _ _ _ h₀).comp
      ((contMDiff_const (c := r)).prodMk contMDiff_id).contMDiffOn (fun q hq ↦ ⟨hr, hr', hSurface ▸ hq.1⟩)
  let D : PolygonData S form :=
    { hamiltonianReal := fun z x ↦ K z x 1
      hamiltonianImag := fun z x ↦ K z x Complex.I
      smoothReal := hK_smooth 1
      smoothImag := hK_smooth Complex.I
      complexStructure := J
      smoothStructure := hJ_smooth
      compatible := fun z _ ↦ marginSewnPairStructure_compatible d e i hc _ _ _ _ h₀ r z
      endChart := fun j ↦ (B j).chart
      separatedEnds := AffineFibreEnd.pairwise_chart_images B }
  have hForm (z : ℂ) (x : M) : D.hamiltonianForm z x = K z x := by
    ext τ
    rw [PolygonData.hamiltonianForm_apply]
    have h : τ.re • (1 : ℂ) + τ.im • Complex.I = τ := by
      apply Complex.ext <;> simp [Complex.real_smul]
    change τ.re * K z x 1 + τ.im * K z x Complex.I = K z x τ
    conv_rhs => rw [← h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨D, B, fun j ↦ ⟨rfl, (hB j).2.2⟩, ?_, ?_⟩
  · intro j
    dsimp only
    intro q hq x
    let b := B j
    refine ⟨fun τ ↦ ?_, ?_⟩
    · rw [hForm]
      exact b.hamiltonianForm_eq_prescribed Dsrc (fun l ↦ (P l).hamiltonian) (δ j) (hδ j) (hB j).2.1 K
        (fun z hz ↦ (hPull ⟨b.vertex, b.fibre⟩ z hz).1)
        (fun p hp x v ↦ ((R b.vertex).polygonDataWithPairStructures_matchesEnds (Q b.vertex) h₀ b.index hp x).1 v)
        q hq x τ
    · exact b.structure_eq_prescribed Dsrc P (δ j) (hδ j) (hB j).2.1 J
        (fun z hz ↦ (hPull ⟨b.vertex, b.fibre⟩ z hz).2)
        (fun p hp x ↦ ((R b.vertex).polygonDataWithPairStructures_matchesEnds (Q b.vertex) h₀ b.index hp x).2)
        q hq x
  · intro j z hz
    have hS : z ∈ (mergedDomain d e i hc r hr (hr'.trans (by norm_num))).surface :=
      hSurface ▸ S.side_subset_surface j hz
    have hb : z ∈ discBoundary := by
      obtain ⟨θ, _, rfl⟩ := hz
      exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
    refine ⟨marginSewnPairStructure_boundary d e i hc _ _ _ _ h₀ r hr hr'
      (fun k ↦ hP₀ _) (fun k ↦ hP₁ _) (fun k ↦ hP₀ _) (fun k ↦ hP₁ _) hS hb, fun x ↦ ?_⟩
    rw [hForm]
    exact marginSewnHamiltonianForm_zeroBoundary d e i hc r hr hr' _ _ _ _ J₀ h₀ hS hb x

end JainFirst.NativeInterface.V2.DomainTree

