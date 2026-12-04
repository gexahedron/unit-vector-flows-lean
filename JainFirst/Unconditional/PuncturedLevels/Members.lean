module

public import JainFirst.Unconditional.PuncturedLevels.MapClause
public import JainFirst.Unconditional.EquationPassage.ConsumerFit
public import JainFirst.Unconditional.EquationData.ConsumerFit
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-!
# D. Fit for members: a principal vertex with node flags

* `principalEquationPassage_iff`, `exists_memberPassage`, `memberPassage_of_equationPassageAt`: the
  threshold of the fit is a threshold of the action's own member statement. `PrincipalEquationPassage`
  is literally `∀ P, ∃ δ > 0, MemberPassage P δ`, so a consumer obtains `δ` once from
  `principalEquationPassage G φ a F aL P` and uses the same `δ` here and in `ordered-levels` (referee
  finding L2 of the equation-passage report: no second existential threshold is introduced).
* `principalLimit_of_memberPassage`: the member statement for a strip datum equal to `P.data s` with
  the two stage branes given up to equality (the pair datum of a native geometry).
* `levelJetsOff`: for the converted translated strips of a sequence of unary configurations, no
  concentration at level `δ` off `Z` and C⁰ convergence of the level maps on `complexStrip \ Z` give the
  punctured strip jets `StripJetConvergesOff Z`.
* `puncturedPrincipalLevelClauses`: `PuncturedPrincipalLevelClauses` (D).
* `principalLevel_clauses_of_punctured`: the exact statement of `EquationPassage.principalLevel_clauses`
  (`EquationPassage/ConsumerFit.lean:158`, `Z = ∅`) re-proved through the punctured route, with the
  threshold of `principalEquationPassage`.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.PuncturedLevels

open JainFirst.Floer JainFirst.StripCompactness JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.EquationPassage JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.Floer.V4 JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.EquationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}

/-- The action `equation-convergence` is literally the existence of a positive threshold of the member
statement for every member. -/
theorem principalEquationPassage_iff :
    PrincipalEquationPassage G φ a F aL ↔
      ∀ P : OrdinaryStageFamily G φ a F aL, ∃ δ > 0, MemberPassage G φ a F aL P δ :=
  Iff.rfl

/-- The threshold of the action for a member: the `δ` of `principalEquationPassage`. -/
theorem exists_memberPassage (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ > 0, MemberPassage G φ a F aL P δ :=
  principalEquationPassage G φ a F aL P

/-- The threshold of `member_equationPassageAt` is a threshold of the member statement. -/
theorem memberPassage_of_equationPassageAt (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (h : ∀ s : Finset E, EquationPassageAt (P.data s) G.vertexConstraint (edgeStage s) δ) :
    MemberPassage G φ a F aL P δ :=
  fun s x y u c Z hwin ↦ h s x y (fun m ↦ (u m).longitudinalShift (c m)) Z hwin

/-- The member statement for a strip datum equal to `P.data s`, with the two stage branes given up
to equality. -/
theorem principalLimit_of_memberPassage {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hbody : MemberPassage G φ a F aL P δ) (s : Finset E)
    {A : StripData (sphereProductForm (Dart E))} {L₀ L₁ : Set (Dart E → UnitSphere)}
    (hA : A = P.data s) (h₀ : L₀ = G.vertexConstraint) (h₁ : L₁ = edgeStage s)
    {x y : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A x y) (c : ℕ → ℝ) (Z : Finset ℂ)
    (hwin : WindowEnergySmall δ (fun m ↦ (u m).longitudinalShift (c m)) Z)
    (v : ℂ → Dart E → UnitSphere)
    (hv : TendstoLocallyUniformlyOn (fun m ↦ ((u m).longitudinalShift (c m)).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ))) :
    PrincipalLimit A L₀ L₁ (fun m ↦ (u m).longitudinalShift (c m)) Z v := by
  subst hA h₀ h₁
  exact (hbody s x y u c Z hwin).1 v hv

/-- **Punctured jets of a principal level.** For every threshold of the member statement: no
concentration of the converted translated strips at level `δ` off `Z` and locally uniform
convergence of the level maps on `complexStrip \ Z` to any map `F₀` give the punctured strip jets. -/
theorem levelJetsOff {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ}
    (hbody : MemberPassage G φ a F aL P δ) (s : Finset E) {O : Type}
    {L : O → Set (Dart E → UnitSphere)}
    (D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L) {l₀ l₁ : O}
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hpair : D.pairData l₀ l₁ = P.data s) (hL₀ : L l₀ = G.vertexConstraint)
    (hL₁ : L l₁ = edgeStage s) {input output : D.Generators l₀ l₁}
    (u : ℕ → D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ input) output) (c : ℕ → ℝ)
    (Z : Finset ℂ) (F₀ : ℂ → Dart E → UnitSphere)
    (hwin : WindowEnergySmall δ (fun m ↦
      (unaryConfigurationStrip D l₀ l₁ input output hData (u m)).val.longitudinalShift (c m)) Z)
    (hC0 : TendstoLocallyUniformlyOn
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m)) F₀ atTop
      (complexStrip \ (Z : Set ℂ))) :
    StripJetConvergesOff (I := sphereProductModel (Dart E)) Z
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m)) F₀ := by
  set ws : ℕ → Strip (D.pairData l₀ l₁) input output := fun m ↦
    (unaryConfigurationStrip D l₀ l₁ input output hData (u m)).val with hws
  have hlev (m : ℕ) : EqOn (levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      ((ws m).longitudinalShift (c m)).complexMap complexStrip :=
    levelStripMap_eqOn_shift D input output hData (u m) (c m)
  have hval : TendstoLocallyUniformlyOn (fun m ↦ ((ws m).longitudinalShift (c m)).complexMap)
      F₀ atTop (complexStrip \ (Z : Set ℂ)) :=
    hC0.congr fun m z hz ↦ hlev m hz.1
  have hlim := principalLimit_of_memberPassage G φ hbody s hpair hL₀ hL₁ ws c Z hwin F₀ hval
  exact principalJetBridge (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) _ _ _ _ _ _
    _ _ _ _ _ hlim (fun m z hz ↦ hlev m hz.1) (fun _ _ ↦ rfl)

/-- **D (fit for members).** -/
theorem puncturedPrincipalLevelClauses : PuncturedPrincipalLevelClauses G φ a F aL := by
  intro P δ hbody s O L D J l₀ l₁ hData hpair hL₀ hL₁ input output u bb vtx x' z' d' w hv c Z
    hwin hC0 hZ
  have hjet := levelJetsOff G φ hbody s D hData hpair hL₀ hL₁ u c Z _ hwin hC0
  exact ⟨hjet,
    puncturedVertexMapClause (I := sphereProductModel (Dart E)) D J ![l₀, l₁]
      (unaryInputs D l₀ l₁ input) output u bb vtx ![l₀, l₁] x' z' d' w hv c Z hZ hjet,
    puncturedVertexSmoothClause (I := sphereProductModel (Dart E)) D J ![l₀, l₁]
      (unaryInputs D l₀ l₁ input) output u bb vtx ![l₀, l₁] x' z' d' w hv c Z hZ hjet,
    principalVertex_equationConverges P s D J (unaryStripData_of_actualMarkedData D hData) hpair u
      bb vtx d' ⟨x', z', w, hv⟩ c⟩

omit [DecidableEq E] in
/-- With no excluded point the correspondence hypothesis of D holds for every vertex. -/
theorem stripCoord_notMem_empty (d' : PolygonDomain 1) (Λ : Set (OnePoint ℂ)) :
    ∀ q ∈ d'.surface, (q : OnePoint ℂ) ∈ Λ → stripCoordC d' q ∉ ((∅ : Finset ℂ) : Set ℂ) :=
  fun _ _ _ h ↦ by
    rw [Finset.coe_empty] at h
    exact h

/-- **Z = ∅.** The exact statement of `EquationPassage.principalLevel_clauses`
(`EquationPassage/ConsumerFit.lean:158`), re-proved through the punctured route (the map clause on the
whole source from `puncturedMapClause` with `Λ = coe '' v₀.surface`), with the threshold of
`principalEquationPassage`. -/
theorem principalLevel_clauses_of_punctured (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ > 0, ∀ (s : Finset E) {O : Type} {L : O → Set (Dart E → UnitSphere)}
      (D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L)
      (J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
      {l₀ l₁ : O}
      (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
        ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
          explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
      (_hpair : D.pairData l₀ l₁ = P.data s) (_hL₀ : L l₀ = G.vertexConstraint)
      (_hL₁ : L l₁ = edgeStage s)
      {input output input' output' : D.Generators l₀ l₁}
      (u : ℕ → D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ input) output)
      (v₀ : D.Configurations ![l₀, l₁] (unaryInputs D l₀ l₁ input') output')
      (bb : ParametrizedBuilding D J) (vtx : Fin (bb.val.edges + 1))
      (_hv : bb.val.component vtx =
        .main 1 ![l₀, l₁] (unaryInputs D l₀ l₁ input') output' v₀.val.1 v₀.val.2)
      (c : ℕ → ℝ),
      WindowEnergySmall δ (fun m ↦
        (unaryConfigurationStrip D l₀ l₁ input output hData (u m)).val.longitudinalShift (c m)) ∅ →
      TendstoLocallyUniformlyOn
        (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
        (levelStripMap v₀.val.2.solution.toFun v₀.val.1 0) atTop complexStrip →
      StripJetConverges (I := sphereProductModel (Dart E))
          (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
          (levelStripMap v₀.val.2.solution.toFun v₀.val.1 0) ∧
        AllChartMapConverges (I := sphereProductModel (Dart E))
          (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
          ((bb.val.component vtx).map D J) (fun m ↦ levelGauge (u m).val.1 v₀.val.1 (c m))
          ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' v₀.val.1.surface) ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ v₀.val.1.surface → ∀ y : Dart E → UnitSphere,
          (∀ w ∈ K, v₀.val.2.solution.toFun w ∈ (extChartAt (sphereProductModel (Dart E)) y).source) →
          ∀ k : ℕ,
          TendstoUniformlyOn
            (fun m ↦ iteratedFDerivWithin ℝ k (fun w : ℂ ↦ extChartAt (sphereProductModel (Dart E)) y
              ((u m).val.2.solution.toFun
                (((levelGauge (u m).val.1 v₀.val.1 (c m)) (w : OnePoint ℂ)).elim 0 id)))
              v₀.val.1.surface)
            (iteratedFDerivWithin ℝ k (fun w : ℂ ↦ extChartAt (sphereProductModel (Dart E)) y
              (v₀.val.2.solution.toFun w)) v₀.val.1.surface) atTop K) ∧
        EquationConverges (I := sphereProductModel (Dart E))
          (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![l₀, l₁] (u m).val.1))
          (fun m w ↦ ((D.polygonData 1 ![l₀, l₁] (u m).val.1).complexStructure w).toEndomorphism)
          ((bb.val.component vtx).oneForm D J)
          (fun w ↦ (bb.val.component vtx).structure D J (w : OnePoint ℂ))
          (fun m ↦ levelGauge (u m).val.1 v₀.val.1 (c m))
          (smoothBuildingLocus D J bb vtx) := by
  obtain ⟨δ, hδ, hbody⟩ := exists_memberPassage G φ P
  refine ⟨δ, hδ, ?_⟩
  intro s O L D J l₀ l₁ hData hpair hL₀ hL₁ input output input' output' u v₀ bb vtx hv c hwin hC0
  have hC0' : TendstoLocallyUniformlyOn
      (fun m ↦ levelStripMap (u m).val.2.solution.toFun (u m).val.1 (c m))
      (levelStripMap v₀.val.2.solution.toFun v₀.val.1 0) atTop
      (complexStrip \ ((∅ : Finset ℂ) : Set ℂ)) := by
    rw [Finset.coe_empty, sdiff_empty]
    exact hC0
  have hjet := levelJetsOff G φ hbody s D hData hpair hL₀ hL₁ u c ∅ _ hwin hC0'
  have hmap := puncturedMapClause (I := sphereProductModel (Dart E))
    (fun m ↦ (u m).val.2.solution.toFun) (fun m ↦ (u m).val.1) c v₀.val.2.solution.toFun v₀.val.1
    ∅ ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' v₀.val.1.surface) (fun m ↦ (u m).val.2.solution.smooth)
    v₀.val.2.solution.smooth subset_rfl (fun _ _ ↦ ⟨univ, univ_mem, inter_subset_left⟩)
    (stripCoord_notMem_empty v₀.val.1 _) hjet
  refine ⟨stripJetConvergesOff_empty_iff.1 hjet, (component_map_main hv) ▸ hmap,
    fun K hK hKS y hy k ↦ ?_, ?_⟩
  · exact affine_of_allChartMapConverges (f := fun m ↦ (u m).val.2.solution.toFun)
      (g := v₀.val.2.solution.toFun)
      (fun m z hz ↦ levelGauge_coe_eq_affineRead _ _ _ hz) hmap K hK hKS y hy k
  · exact principalVertex_equationConverges P s D J (unaryStripData_of_actualMarkedData D hData)
      hpair u bb vtx v₀.val.1 ⟨_, _, _, hv⟩ c

end JainFirst.Unconditional.PuncturedLevels
