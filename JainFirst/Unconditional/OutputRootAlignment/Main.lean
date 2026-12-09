module

public import JainFirst.Unconditional.DiscLimits.Rerooting
import all JainFirst.Floer.GeometricCounts

/-!
# Additive output-root alignment prototype

The extra condition binds the actual external-end assignment at the same
sphere gauges that satisfy every original convergence clause. It does not
replace convergence by a static predicate on the root. The published
`ParametrizedConverges`, `FullConverges`, carrier and rerooting findings are
unchanged. This module is a proposal, not compactification acceptance.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.OutputRootAlignment

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.DiscLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- Native end zero is the entire output chord, not a boundary endpoint
of that chord. This is the `Fin.cases` convention of `endPaths`. -/
theorem endPaths_zero : D.endPaths X x z 0 = z.val := (rfl)

/-- The complete original external-end clause at fixed gauges and a
fixed external assignment: injectivity, exact full chords, coverage and
the actual puncture limits. -/
def ExternalEndsAlong
    (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J)
    (r : Fin (b.val.edges + 1) → ℕ → SphereAutomorphism)
    (external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ) : Prop :=
  Function.Injective external ∧
  (∀ i, ((b.val.component (external i).1).ends D J)[(external i).2]? =
    some (D.endPaths X x z i)) ∧
  (∀ v i chord, ((b.val.component v).ends D J)[i]? = some chord →
    (∀ e k l, b.val.link e = .breaking k l →
      ¬ (b.val.parent e = v ∧ k = i) ∧ ¬ (e.succ = v ∧ l = i)) →
    ∃ j, external j = (v, i)) ∧
  ∀ i q, (b.val.component (external i).1).endPoint D J (external i).2 = some q →
    Tendsto (fun m ↦ (r (external i).1 m).symm
      ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q)

/-- Every original along-gauge clause holds, and one fully certified
external assignment at those same gauges places output zero at root/end
zero. The old existential external assignment may be replaced by this
fully certified one without changing any other original clause. -/
def OutputAnchoredAlong
    (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J)
    (r : Fin (b.val.edges + 1) → ℕ → SphereAutomorphism)
    (external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ) : Prop :=
  ConvergesAlong D J X x z u b r ∧ ExternalEndsAlong D J u b r external ∧
    external 0 = (0, 0)

/-- Parametrized prototype with the actual gauges and external-end
assignment bound together. All eleven original clauses remain present. -/
def OutputAnchoredParametrizedConverges
    (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J) : Prop :=
  ∃ (r : Fin (b.val.edges + 1) → ℕ → SphereAutomorphism)
    (external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ),
    OutputAnchoredAlong D J u b r external

/-- Quotient-level prototype: existential descent through the unchanged
root-preserving geometric quotient, retaining the original sequence. -/
def OutputAnchoredFullConverges
    (u : ℕ → D.Configurations X x z) (B : FullBuilding D J) : Prop :=
  ∃ b : ParametrizedBuilding D J, Quotient.mk (buildingSetoid D J) b = B ∧
    OutputAnchoredParametrizedConverges D J u b

/-- The convergence-realization target for a future migration. This is
additive and does not change the old `ConvergenceRealization` predicate. -/
def OutputAnchoredConvergenceRealization
    (converges : (ℕ → D.Configurations X x z) → FullBuilding D J → Prop) : Prop :=
  ∀ u B, converges u B ↔ OutputAnchoredFullConverges D J u B

variable {D J}

/-- Forgetting the alignment recovers the complete original relation. -/
theorem parametrized_forget
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : OutputAnchoredParametrizedConverges D J u b) :
    ParametrizedConverges D J X x z u b := by
  obtain ⟨r, external, hAlong, _hExternal, _hAnchor⟩ := h
  exact (parametrizedConverges_iff_convergesAlong u b).2 ⟨r, hAlong⟩

/-- The anchored witness retains the actual output-puncture limit at
its original root gauge. This is stronger than static root-end presence. -/
theorem along_output_puncture_limit
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    {r : Fin (b.val.edges + 1) → ℕ → SphereAutomorphism}
    {external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ}
    (h : OutputAnchoredAlong D J u b r external) (q : OnePoint ℂ)
    (hq : (b.val.component 0).endPoint D J 0 = some q) :
    Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture 0 : OnePoint ℂ))
      atTop (𝓝 q) := by
  have hp := h.2.1.2.2.2 0 q
  rw [h.2.2] at hp
  exact hp hq

private theorem exists_endPoint_zero_of_ends_ne_nil (c : BuildingComponent D J)
    (h : c.ends D J ≠ []) : ∃ q, c.endPoint D J 0 = some q := by
  cases c with
  | main m Y y z' d U =>
    refine ⟨(d.puncture 0 : OnePoint ℂ), ?_⟩
    simp [BuildingComponent.endPoint]
  | disc a d => exact (h rfl).elim
  | sphere a Q v => exact (h rfl).elim

/-- The actual root output puncture and its source-puncture limit exist;
no endpoint-existence premise is supplied. The gauge is the original one
certified by the anchored along-witness. -/
theorem along_output_puncture_exists
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    {r : Fin (b.val.edges + 1) → ℕ → SphereAutomorphism}
    {external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ}
    (h : OutputAnchoredAlong D J u b r external) :
    ∃ q, (b.val.component 0).endPoint D J 0 = some q ∧
      Tendsto (fun m ↦ (r 0 m).symm ((u m).val.1.puncture 0 : OnePoint ℂ))
        atTop (𝓝 q) := by
  have hEnd := h.2.1.2.1 0
  rw [h.2.2] at hEnd
  have hNonempty : (b.val.component 0).ends D J ≠ [] := by
    intro hNil
    simp only [hNil, List.getElem?_nil, reduceCtorEq] at hEnd
  obtain ⟨q, hq⟩ := exists_endPoint_zero_of_ends_ne_nil _ hNonempty
  exact ⟨q, hq, along_output_puncture_limit h q hq⟩

/-- The output chord is read at the root's actual local end zero. -/
theorem parametrized_root_output
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : OutputAnchoredParametrizedConverges D J u b) :
    ((b.val.component 0).ends D J)[0]? = some z.val := by
  obtain ⟨r, external, _hAlong, hExternal, hAnchor⟩ := h
  have hEnd := hExternal.2.1 0
  simpa only [hAnchor, endPaths_zero] using hEnd

/-- The same anchored parametrized witness descends to its quotient. -/
theorem full_of_parametrized
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : OutputAnchoredParametrizedConverges D J u b) :
    OutputAnchoredFullConverges D J u (Quotient.mk (buildingSetoid D J) b) :=
  ⟨b, rfl, h⟩

/-- The full prototype forgets to the old full convergence, with the
same original sequence and the same full-building point. -/
theorem full_forget
    {u : ℕ → D.Configurations X x z} {B : FullBuilding D J}
    (h : OutputAnchoredFullConverges D J u B) :
    FullConverges D J X x z u B := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, parametrized_forget h⟩

/-- The actual external assignment retains its output placement under a
root-preserving vertex relabelling; local end indices are unchanged. -/
theorem transport_external_anchor
    {a b : ℕ} (e : Fin (a + 1) ≃ Fin (b + 1)) (hRoot : e 0 = 0)
    (external : Fin (n + 1) → Fin (a + 1) × ℕ)
    (hAnchor : external 0 = (0, 0)) :
    (fun i ↦ (e (external i).1, (external i).2)) 0 = (0, 0) := by
  simp only [hAnchor, hRoot]

/-- A realized anchored convergence relation implies old convergence in
one direction. It does not imply the old two-way realization predicate. -/
theorem realization_old_forward
    {converges : (ℕ → D.Configurations X x z) → FullBuilding D J → Prop}
    (h : OutputAnchoredConvergenceRealization D J converges)
    (u : ℕ → D.Configurations X x z) (B : FullBuilding D J) :
    converges u B → FullConverges D J X x z u B :=
  fun hu ↦ full_forget ((h u B).1 hu)

/-- Genuine quotient-level invariance for the generated rooted geometric
relation. This does not claim raw parametrized gauge transport. -/
theorem full_eqvGen_iff
    (u : ℕ → D.Configurations X x z) {b c : ParametrizedBuilding D J}
    (hbc : Relation.EqvGen (BuildingReparametrizes D J) b c) :
    OutputAnchoredFullConverges D J u (Quotient.mk (buildingSetoid D J) b) ↔
      OutputAnchoredFullConverges D J u (Quotient.mk (buildingSetoid D J) c) := by
  rw [Quotient.sound hbc]

/-- In particular, any one original rooted building reparametrization
leaves the descended prototype unchanged. -/
theorem full_reparametrizes_iff
    (u : ℕ → D.Configurations X x z) {b c : ParametrizedBuilding D J}
    (hbc : BuildingReparametrizes D J b c) :
    OutputAnchoredFullConverges D J u (Quotient.mk (buildingSetoid D J) b) ↔
      OutputAnchoredFullConverges D J u (Quotient.mk (buildingSetoid D J) c) :=
  full_eqvGen_iff u (Relation.EqvGen.rel _ _ hbc)

/-- Root output survives the unchanged generated quotient. -/
theorem full_root_output
    {u : ℕ → D.Configurations X x z} {B : FullBuilding D J}
    (h : OutputAnchoredFullConverges D J u B) :
    (FullBuilding.rootEnds D J B)[0]? = some z.val := by
  obtain ⟨b, hb, h⟩ := h
  rw [← hb, rootEnds_mk]
  exact parametrized_root_output h

/-- A disc-root target with no ends cannot carry an anchored output. -/
theorem not_full_of_rootEnds_nil
    (u : ℕ → D.Configurations X x z) (B : FullBuilding D J)
    (hNil : FullBuilding.rootEnds D J B = []) :
    ¬ OutputAnchoredFullConverges D J u B := by
  intro h
  have hEnd := full_root_output h
  simp only [hNil, List.getElem?_nil, reduceCtorEq] at hEnd

/-- The exact old rerooted minimal-disc counterexample is excluded, for
all original sequences and every representative of its quotient point. -/
theorem not_full_rerootedFaceBuilding
    (u : ℕ → D.Configurations X x z) {μ : ∀ a, DiscClass (L a) → ℤ}
    (hI : JainFirst.Unconditional.DiscFaceBuildings.DiscFaceInputs D J μ)
    {a b : O} {input output : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input output) :
    ¬ OutputAnchoredFullConverges D J u (rerootedFaceBuilding hI f) :=
  not_full_of_rootEnds_nil u _ (rootEnds_rerootedFaceBuilding hI f)

/-- The original counterexample remains an old full limit, while this
additive proposal rejects precisely its incompatible output placement. -/
theorem old_rerooted_limit_excluded
    (u : ℕ → D.Configurations X x z) {μ : ∀ a, DiscClass (L a) → ℤ}
    (hI : JainFirst.Unconditional.DiscFaceBuildings.DiscFaceInputs D J μ)
    {a b : O} {input output : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input output)
    (hOld : FullConverges D J X x z u
      (JainFirst.Unconditional.DiscFaceBuildings.faceBuildingAt hI f)) :
    FullConverges D J X x z u (rerootedFaceBuilding hI f) ∧
      ¬ OutputAnchoredFullConverges D J u (rerootedFaceBuilding hI f) :=
  ⟨fullConverges_rerootedFaceBuilding hI f u hOld,
    not_full_rerootedFaceBuilding u hI f⟩

/-- A supplied old canonical-face limit witnesses why the additive
relation cannot be passed to the old two-way convergence-realization
contract. Migration must change that target explicitly. -/
theorem not_original_realization_of_face_limit
    (u : ℕ → D.Configurations X x z) {μ : ∀ a, DiscClass (L a) → ℤ}
    (hI : JainFirst.Unconditional.DiscFaceBuildings.DiscFaceInputs D J μ)
    {a b : O} {input output : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input output)
    (hOld : FullConverges D J X x z u
      (JainFirst.Unconditional.DiscFaceBuildings.faceBuildingAt hI f)) :
    ¬ ConvergenceRealization D J X x z (OutputAnchoredFullConverges D J) := by
  intro hRealization
  obtain ⟨hOldRerooted, hNotAnchored⟩ := old_rerooted_limit_excluded u hI f hOld
  exact hNotAnchored ((hRealization u (rerootedFaceBuilding hI f)).2 hOldRerooted)

end JainFirst.Unconditional.OutputRootAlignment
