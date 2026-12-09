module

public import JainFirst.Floer.V5_1.FlowCoherence
import all JainFirst.Floer.V5_1.FlowCoherence
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.TreedDisks

/-!
# Coherent fields from local input-port data

An internal outgoing edge uses the local profile of its parent input port. External
inputs use their own local profile, and the root output is pure. Thus subtree restriction
does not require choosing new vector fields. The construction retains arbitrary
time-dependent input fields; they need not be pure in positive time.

The exact `V5_1.FlowCoherence` card is proved below from one explicit condition: the
input fields are pure for nonpositive time. Choosing smooth compactly supported input
perturbations that make all incidence problems regular remains open. No regularity,
compactification or gluing theorem is included in the data.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]

/-- A vector field on an actual parameter manifold, indexed only by its support. -/
abbrev SupportField (V E : Type) [Fintype V] [Fintype E] :=
  ∀ A : V2.Label, (a : braneSpace V E A) → TangentSpace (braneModel V E A) a

/-- Local fields depend on the ordered object profile and the input-port number.
The support is an explicit index so that the same formula is defined on invalid shapes. -/
abbrev LocalInputField (V E : Type) [Fintype V] [Fintype E] :=
  List (Option V2.Label) → ℕ → ∀ A : V2.Label,
    ℝ → (a : braneSpace V E A) → TangentSpace (braneModel V E A) a

/-- The ordered object profile at one disc vertex. -/
def TreedShape.localLabels {n : ℕ} (S : TreedShape n)
    (X : Fin (n + 1) → Option V2.Label) (v : Fin (S.extraVertices + 1)) :=
  List.ofFn (X ∘ S.position v)

/-- Construct the actual edge fields using the parent profile at internal outputs. -/
def localFlowData (P : SupportField V E) (Q : LocalInputField V E) :
    FlowData (V := V) (E := E) where
  pure X := P (V2.decoration X)
  vector _ X S p :=
    if p.2 = 0 then
      match S.parent p.1 with
      | none => fun _ ↦ P (V2.decoration (S.left X p))
      | some ⟨w, i⟩ => Q (S.localLabels X w) (i.val + 1)
          (V2.decoration (S.left X p))
    else Q (S.localLabels X p.1) p.2.val (V2.decoration (S.left X p))

private theorem left_output_eq_parent {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {S : TreedShape n} {v w : Fin (S.extraVertices + 1)} {i : Fin (S.arity w)}
    (hS : S.Valid) (hp : S.parent v = some ⟨w, i⟩) :
    S.left X ⟨v, 0⟩ = S.left X ⟨w, i.succ⟩ := by
  have hv : v ≠ 0 := by
    intro h
    subst v
    rw [hS.1] at hp
    cases hp
  obtain ⟨w', i', hp', -, -, hpos, -⟩ := hS.2.2.2.2.2.1 v hv
  have hwi : (⟨w', i'⟩ : Σ w, Fin (S.arity w)) = ⟨w, i⟩ :=
    Option.some.inj (hp'.symm.trans hp)
  cases hwi
  dsimp [TreedShape.left]
  rw [hpos]
  congr 2

/-- Local-profile fields are coherent on the identical native family. The sole open
input is purity of every local input field on the nonpositive half-line. -/
theorem flowCoherence_localFlowData (P : SupportField V E) (Q : LocalInputField V E)
    (hQ : ∀ L i A s, s ≤ 0 → Q L i A s = P A) :
    V5_1.FlowCoherence (localFlowData P Q) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y h
    simp only [localFlowData]
    rw [h]
  · intro n X S v s hs
    simp only [localFlowData, ↓reduceIte]
    cases hp : S.parent v with
    | none => rfl
    | some p => rcases p with ⟨w, i⟩; exact hQ _ _ _ s hs
  · intro n X S v w i hS hp s _
    have hleft := left_output_eq_parent (X := X) hS hp
    simp only [localFlowData, ↓reduceIte, hp, Fin.succ_ne_zero, Fin.val_succ]
    rw [hleft]
  · intro n m X Y S T p q hp hq har hidx hlabels s
    have hleft : S.left X p = T.left Y q := by
      apply hlabels
      dsimp [TreedShape.left]
      omega
    have hlist : S.localLabels X p.1 = T.localLabels Y q.1 := by
      unfold TreedShape.localLabels
      apply List.ext_getElem
      · simp only [List.length_ofFn, har]
      · intro k hk hk'
        simp only [List.getElem_ofFn, comp_apply]
        apply hlabels
        rfl
    simp only [localFlowData, hp, hq, ↓reduceIte]
    rw [hleft, hlist, hidx]

/-- Smooth pure fields and smooth local input fields give `SmoothFlows` for the
constructed native family. The tree and port indices are discrete auxiliary data. -/
theorem smoothFlows_localFlowData (P : SupportField V E) (Q : LocalInputField V E)
    (hP : ∀ A, ContMDiff (braneModel V E A) (braneModel V E A).tangent ∞
      (fun a ↦ (⟨a, P A a⟩ : TangentBundle (braneModel V E A) (braneSpace V E A))))
    (hQ : ∀ L i A, ContMDiff (𝓘(ℝ).prod (braneModel V E A))
      (braneModel V E A).tangent ∞ (fun a : ℝ × braneSpace V E A ↦
        (⟨a.2, Q L i A a.1 a.2⟩ : TangentBundle
          (braneModel V E A) (braneSpace V E A)))) :
    SmoothFlows (localFlowData P Q) := by
  classical
  refine ⟨fun X ↦ hP _, fun n X S p ↦ ?_⟩
  by_cases hp : p.2 = 0
  · simp only [localFlowData, hp, ↓reduceIte]
    cases hparent : S.parent p.1 with
    | none => exact (hP _).comp contMDiff_snd
    | some q => rcases q with ⟨w, i⟩; exact hQ _ _ _
  · simpa only [localFlowData, hp, ↓reduceIte] using hQ (S.localLabels X p.1) p.2.val _

/-- Local fields that equal the pure fields outside compact time intervals preserve
the very same metric from a supplied `MorseFlows` family. Existence of that metric and
genericity of the local input fields are separate open obligations. -/
theorem morseFlows_localFlowData {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} {F : FlowData (V := V) (E := E)}
    (hF : MorseFlows D F) (P : SupportField V E) (Q : LocalInputField V E)
    (hP : ∀ X, F.pure X = P (V2.decoration X))
    (hQ : ∀ L i A, ∃ R > (0 : ℝ), ∀ s, R < |s| → Q L i A s = P A) :
    MorseFlows D (localFlowData P Q) := by
  classical
  obtain ⟨b, hbsmooth, hbsymm, hbpos, hpure, -⟩ := hF
  have hgrad X a v : b (V2.decoration X) a (P (V2.decoration X) a) v =
      -(mfderiv (braneModel V E (V2.decoration X)) 𝓘(ℝ)
        (D.morse.function _) a v) := by
    rw [← hP X]
    exact hpure X a v
  refine ⟨b, hbsmooth, hbsymm, hbpos, hgrad, fun n X S p ↦ ?_⟩
  by_cases hp : p.2 = 0
  · simp only [localFlowData, hp, ↓reduceIte]
    cases hparent : S.parent p.1 with
    | none => exact ⟨1, by norm_num, fun _ _ a v ↦ hgrad _ a v⟩
    | some q =>
      rcases q with ⟨w, i⟩
      obtain ⟨R, hR, ht⟩ :=
        hQ (S.localLabels X w) (i.val + 1) (V2.decoration (S.left X p))
      refine ⟨R, hR, fun s hs a v ↦ ?_⟩
      change b _ a (Q (S.localLabels X w) (i.val + 1) _ s a) v = _
      rw [ht s hs]
      exact hgrad _ a v
  · simp only [localFlowData, hp, ↓reduceIte]
    obtain ⟨R, hR, ht⟩ :=
      hQ (S.localLabels X p.1) p.2.val (V2.decoration (S.left X p))
    exact ⟨R, hR, fun s hs a v ↦ by rw [ht s hs]; exact hgrad _ a v⟩

/-- Positivity of the one metric makes the distant edge field exactly the pure field.
`MorseFlows` states equality of metric pairings; no ODE uniqueness premise is needed. -/
theorem MorseFlows.exists_tail_eq_pure {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} {F : FlowData (V := V) (E := E)}
    (hF : MorseFlows D F) (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (S : TreedShape n) (p : S.Port) :
    ∃ R > (0 : ℝ), ∀ s, R < |s| →
      F.vector n X S p s = F.pure (S.left X p) := by
  obtain ⟨b, -, -, hpos, hpure, hedge⟩ := hF
  obtain ⟨R, hR, htail⟩ := hedge n X S p
  refine ⟨R, hR, fun s hs ↦ ?_⟩
  funext a
  apply sub_eq_zero.mp
  by_contra hne
  have hpair (v) : b _ a (F.vector n X S p s a - F.pure (S.left X p) a) v = 0 := by
    rw [map_sub, sub_apply, htail s hs a v, hpure]
    exact sub_self _
  exact (ne_of_gt (hpos _ a _ hne)) (hpair _)

end JainFirst.Floer.V5
