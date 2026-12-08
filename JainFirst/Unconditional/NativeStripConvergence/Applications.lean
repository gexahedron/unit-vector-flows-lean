module

public import JainFirst.Unconditional.NativeStripConvergence.Main
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Pairwise.TrineGlobalStrips
public import JainFirst.Pairwise.EdgeStageCore

/-!
# Native strip convergence: the ambient manifolds and labels of the required pairs

Blueprint action `collar-coverage--native-strip-convergence`.

The strip-level reading (`Main.lean`) is stated for every native geometry on a compact manifold
with `TwoPointCharts`, under `a ≠ b ∨ (y 0).val ≠ (y (Fin.last (N + 1))).val`. For the ambient
manifolds of the required pairs both manifold hypotheses are discharged
(`twoPointCharts_trineProduct`, `twoPointCharts_sphereProduct`, compactness by instances), and
`a ≠ b` follows from distinct branes `L a ≠ L b` (`ne_of_branes_ne`); for the trine datum the
two branes are distinct (`globalTrine_ne_globalEquators`).

* `stripBrokenConverges_trineProduct`, `moduliBrokenConverges_trineProduct`: every native
  geometry on `TrineProduct` (model `I₃`) with distinct branes at the pair;
* `stripBrokenConverges_sphereProduct`, `moduliBrokenConverges_sphereProduct`: every native
  geometry on `D → UnitSphere` (model `sphereProductModel D`) with distinct branes at the pair.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open scoped Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false

/-- Distinct branes have distinct labels. -/
theorem ne_of_branes_ne {O M : Type} {L : O → Set M} {a b : O} (h : L a ≠ L b) : a ≠ b :=
  fun hab ↦ h (congrArg L hab)

/-- **The two trine branes differ**: `(e₀, e₀, e₀)` lies on the three equators but not on the
trine level. -/
theorem globalTrine_ne_globalEquators :
    Pairwise.TrineAmbient.globalTrine ≠ Pairwise.TrineAmbient.globalEquators := by
  intro h
  let e : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hEq : ((e, e, e) : TrineProduct) ∈ Pairwise.TrineAmbient.globalEquators := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [e]
  rw [← h] at hEq
  change trineMomentCoordinates (e, e, e) = 0 at hEq
  rw [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff] at hEq
  have h0 := congrArg (fun z : Vec3 ↦ z 0) hEq
  simp [e] at h0
  norm_num at h0

/-- **The vertex brane and every stage brane differ** for a cubic graph with a vertex: the point
with `e₀` on every tail dart and `-e₀` on every head dart lies on every stage brane, and the
three darts at a vertex sum to an odd multiple of `e₀`. -/
theorem vertexConstraint_ne_edgeStage {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) [Nonempty V] (s : Finset E) :
    G.vertexConstraint ≠ Pairwise.edgeStage s := by
  intro h
  let e₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  let w : Dart E → UnitSphere := fun d ↦ if d.2 then -e₀ else e₀
  have hw : w ∈ Pairwise.edgeStage s := by
    intro e
    split_ifs with he
    · simp [w, coe_neg_sphere]
    · intro b
      cases b <;> simp [w, e₀, coe_neg_sphere]
  rw [← h] at hw
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv := hw v
  let := Fintype.ofFinite (G.Incident v)
  have hsum : ∑ d : G.Incident v, (w d.val : Vec3) =
      ∑ k : Fin 3, (w (φ v k).val : Vec3) :=
    (Fintype.sum_equiv (φ v) _ _ fun _ ↦ rfl).symm
  have h0 := congrArg (fun z : Vec3 ↦ z 0) (hsum.symm.trans hv)
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.zero_apply] at h0
  have hval : ∀ d : Dart E, (w d : Vec3) 0 = if d.2 then -1 else 1 := by
    intro d
    by_cases hd : d.2 <;> simp [w, e₀, hd, coe_neg_sphere]
  rw [hval, hval, hval] at h0
  split_ifs at h0 <;> norm_num at h0

/-- The labels of a pair carrying the two trine branes differ. -/
theorem ne_of_trine_branes {O : Type} {L : O → Set TrineProduct} {a b : O}
    (ha : L a = Pairwise.TrineAmbient.globalTrine)
    (hb : L b = Pairwise.TrineAmbient.globalEquators) : a ≠ b :=
  ne_of_branes_ne (L := L) (by rw [ha, hb]; exact globalTrine_ne_globalEquators)

/-- The labels of a pair carrying the vertex brane and a stage brane of a cubic graph with a
vertex differ. -/
theorem ne_of_stage_branes {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) [Nonempty V] (s : Finset E) {O : Type}
    {L : O → Set (Dart E → UnitSphere)} {a b : O} (ha : L a = G.vertexConstraint)
    (hb : L b = Pairwise.edgeStage s) : a ≠ b :=
  ne_of_branes_ne (L := L) (by rw [ha, hb]; exact vertexConstraint_ne_edgeStage G φ s)

section Trine

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {form : SmoothTwoForm I₃ TrineProduct} {O : Type} {L : O → Set TrineProduct}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I₃ TrineProduct}
  {a b : O}

/-- **The chain-building reading on the trine product** (input of the action), strip form: every native geometry on `TrineProduct` with
distinct branes at the pair. -/
theorem stripBrokenConverges_trineProduct (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J) (y : Fin 3 → D.Generators a b)
    (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    StripBrokenConverges (D.pairData a b)
      (fun m ↦ (unaryConfigurationStrip D a b (y 2) (y 0) hData (u m)).val)
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  stripBrokenConverges_of_fullConverges_of_ne hData twoPointCharts_trineProduct
    (ne_of_branes_ne hL) hU y v u h

/-- **The chain-building reading on the trine product** (input of the action), moduli form. -/
theorem moduliBrokenConverges_trineProduct (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) (y : Fin 3 → D.Generators a b) (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    ModuliBrokenConverges (D.pairData a b)
      (fun m ↦ unaryConfigurationModuliHomeomorph D a b (y 2) (y 0) hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b (y 2)) (y 0) (u m)))
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  moduliBrokenConverges_of_fullConverges_of_ne hData twoPointCharts_trineProduct
    (ne_of_branes_ne hL) hU d hLa hLb y v u h

end Trine

section SphereProduct

variable {Δ : Type} [Fintype Δ] {form : SmoothTwoForm (sphereProductModel Δ) (Δ → UnitSphere)}
  {O : Type} {L : O → Set (Δ → UnitSphere)} {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure (sphereProductModel Δ) (Δ → UnitSphere)} {a b : O}

/-- **The chain-building reading on a sphere product** (input of the action), strip form: every native geometry on `Δ → UnitSphere` with
distinct branes at the pair (for the ordinary stages, `Δ = Dart E`, the vertex brane and the stage
brane). -/
theorem stripBrokenConverges_sphereProduct (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J) (y : Fin 3 → D.Generators a b)
    (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    StripBrokenConverges (D.pairData a b)
      (fun m ↦ (unaryConfigurationStrip D a b (y 2) (y 0) hData (u m)).val)
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  stripBrokenConverges_of_fullConverges_of_ne hData (twoPointCharts_sphereProduct Δ)
    (ne_of_branes_ne hL) hU y v u h

/-- **The chain-building reading on a sphere product** (input of the action), moduli form. -/
theorem moduliBrokenConverges_sphereProduct (hL : L a ≠ L b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1) (hLa : IsClosed (L a))
    (hLb : IsClosed (L b)) (y : Fin 3 → D.Generators a b) (v : ChainLevels D (N := 1) y)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b (y 2)) (y 0))
    (h : FullConverges D J ![a, b] (unaryInputs D a b (y 2)) (y 0) u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 1) y v))) :
    ModuliBrokenConverges (D.pairData a b)
      (fun m ↦ unaryConfigurationModuliHomeomorph D a b (y 2) (y 0) hData d hLa hLb
        (moduliPoint D ![a, b] (unaryInputs D a b (y 2)) (y 0) (u m)))
      (unaryConfigurationStrip D a b (y 1) (y 0) hData (v 0)).val
      (unaryConfigurationStrip D a b (y 2) (y 1) hData (v 1)).val :=
  moduliBrokenConverges_of_fullConverges_of_ne hData (twoPointCharts_sphereProduct Δ)
    (ne_of_branes_ne hL) hU d hLa hLb y v u h

end SphereProduct

end JainFirst.Unconditional.NativeStripConvergence
