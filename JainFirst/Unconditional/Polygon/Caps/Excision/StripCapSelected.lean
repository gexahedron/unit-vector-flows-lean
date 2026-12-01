module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapOutput
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripPolygon

/-!
# The cap ↔ strip transplants of the excision at the selected centre (node `linear-excision`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), applied to all ends at
once as in (12.3), with the half planes `H` of §11g as caps: `a₂₄` reads every cap into the full strip of its end with
`cos θ` (`θ = excisionAngle (c.ρ k)`) over `{dep_k ≤ c.ρ k + 1}`, `b₄₂` writes the strips back. End `0` is the output
cap (reflected chart, `jetSign` on source jets, factor `−1` on targets), end `j.succ` the input cap `j`.

* `stripA₂₄ M L γ c : capSourceSpace M L γ →L stripSourceSpace M`, `stripB₄₂`, `stripA₂₄Y`, `stripB₄₂Y`;
* their a.e. formulas end by end (`stripA₂₄_ae_input`, `stripA₂₄_ae_output`, …), from `StripCapInput.lean`,
  `StripCapOutput.lean`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-- The cap perturbation of the input caps (only its end chart is used). -/
abbrev inputCapBase (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n) :=
  FloerGeometry.polygonData (Base) 0 (fun _ ↦ X 0) (inputCapDomain d₀.val)

/-- The cap perturbation of the output cap (only its end chart is used). -/
abbrev outputCapBase (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n) (hn : 2 ≤ n) :=
  FloerGeometry.polygonData (Base) 0 (fun _ ↦ X 0)
    (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hn))

theorem ExcisionCut.ρ_nonneg {M : SelectedLocalModel G φ a hn X d₀ x z u} (c : ExcisionCut M L)
    (k : Fin (n + 1)) : 0 ≤ c.ρ k := by linarith [c.four_lt k]

/-! ### The end maps -/

include c in
/-- `a₂₄` on the input cap `j` (end `j.succ`), sources. -/
@[expose] def capReadIn (j : Fin n) :
    selectedInputCapW M j.succ L (γ.inp j) →L[ℝ] StripW1p (δ⋆) (selectedEndModel M j.succ).c.planes 4 :=
  inputCapReadX (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
    (selectedWeight_pos G φ).le (inputCapBase (G := G) (φ := φ) X d₀)

include c in
/-- `b₄₂` on the input cap `j`, sources. -/
@[expose] def capWriteIn (j : Fin n) :
    StripW1p (δ⋆) (selectedEndModel M j.succ).c.planes 4 →L[ℝ] selectedInputCapW M j.succ L (γ.inp j) :=
  inputCapWriteX (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
    (selectedWeight_pos G φ).le (inputCapBase (G := G) (φ := φ) X d₀)

include c in
/-- `a₂₄` on the output cap (end `0`), sources. -/
@[expose] def capReadOut :
    selectedOutputCapW M L γ.out →L[ℝ] StripW1p (δ⋆) (selectedEndModel M 0).c.planes 4 :=
  outputCapReadX (Rh) (selectedEndModel M 0).c γ.out (c.cap 0) (c.ρ_nonneg 0)
    (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn)

include c in
/-- `b₄₂` on the output cap, sources. -/
@[expose] def capWriteOut :
    StripW1p (δ⋆) (selectedEndModel M 0).c.planes 4 →L[ℝ] selectedOutputCapW M L γ.out :=
  outputCapWriteX (Rh) (selectedEndModel M 0).c γ.out (c.cap 0) (c.ρ_nonneg 0)
    (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn)

include c in
/-- `a₂₄` on the input cap `j`, targets (weight ratio, LITERAL cap target). -/
@[expose] def capReadInY (j : Fin n) :
    selectedInputCapY M j.succ L →L[ℝ] StripLp (E := Fibre) 4 :=
  inputCapReadY (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le
    (inputCapBase (G := G) (φ := φ) X d₀)

include c in
@[expose] def capWriteInY (j : Fin n) :
    StripLp (E := Fibre) 4 →L[ℝ] selectedInputCapY M j.succ L :=
  inputCapWriteY (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le
    (inputCapBase (G := G) (φ := φ) X d₀)

include c in
/-- `a₂₄` on the output cap, targets (factor `−1`). -/
@[expose] def capReadOutY : selectedOutputCapY M L →L[ℝ] StripLp (E := Fibre) 4 :=
  outputCapReadY (Rh) (c.cap 0) (c.ρ_nonneg 0) (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn)

include c in
@[expose] def capWriteOutY : StripLp (E := Fibre) 4 →L[ℝ] selectedOutputCapY M L :=
  outputCapWriteY (Rh) (c.cap 0) (c.ρ_nonneg 0) (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn)

/-! ### Assembly -/

/-- **`R.a₂₄`**: the output cap into strip `0`, the input cap `j` into strip `j.succ`. -/
@[expose] def stripA₂₄ : capSourceSpace M L γ →L[ℝ] stripSourceSpace M :=
  ContinuousLinearMap.pi fun k ↦ Fin.cases
    (motive := fun k ↦ capSourceSpace M L γ →L[ℝ] StripW1p (δ⋆) (selectedEndModel M k).c.planes 4)
    ((capReadOut M γ c).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun j ↦ (capReadIn M γ c j).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun j : Fin n ↦ selectedInputCapW M j.succ L (γ.inp j)) j).comp
      (ContinuousLinearMap.snd ℝ _ _))) k

/-- **`R.b₄₂`**: strip `0` into the output cap, strip `j.succ` into the input cap `j`. -/
@[expose] def stripB₄₂ : stripSourceSpace M →L[ℝ] capSourceSpace M L γ :=
  ((capWriteOut M γ c).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : Fin (n + 1) ↦ StripW1p (δ⋆) (selectedEndModel M k).c.planes 4) 0)).prod
    (ContinuousLinearMap.pi fun j ↦ (capWriteIn M γ c j).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun k : Fin (n + 1) ↦ StripW1p (δ⋆) (selectedEndModel M k).c.planes 4) j.succ))

/-- **`Q.a₂₄`** (targets). -/
@[expose] def stripA₂₄Y : capTargetSpace M L →L[ℝ] stripTargetSpace M :=
  ContinuousLinearMap.pi fun k ↦ Fin.cases
    (motive := fun _ ↦ capTargetSpace M L →L[ℝ] StripLp (E := Fibre) 4)
    ((capReadOutY M c).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun j ↦ (capReadInY M c j).comp ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun j : Fin n ↦ selectedInputCapY M j.succ L) j).comp
      (ContinuousLinearMap.snd ℝ _ _))) k

/-- **`Q.b₄₂`** (targets). -/
@[expose] def stripB₄₂Y : stripTargetSpace M →L[ℝ] capTargetSpace M L :=
  ((capWriteOutY M c).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) 0)).prod
    (ContinuousLinearMap.pi fun j ↦ (capWriteInY M c j).comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (n + 1) ↦ StripLp (E := Fibre) 4) j.succ))

theorem stripA₂₄_zero (v : capSourceSpace M L γ) : stripA₂₄ M γ c v 0 = capReadOut M γ c v.1 := rfl

theorem stripA₂₄_succ (v : capSourceSpace M L γ) (j : Fin n) :
    stripA₂₄ M γ c v j.succ = capReadIn M γ c j (v.2 j) := rfl

theorem stripB₄₂_apply (w : stripSourceSpace M) :
    stripB₄₂ M γ c w = (capWriteOut M γ c (w 0), fun j ↦ capWriteIn M γ c j (w j.succ)) := rfl

theorem stripA₂₄Y_zero (y : capTargetSpace M L) : stripA₂₄Y M c y 0 = capReadOutY M c y.1 := rfl

theorem stripA₂₄Y_succ (y : capTargetSpace M L) (j : Fin n) :
    stripA₂₄Y M c y j.succ = capReadInY M c j (y.2 j) := rfl

theorem stripB₄₂Y_apply (w : stripTargetSpace M) :
    stripB₄₂Y M c w = (capWriteOutY M c (w 0), fun j ↦ capWriteInY M c j (w j.succ)) := rfl

/-! ### Almost-everywhere formulas of the end maps -/

/-- **`R.a₂₄`, input cap `j`**: `q ↦ ratio q • jet(cos θ)(q) (η (Rh.strip j.succ q))`. -/
theorem capReadIn_ae (j : Fin n) (η : selectedInputCapW M j.succ L (γ.inp j)) :
    ((capReadIn M γ c j η).val : Point → Jet) =ᵐ[μ] fun q ↦
      capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) q •
        stripFibreJetField (stripCosFrame (c.ρ j.succ)) q (η.val ((Rh).strip j.succ q)) :=
  inputCapReadX_ae (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ)
    (selectedWeight_pos G φ).le (inputCapBase (G := G) (φ := φ) X d₀) η

/-- **`R.b₄₂`, input cap `j`**: `z ↦ ratio⁻¹ • jet(cos θ)(Γ z) (w (Γ z))`, `Γ = Rh.chartCoordinate j.succ`. -/
theorem capWriteIn_ae (j : Fin n) (w : StripW1p (δ⋆) (selectedEndModel M j.succ).c.planes 4) :
    ((capWriteIn M γ c j w).val : ℂ → Jet) =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure] fun z ↦
      (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) ((Rh).chartCoordinate j.succ z))⁻¹ •
        stripFibreJetField (stripCosFrame (c.ρ j.succ)) ((Rh).chartCoordinate j.succ z)
          (w.val ((Rh).chartCoordinate j.succ z)) :=
  inputCapWriteX_ae (Rh) (selectedEndModel M j.succ).c (γ.inp j) j.succ (c.cap j.succ)
    (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le (inputCapBase (G := G) (φ := φ) X d₀) w

/-- **`R.a₂₄`, output cap** (jet reflection `jetSign` on the cap jet). -/
theorem capReadOut_ae (η : selectedOutputCapW M L γ.out) :
    ((capReadOut M γ c η).val : Point → Jet) =ᵐ[μ] fun q ↦
      outputCapStripRatio (Rh) (L := L) (δ := δ⋆) q •
        stripFibreJetField (stripCosFrameRev (c.ρ 0)) q (jetSign (η.val ((Rh).strip 0 q))) :=
  outputCapReadX_ae (Rh) (selectedEndModel M 0).c γ.out (c.cap 0) (c.ρ_nonneg 0)
    (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn) η

/-- **`R.b₄₂`, output cap**. -/
theorem capWriteOut_ae (w : StripW1p (δ⋆) (selectedEndModel M 0).c.planes 4) :
    ((capWriteOut M γ c w).val : ℂ → Jet) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] fun z ↦
      (outputCapStripRatio (Rh) (L := L) (δ := δ⋆) ((Rh).chartCoordinate 0 z))⁻¹ •
        jetSign (stripFibreJetField (stripCosFrameRev (c.ρ 0)) ((Rh).chartCoordinate 0 z)
          (w.val ((Rh).chartCoordinate 0 z))) :=
  outputCapWriteX_ae (Rh) (selectedEndModel M 0).c γ.out (c.cap 0) (c.ρ_nonneg 0)
    (selectedWeight_pos G φ).le (outputCapBase (G := G) (φ := φ) X d₀ hn) w

/-- **`Q.a₂₄`, input cap `j`**. -/
theorem capReadInY_ae (j : Fin n) (y : selectedInputCapY M j.succ L) :
    (capReadInY M c j y : Point → Fibre) =ᵐ[μ] fun q ↦
      capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) q •
        (excisionCos (c.ρ j.succ) q.1 • y ((Rh).strip j.succ q)) :=
  inputCapReadY_ae (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le
    (inputCapBase (G := G) (φ := φ) X d₀) y

/-- **`Q.b₄₂`, input cap `j`**. -/
theorem capWriteInY_ae (j : Fin n) (y : StripLp (E := Fibre) 4) :
    (capWriteInY M c j y : ℂ → Fibre) =ᵐ[(inputCapSobolevData (Rh) j.succ L (δ⋆)).measure] fun z ↦
      (capStripRatio (Rh) j.succ (L := L) (δ := δ⋆) ((Rh).chartCoordinate j.succ z))⁻¹ •
        (excisionCos (c.ρ j.succ) ((Rh).chartCoordinate j.succ z).1 • y ((Rh).chartCoordinate j.succ z)) :=
  inputCapWriteY_ae (Rh) j.succ (c.cap j.succ) (c.ρ_nonneg j.succ) (selectedWeight_pos G φ).le
    (inputCapBase (G := G) (φ := φ) X d₀) y

/-- **`Q.a₂₄`, output cap** (factor `−1`). -/
theorem capReadOutY_ae (y : selectedOutputCapY M L) :
    (capReadOutY M c y : Point → Fibre) =ᵐ[μ] fun q ↦
      -(outputCapStripRatio (Rh) (L := L) (δ := δ⋆) q •
        (excisionCos (c.ρ 0) (-q.1) • y ((Rh).strip 0 q))) :=
  outputCapReadY_ae (Rh) (c.cap 0) (c.ρ_nonneg 0) (selectedWeight_pos G φ).le
    (outputCapBase (G := G) (φ := φ) X d₀ hn) y

/-- **`Q.b₄₂`, output cap** (factor `−1`). -/
theorem capWriteOutY_ae (y : StripLp (E := Fibre) 4) :
    (capWriteOutY M c y : ℂ → Fibre) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure] fun z ↦
      -((outputCapStripRatio (Rh) (L := L) (δ := δ⋆) ((Rh).chartCoordinate 0 z))⁻¹ •
        (excisionCos (c.ρ 0) (-((Rh).chartCoordinate 0 z).1) • y ((Rh).chartCoordinate 0 z))) :=
  outputCapWriteY_ae (Rh) (c.cap 0) (c.ρ_nonneg 0) (selectedWeight_pos G φ).le
    (outputCapBase (G := G) (φ := φ) X d₀ hn) y

end JainFirst.Unconditional.Polygon.Caps.Excision
