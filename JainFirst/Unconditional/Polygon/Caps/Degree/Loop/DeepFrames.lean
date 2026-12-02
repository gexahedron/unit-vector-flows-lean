module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.NeckFrames
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.ChartPath
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.EndChord
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndChartFrame
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PolygonCharts.HarmonicGraphEndTraceFrame
public import JainFirst.Floer.HarmonicEndSideLabels

/-!
# The end frame on brane frames, read in the end chart (CD-5, step P, deep identity)

`selectedEndModel_C_eq`: the literal end frame `C_k` is the fibre derivative of the end chart tube
`(q, v) ↦ ψ (φ_{t,0} (tube (e q, v)))`. Applied to a brane frame of the polygon planes at a side point `w = e q` whose
flowed point lies in the chart source, it is the chart derivative of the moved brane
`ψ ∘ φ_{t,0} ∘ ι` applied to the positive basis (`endC_loopBraneFrame`).

* `tube_mfderiv_loopBraneFrame`: the fibre derivative of the reference tube at the zero section reads a brane frame as
  the brane derivative (`graphPolygonAmbientVertical_eq_native`, injectivity of the inclusion derivative);
* **`endC_loopBraneFrame`**.
-/

public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.Analysis
  JainFirst.NativeInterface.V2.MarkedAffineSplice

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dt → Vec3)
local notation "rk" => Fintype.card Dt
local notation "Iₛ" => sphereProductModel Dt
local notation "Pt" => (Dt → UnitSphere)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "labels" => FloerGeometry.sideLabels X
local notation "Br" i:max => graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- Derivatives of one map at two equal points agree (the tangent spaces are the model spaces). -/
theorem mfderiv_congr_point {E' H' F' H'' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N' : Type} [TopologicalSpace N'] [ChartedSpace H' N']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ F' H''}
    {N'' : Type} [TopologicalSpace N''] [ChartedSpace H'' N'']
    (g : N' → N'') {y₁ y₂ : N'} (h : y₁ = y₂) (v : E') :
    (mfderiv I' I'' g y₁ v : F') = mfderiv I' I'' g y₂ v := by
  subst h
  rfl

/-- **The fibre derivative of the reference tube reads a brane frame as the brane derivative.** -/
theorem tube_mfderiv_loopBraneFrame {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i)
    {f : (Fin rk → ℝ) →L[ℝ] Fibre} (hf : LoopBraneFrame M i w f) :
    ∃ (p : (Br i).carrier) (β : Basis (Fin rk) ℝ (TangentSpace (Br i).model p)),
      (Br i).embedding p = u.toFun w ∧
      β.orientation = graphBraneChordFibreOrientation G φ (V2.decoration (labels i)) p ∧
      ∀ v, (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun b ↦ M.A.tube G φ labels (w, b)) 0 (f v) : Fibre) =
        mfderiv (Br i).model Iₛ (Br i).embedding p (β.equivFun.symm v) := by
  obtain ⟨p, β, hp, hβ, hfv⟩ := hf
  refine ⟨p, β, hp, hβ, fun v ↦ ?_⟩
  have hws : w ∈ d₀.val.surface := side_subset_surface' d₀.val i hw
  have hnat := graphPolygonAmbientVertical_eq_native G φ labels (u.toFun 0) (M.A.parameters w) 0
  have h1 : loopAmb M w (f v) = mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion Dt)
      (M.A.tube G φ labels (w, 0))
        (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun b ↦ M.A.tube G φ labels (w, b)) 0 (f v)) :=
    congrArg (fun L : Fibre →L[ℝ] Ambient ↦ L (f v)) hnat
  have hpt : M.A.tube G φ labels (w, 0) = (Br i).embedding p :=
    (M.A.tube_zero G φ labels hws).trans hp.symm
  have h2 := hfv v
  rw [mfderiv_brane_comp, h1, mfderiv_congr_point (sphereProductInclusion Dt) hpt] at h2
  exact injective_sphereProductInclusion_mfderiv ((Br i).embedding p) h2

/-- **The end frame on a brane frame is the chart derivative of the moved brane** `ψ ∘ φ_{t,0} ∘ ι` at a side point
`w = e_k q` whose flowed point lies in the chart source. -/
theorem endC_loopBraneFrame (k : Fin (n + 1)) {i : Fin (n + 1)} {w : ℂ} (hw : w ∈ d₀.val.side i)
    {q : ℝ × ℝ} (hq : StripLikeEnd.toFun ((Rh).chart k) q = w)
    (hsrc : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) q.2 0 (u.toFun w) ∈
      (selectedEndChart M k).source)
    {f : (Fin rk → ℝ) →L[ℝ] Fibre} (hf : LoopBraneFrame M i w f) :
    ∃ (p : (Br i).carrier) (β : Basis (Fin rk) ℝ (TangentSpace (Br i).model p)),
      (Br i).embedding p = u.toFun w ∧
      β.orientation = graphBraneChordFibreOrientation G φ (V2.decoration (labels i)) p ∧
      ∀ v, (selectedEndModel M k).C q (f v) =
        mfderiv (Br i).model 𝓘(ℝ, Fibre)
          (selectedEndChart M k ∘ (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) q.2 0 ∘
            (Br i).embedding)) p (β.equivFun.symm v) := by
  obtain ⟨p, β, hp, hβ, htube⟩ := tube_mfderiv_loopBraneFrame M hw hf
  refine ⟨p, β, hp, hβ, fun v ↦ ?_⟩
  subst hq
  set B := FloerGeometry.stripDataAtEnd (Base) X k
  set ψ := selectedEndChart M k
  set T := M.A.tube G φ labels
  set e := StripLikeEnd.toFun ((Rh).chart k)
  have hform := (sphereProductForm_isSymplectic Dt).isNondegenerate
  have hws : e q ∈ d₀.val.surface := side_subset_surface' d₀.val i hw
  have hy : T (e q, 0) = (Br i).embedding p := (M.A.tube_zero G φ labels hws).trans hp.symm
  have hFlow : ContMDiff Iₛ Iₛ ∞ (chordFlow B q.2 0) :=
    (chordFlow_contMDiff B hform).comp ((contMDiff_const (c := (q.2, (0 : ℝ)))).prodMk contMDiff_id)
  have hy0 : T (e q, 0) = u.toFun (e q) := M.A.tube_zero G φ labels hws
  have hsrc' : chordFlow B q.2 0 (T (e q, 0)) ∈ ψ.source := by
    rw [hy0]
    exact hsrc
  have h₁ := (hFlow (T (e q, 0))).mdifferentiableAt (by simp)
  have h₂ := ψ.mdifferentiableAt (by simp) hsrc'
  have hT : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ (fun b ↦ T (e q, b)) 0 :=
    (M.A.contMDiff_tube_fibre G φ labels (e q)).mdifferentiableAt (by simp)
  have hder := h₂.hasMFDerivAt.comp 0 (h₁.hasMFDerivAt.comp 0 hT.hasMFDerivAt)
  have h : HasFDerivAt (fun b ↦ polygonEndChartTube B ψ e T (q, b))
      ((mfderiv Iₛ 𝓘(ℝ, Fibre) ψ (chordFlow B q.2 0 (T (e q, 0)))).comp
        ((mfderiv Iₛ Iₛ (chordFlow B q.2 0) (T (e q, 0))).comp
          (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun b ↦ T (e q, b)) 0))) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.mp hder
  have hC : chartFibreFDeriv (polygonEndChartTube B ψ e T) q 0 (f v) =
      mfderiv Iₛ 𝓘(ℝ, Fibre) ψ (chordFlow B q.2 0 (T (e q, 0)))
        (mfderiv Iₛ Iₛ (chordFlow B q.2 0) (T (e q, 0))
          (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun b ↦ T (e q, b)) 0 (f v))) := by
    rw [chartFibreFDeriv, h.fderiv]
    rfl
  rw [selectedEndModel_C_eq M k]
  change chartFibreFDeriv (polygonEndChartTube B ψ e T) q 0 (f v) = _
  rw [hC, htube v]
  have hB := JainFirst.Floer.V4.graphBranes_valid G φ (V2.decoration (labels i))
  let : IsManifold (Br i).model ∞ (Br i).carrier := hB.1
  have he := hB.2.1.isImmersion.contMDiff.mdifferentiableAt (x := p) (by simp)
  have hsrcp : chordFlow B q.2 0 ((Br i).embedding p) ∈ ψ.source := hy ▸ hsrc'
  have hf₁ := (hFlow ((Br i).embedding p)).mdifferentiableAt (by simp)
  have hψp := ψ.mdifferentiableAt (by simp) hsrcp
  rw [mfderiv_comp p hψp (hf₁.comp p he), mfderiv_comp p hf₁ he]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [mfderiv_congr_point (chordFlow B q.2 0) hy,
    mfderiv_congr_point (ψ : Pt → Fibre) (congrArg (chordFlow B q.2 0) hy)]

/-! ### The sides of the selected ends -/

/-- **The side indices of the selected end models** are the harmonic side indices. -/
theorem selectedEndModel_side (k : Fin (n + 1)) (b : Bool) :
    (selectedEndModel M k).side b = harmonicEndSideIndex k b := by
  let s : ℝ := if k = 0 then -1 else 1
  have hH : ((s, if b then (1 : ℝ) else 0) : ℝ × ℝ) ∈ Floer.endHalfStrip (decide (k = 0)) := by
    refine ⟨?_, ?_⟩
    · by_cases hk : k = 0 <;> simp [s, hk]
    · cases b <;> simp
  have hz := harmonicGraphEnd_map_side hn d₀ k b hH
  exact (side_eq_of_mem (selectedEndModel M k) hz hH ((selectedEndModel M k).end_eq hH)).symm

/-- **The labels of the sides of end `k`**: the lower label `XL k` for `b = false`, the upper label `XU k` for
`b = true`. -/
theorem sideLabels_selectedEndModel_side (k : Fin (n + 1)) (b : Bool) :
    FloerGeometry.sideLabels X ((selectedEndModel M k).side b) =
      if b then Fin.cases (X (Fin.last n)) (fun j ↦ X j.succ) k
      else Fin.cases (X 0) (fun j ↦ X j.castSucc) k := by
  rw [selectedEndModel_side]
  have h := harmonicEnd_sideLabels ((by decide : 1 ≤ 2).trans hn) X k
  cases b
  · exact h.1
  · exact h.2

end JainFirst.Unconditional.Polygon.Caps.Degree
