module

public import JainFirst.Pairwise.TrineLowEnergyWeights

/-! Winding parity descends from the actual upper boundary of a native strip
to its translation class. Reparametrization homotopy gives the descent, and
the actual two-element moduli enumeration computes the marked coefficient sum. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold BigOperators

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeTorusWeights BoundaryWindingParity
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The first angle of either prescribed chord is the common semicircle endpoint. -/
theorem nativeFirstAngle_globalArcTorusPoint (other input : Bool) :
    nativeFirstAngle (globalArcTorusPoint other input)=semicirclePoint (2*Real.pi) input := by
  change nativeFirstAngle ⟨circleMap other (axisPoint (endAngle false input)),_⟩=_
  rw [nativeFirstAngle_axisPoint]
  cases input
  · simp [endAngle,semicirclePoint]
  · congr 1
    dsimp [endAngle,arcEnd,semicirclePoint]
    ring

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian ε p) (other : Bool)

/-- The literal upper boundary of an actual prescribed native strip. -/
def prescribedStripTorusPath
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian ε p) (other : Bool)
    (u : Strip D (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) :
    Path (globalArcTorusPoint other false) (globalArcTorusPoint other true) where
  toFun s := ⟨u.map (s,1),by rw [← globalEquators_eq_nativeLabels]; exact u.atUpper s⟩
  continuous_toFun :=
    (u.map.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (u.atOutput 1)
  target' := Subtype.ext (u.atInput 1)

/-- The actual first angle along that upper boundary, with the fixed endpoint names. -/
def prescribedStripAnglePath
    (u : Strip D (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) :
    Path (semicirclePoint (2*Real.pi) false) (semicirclePoint (2*Real.pi) true) :=
  ((prescribedStripTorusPath D ε hH other u).map nativeFirstAngle.continuous).cast
    (nativeFirstAngle_globalArcTorusPoint other false).symm
    (nativeFirstAngle_globalArcTorusPoint other true).symm

/-- Translating the actual strip only reparametrizes its upper boundary and
therefore preserves its boundary-path homotopy class. -/
theorem prescribedStripAnglePath_homotopic_of_translation
    (u v : Strip D (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false))
    (a : ℝ) (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t)=v.map (stripParameter (s+a),t)) :
    (prescribedStripAnglePath D ε hH other u).Homotopic
      (prescribedStripAnglePath D ε hH other v) := by
  have hm : u.map=compactStripShift a v.map := by
    apply compactStripMap_ext
    intro s t
    rw [compactStripShift_finite]
    exact ha s t
  let r := JainFirst.Native.BlockG2.lengthShift a
  have hr : Continuous r := JainFirst.Native.BlockG2.continuous_lengthShift.comp
    (continuous_const.prodMk continuous_id)
  have h₀ : r 0=0 := JainFirst.Native.BlockG2.lengthShift_start a
  have h₁ : r 1=1 := JainFirst.Native.BlockG2.lengthShift_finish a
  have he : prescribedStripAnglePath D ε hH other u=
      (prescribedStripAnglePath D ε hH other v).reparam r hr h₀ h₁ := by
    ext t
    change nativeFirstAngle (prescribedStripTorusPath D ε hH other u t)=
      nativeFirstAngle (prescribedStripTorusPath D ε hH other v (r t))
    apply congrArg nativeFirstAngle
    apply Subtype.ext
    change u.map (t,1)=v.map (JainFirst.Native.BlockG2.lengthShift a t,1)
    simpa only [compactStripShift_apply] using
      congrArg (fun m : C(Square,TrineProduct) ↦ m (t,1)) hm
  rw [he]
  exact ⟨(Path.Homotopy.reparam (prescribedStripAnglePath D ε hH other v) r hr h₀ h₁).symm⟩

/-- Winding parity of the actual upper boundary of a native translation class. -/
def prescribedModuliOddMark
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi)) (semicirclePoint (2*Real.pi) b))
    (q : StripModuli (prescribedArcChord D ε hH other true)
      (prescribedArcChord D ε hH other false)) : Bool :=
  Quotient.lift
    (fun u ↦ oddMark (i := false) (j := true) reference
      (prescribedStripAnglePath D ε hH other u.val))
    (fun u v h ↦ by
      obtain ⟨a,ha⟩ := h
      exact oddMark_homotopic reference
        (prescribedStripAnglePath_homotopic_of_translation D ε hH other u.val v.val a ha)) q

variable
  (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators,
    ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)

/-- The quotient-descended actual mark agrees with the previously computed arc mark. -/
theorem prescribedModuliOddMark_arc (negative : Bool) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi)) (semicirclePoint (2*Real.pi) b)) :
    prescribedModuliOddMark D ε hH other reference
      (prescribedArcClass D ε hH hJ other negative hε)=
        globalArcOddMark negative ε hε reference := by
  change oddMark (i := false) (j := true) reference
      (prescribedStripAnglePath D ε hH other (prescribedArcStrip D ε hH hJ other negative hε))=
    oddMark (i := false) (j := true) reference (globalArcAnglePath negative ε hε)
  congr 1
  ext s
  exact (globalArcAnglePath_eq_boundary other negative ε hε s).symm

/-- The actual marked coefficient sum over the actual filtered native quotient
is the nonzero coefficient of one semicircle. -/
theorem prescribedLowEnergyModuli_marked_weight_sum {F : Type} [Field F]
    (lambda : Fin 3 → Fˣ) (C : ℝ) (hC : 2≤C) (hε : 0<ε)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi)) (semicirclePoint (2*Real.pi) b))
    [Fintype (TrineLowEnergyModuli D ε hH C other)]
    (hbij : Function.Bijective (prescribedLowEnergyArc D ε hH hJ C hC hε other)) :
    (∑ q : TrineLowEnergyModuli D ε hH C other,
      if prescribedModuliOddMark D ε hH other reference q.val then
        (trineModuliWeight lambda q.val : F) else 0)=
      (globalArcWeight lambda other false ε hε : F) := by
  have hs := hbij.sum_comp
    (fun q : TrineLowEnergyModuli D ε hH C other ↦
      if prescribedModuliOddMark D ε hH other reference q.val then
        (trineModuliWeight lambda q.val : F) else 0)
  rw [← hs]
  simp only [prescribedLowEnergyArc,prescribedModuliOddMark_arc,
    trineModuliWeight_prescribedArcClass,Fintype.sum_bool]
  rw [add_comm]
  exact globalArcWeight_marked_pair_sum lambda other ε hε reference

/-- The local marked native count is obtained from the constructed quotient
and actual boundary winding, with no supplied classification or marking rule. -/
theorem exists_scaledTrine_lowEnergy_marked_weight_sum {F : Type} [Field F]
    (lambda : Fin 3 → Fˣ)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t,p)=globalHamiltonian 1 p)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (C : ℝ) (hC : 2≤C)
    (reference : ∀ b, Path (0 : AddCircle (2*Real.pi)) (semicirclePoint (2*Real.pi) b)) :
    ∃ ε₀ > 0, ∀ ε (hε : ε ∈ Ioo (0 : ℝ) ε₀), ∀ other : Bool,
      ∃ e : Bool ≃ TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
        letI := Fintype.ofEquiv Bool e
        (∑ q : TrineLowEnergyModuli (D.scaleHamiltonian ε) ε
            (scaleHamiltonian_trine_hamiltonian D hH ε) C other,
          if prescribedModuliOddMark (D.scaleHamiltonian ε) ε
              (scaleHamiltonian_trine_hamiltonian D hH ε) other reference q.val then
            (trineModuliWeight lambda q.val : F) else 0)=
          (globalArcWeight lambda other false ε hε.1 : F) := by
  obtain ⟨ε₀,hε₀,hbij⟩ := exists_scaledTrine_lowEnergy_arc_bijective D hH hK hinter hJ C hC
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε other
  let e := Equiv.ofBijective _ (hbij ε hε other)
  refine ⟨e,?_⟩
  let _ := Fintype.ofEquiv Bool e
  exact prescribedLowEnergyModuli_marked_weight_sum (D.scaleHamiltonian ε) ε
    (scaleHamiltonian_trine_hamiltonian D hH ε) other
    (scaleHamiltonian_structure_on_intersection D ε hinter hJ)
    lambda C hC hε.1 reference (hbij ε hε other)

end JainFirst.Pairwise.TrineAmbient
