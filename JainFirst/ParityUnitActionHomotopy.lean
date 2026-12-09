module

public import JainFirst.ParityHomologyContraction
public import JainFirst.HomotopyUnitQuiver
import all JainFirst.HomotopyUnitQuiver

/-!
# Odd homotopies for the two old-unit actions

Over a field, a chain map which vanishes on cohomology is null-homotopic.
The parity contraction gives an explicit odd choice. Applied to the difference
between the identity and either old-unit action, this supplies the binary
corrections required by the e⁺/f extension. The equations hold on all cochains,
not merely on cycles.

The input order is the project's path order. Thus `homotopyLeftOld a` is the
correction for FK6's `m₂(a,f)`, and `oldRightHomotopy a` is the correction for
FK6's `m₂(f,a)`. These are operations on one old input and one formal homotopy
input. The full
mixed higher-arity Stasheff construction is a separate problem.
-/

public noncomputable section

open TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.ParityContraction

universe uK uM uH

variable {K : Type uK} [CommRing K]
  {M : Type uM} [AddCommGroup M] [Module K M]
  {H : Type uH} [AddCommGroup H] [Module K H]
  {d : Module.End K M} (c : LinearSpecialContraction d (0 : Module.End K H))

/-- The standard null-homotopy operator for a map with zero cohomology action. -/
def nullHomotopy (T : Module.End K M) : Module.End K M :=
  c.homotopy ∘ₗ T + c.incl ∘ₗ c.proj ∘ₗ T ∘ₗ c.homotopy

/-- A chain endomorphism with zero action on the retract is null-homotopic. -/
theorem nullHomotopy_equation (T : Module.End K M)
    (hchain : T ∘ₗ d = d ∘ₗ T) (hzero : c.proj ∘ₗ T ∘ₗ c.incl = 0) (x : M) :
    d (nullHomotopy c T x) + nullHomotopy c T (d x) = T x := by
  have hi (y : H) : d (c.incl y) = 0 := by
    simp
  have hp (y : M) : c.proj (d y) = 0 := by
    simp
  have hT (y : M) : T (d y) = d (T y) := LinearMap.congr_fun hchain y
  have hz (y : H) : c.proj (T (c.incl y)) = 0 :=
    LinearMap.congr_fun hzero y
  have hcx (y : M) : d (c.homotopy y) + c.homotopy (d y) = y - c.incl (c.proj y) :=
    LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM y
  have hpTx : c.proj (T x) = c.proj (T (c.homotopy (d x))) := by
    have hh := congrArg (fun y ↦ c.proj (T y)) (hcx x)
    simp only [map_add, map_sub, hT, hp, hz, zero_add, sub_zero] at hh
    exact hh.symm
  simp only [nullHomotopy, LinearMap.add_apply, LinearMap.comp_apply, map_add, hi, add_zero]
  rw [hT, ← add_assoc, hcx, ← hpTx]
  abel

/-- The standard null-homotopy is odd when the contraction is graded and the map is even. -/
theorem nullHomotopy_isHomogeneous (G : InternalGrading K M (ZMod 2))
    (J : InternalGrading K H (ZMod 2))
    (hi : TauCeti.LinearMap.IsHomogeneous c.incl J.piece G.piece (0 : ZMod 2))
    (hp : TauCeti.LinearMap.IsHomogeneous c.proj G.piece J.piece (0 : ZMod 2))
    (hh : TauCeti.LinearMap.IsHomogeneous c.homotopy G.piece G.piece (1 : ZMod 2))
    (T : Module.End K M)
    (hT : TauCeti.LinearMap.IsHomogeneous T G.piece G.piece (0 : ZMod 2)) :
    TauCeti.LinearMap.IsHomogeneous (nullHomotopy c T) G.piece G.piece (1 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  change c.homotopy (T x) + c.incl (c.proj (T (c.homotopy x))) ∈ _
  apply Submodule.add_mem
  · simpa only [add_zero] using hh.map_mem (hT.map_mem hx)
  · simpa only [add_zero] using hi.map_mem (hp.map_mem (hT.map_mem (hh.map_mem hx)))

end JainFirst.ParityContraction

namespace JainFirst.AInfinityCategory

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits)

/-- The difference between the identity and composition with the source old unit. -/
def leftUnitDefect (X Y : O) : Module.End K (Q.hom X Y) :=
  LinearMap.id - C.m.comp X X Y (U.cycle X)

/-- The difference between the identity and composition with the target old unit. -/
def rightUnitDefect (X Y : O) : Module.End K (Q.hom X Y) :=
  LinearMap.id - (C.m.comp X Y Y).flip (U.cycle Y)

private theorem leftUnitDefect_chain (X Y : O) :
    leftUnitDefect C U X Y ∘ₗ C.m.differential X Y =
      C.m.differential X Y ∘ₗ leftUnitDefect C U X Y := by
  apply LinearMap.ext
  intro x
  simp only [leftUnitDefect, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, C.differential_comp, LinearMap.mem_ker.mp (U.cycle X).property,
    map_zero, LinearMap.zero_apply, zero_add]

private theorem rightUnitDefect_chain (X Y : O) :
    rightUnitDefect C U X Y ∘ₗ C.m.differential X Y =
      C.m.differential X Y ∘ₗ rightUnitDefect C U X Y := by
  apply LinearMap.ext
  intro x
  simp only [rightUnitDefect, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.flip_apply, map_sub, C.differential_comp,
    LinearMap.mem_ker.mp (U.cycle Y).property, map_zero, add_zero]

private theorem leftUnitDefect_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (leftUnitDefect C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (0 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  change x - C.m.comp X X Y (U.cycle X) x ∈ _
  rw [add_zero]
  exact Submodule.sub_mem _ hx (by simpa using C.comp_mem_grade X X Y (U.even X) hx)

private theorem rightUnitDefect_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (rightUnitDefect C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (0 : ZMod 2) := by
  apply TauCeti.LinearMap.isHomogeneous_def.mpr
  intro p x hx
  change x - C.m.comp X Y Y x (U.cycle Y) ∈ _
  rw [add_zero]
  exact Submodule.sub_mem _ hx (by simpa using C.comp_mem_grade X Y Y hx (U.even Y))

private theorem leftUnitDefect_retract_zero (X Y : O) :
    (C.homCohomologyContraction X Y).proj ∘ₗ leftUnitDefect C U X Y ∘ₗ
      (C.homCohomologyContraction X Y).incl = 0 := by
  apply LinearMap.ext
  intro a
  let z : C.Cycles X Y := ⟨(C.homCohomologyContraction X Y).incl a,
    (Q.grading X Y).parityContraction_incl_mem_ker
      (C.differential_isHomogeneous X Y) (C.differential_sq X Y) a⟩
  obtain ⟨b, hb⟩ := U.left X Y z
  have he : leftUnitDefect C U X Y z = C.m.differential X Y (-b) := by
    change (z : Q.hom X Y) - C.m.comp X X Y (U.cycle X) z = _
    rw [map_neg, hb]
    abel
  change (C.homCohomologyContraction X Y).proj (leftUnitDefect C U X Y z) = 0
  rw [he]
  simp

private theorem rightUnitDefect_retract_zero (X Y : O) :
    (C.homCohomologyContraction X Y).proj ∘ₗ rightUnitDefect C U X Y ∘ₗ
      (C.homCohomologyContraction X Y).incl = 0 := by
  apply LinearMap.ext
  intro a
  let z : C.Cycles X Y := ⟨(C.homCohomologyContraction X Y).incl a,
    (Q.grading X Y).parityContraction_incl_mem_ker
      (C.differential_isHomogeneous X Y) (C.differential_sq X Y) a⟩
  obtain ⟨b, hb⟩ := U.right X Y z
  have he : rightUnitDefect C U X Y z = C.m.differential X Y (-b) := by
    change (z : Q.hom X Y) - C.m.comp X Y Y z (U.cycle Y) = _
    rw [map_neg, hb]
    abel
  change (C.homCohomologyContraction X Y).proj (rightUnitDefect C U X Y z) = 0
  rw [he]
  simp

/-- An odd homotopy between the identity and the source old-unit action. -/
def leftUnitHomotopy (X Y : O) : Module.End K (Q.hom X Y) :=
  ParityContraction.nullHomotopy (C.homCohomologyContraction X Y) (leftUnitDefect C U X Y)

/-- An odd homotopy between the identity and the target old-unit action. -/
def rightUnitHomotopy (X Y : O) : Module.End K (Q.hom X Y) :=
  ParityContraction.nullHomotopy (C.homCohomologyContraction X Y) (rightUnitDefect C U X Y)

/-- The source old-unit action is homotopic to the identity on all cochains. -/
theorem leftUnitHomotopy_equation (X Y : O) (a : Q.hom X Y) :
    C.m.differential X Y (leftUnitHomotopy C U X Y a) +
      leftUnitHomotopy C U X Y (C.m.differential X Y a) =
        a - C.m.comp X X Y (U.cycle X) a :=
  ParityContraction.nullHomotopy_equation _ _ (leftUnitDefect_chain C U X Y)
    (leftUnitDefect_retract_zero C U X Y) a

/-- The target old-unit action is homotopic to the identity on all cochains. -/
theorem rightUnitHomotopy_equation (X Y : O) (a : Q.hom X Y) :
    C.m.differential X Y (rightUnitHomotopy C U X Y a) +
      rightUnitHomotopy C U X Y (C.m.differential X Y a) =
        a - C.m.comp X Y Y a (U.cycle Y) :=
  ParityContraction.nullHomotopy_equation _ _ (rightUnitDefect_chain C U X Y)
    (rightUnitDefect_retract_zero C U X Y) a

/-- The source old-unit homotopy is odd. -/
theorem leftUnitHomotopy_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (leftUnitHomotopy C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) :=
  ParityContraction.nullHomotopy_isHomogeneous _ _ _
    (C.homCohomologyContraction_incl_isHomogeneous X Y)
    (C.homCohomologyContraction_proj_isHomogeneous X Y)
    (C.homCohomologyContraction_homotopy_isHomogeneous X Y) _
    (leftUnitDefect_isHomogeneous C U X Y)

/-- The target old-unit homotopy is odd. -/
theorem rightUnitHomotopy_isHomogeneous (X Y : O) :
    TauCeti.LinearMap.IsHomogeneous (rightUnitHomotopy C U X Y)
      (Q.grading X Y).piece (Q.grading X Y).piece (1 : ZMod 2) :=
  ParityContraction.nullHomotopy_isHomogeneous _ _ _
    (C.homCohomologyContraction_incl_isHomogeneous X Y)
    (C.homCohomologyContraction_proj_isHomogeneous X Y)
    (C.homCohomologyContraction_homotopy_isHomogeneous X Y) _
    (rightUnitDefect_isHomogeneous C U X Y)

end JainFirst.AInfinityCategory

namespace JainFirst.AInfinityCategory.HomotopyUnitExtension

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q)
  (U : C.CohomologicalUnits)

/-- The binary correction for a source homotopy generator and an old cochain. -/
def homotopyLeftOld (X Y : O) : Q.hom X Y →ₗ[K] (quiver C).hom X Y :=
  includeHom C X Y ∘ₗ leftUnitHomotopy C U X Y

/-- The binary correction for an old cochain and a target homotopy generator. -/
def oldRightHomotopy (X Y : O) : Q.hom X Y →ₗ[K] (quiver C).hom X Y :=
  includeHom C X Y ∘ₗ rightUnitHomotopy C U X Y

private theorem unary_includeHom (X Y : O) (a : Q.hom X Y) :
    unary C U X Y (includeHom C X Y a) = includeHom C X Y (C.m.differential X Y a) :=
  (homContraction C U X Y).dM_incl_apply a

/-- The source mixed correction satisfies the arity-two equation forced by `d f = e⁺ - e`. -/
theorem homotopyLeftOld_equation (X Y : O) (a : Q.hom X Y) :
    unary C U X Y (homotopyLeftOld C U X Y a) +
      homotopyLeftOld C U X Y (C.m.differential X Y a) =
        includeHom C X Y a - includeHom C X Y (C.m.comp X X Y (U.cycle X) a) := by
  change unary C U X Y (includeHom C X Y (leftUnitHomotopy C U X Y a)) +
    includeHom C X Y (leftUnitHomotopy C U X Y (C.m.differential X Y a)) = _
  rw [unary_includeHom, ← map_add, leftUnitHomotopy_equation, map_sub]

/-- The target mixed correction satisfies the arity-two equation forced by `d f = e⁺ - e`. -/
theorem oldRightHomotopy_equation (X Y : O) (a : Q.hom X Y) :
    unary C U X Y (oldRightHomotopy C U X Y a) +
      oldRightHomotopy C U X Y (C.m.differential X Y a) =
        includeHom C X Y a - includeHom C X Y (C.m.comp X Y Y a (U.cycle Y)) := by
  change unary C U X Y (includeHom C X Y (rightUnitHomotopy C U X Y a)) +
    includeHom C X Y (rightUnitHomotopy C U X Y (C.m.differential X Y a)) = _
  rw [unary_includeHom, ← map_add, rightUnitHomotopy_equation, map_sub]

/-- The source mixed correction shifts parity by one. -/
theorem homotopyLeftOld_mem_grade (X Y : O) {p : ZMod 2} {a : Q.hom X Y}
    (ha : a ∈ (Q.grading X Y).piece p) :
    homotopyLeftOld C U X Y a ∈ ((quiver C).grading X Y).piece (p + 1) :=
  HomotopyUnitPair.inclusion_mem_grade (Q.grading X Y)
    ((leftUnitHomotopy_isHomogeneous C U X Y).map_mem ha)

/-- The target mixed correction shifts parity by one. -/
theorem oldRightHomotopy_mem_grade (X Y : O) {p : ZMod 2} {a : Q.hom X Y}
    (ha : a ∈ (Q.grading X Y).piece p) :
    oldRightHomotopy C U X Y a ∈ ((quiver C).grading X Y).piece (p + 1) :=
  HomotopyUnitPair.inclusion_mem_grade (Q.grading X Y)
    ((rightUnitHomotopy_isHomogeneous C U X Y).map_mem ha)

end JainFirst.AInfinityCategory.HomotopyUnitExtension
