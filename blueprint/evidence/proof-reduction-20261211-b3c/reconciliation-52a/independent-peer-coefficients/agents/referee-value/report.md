# Independent referee: H value uniqueness

Base5540b7a7cd6707adc3952da36af914702e7d9579. I independently checked `/private/tmp/homotopy-gluing-b3c/value-uniqueness-addendum.md` against the full original composition/end value-uniqueness contracts and the actual source bodies. No builds, canonical edits, Git mutation or subagents.

## Verdict

**ESTABLISHED for both mathematical reductions, with the integration qualifications below.** Two value-uniqueness Open actions can be retired with zero new native/geometric adapters. This verdict relies on the **actual common compact coefficient construction** independently checked in `/private/tmp/referee-homotopy-nonlinear-b3c/report.md`, including that report's corrections. It is not inferred from its source-norm quadratic estimate.

The new proof does derive the stronger value-form remainder on **every** original regional state with sufficiently small physical continuous values (and small actual sigma at end breaking), before any small source-norm conclusion. It retains the full original parameter derivative, original inverse and norm, both pair coordinates, original centre residual, and the same original Newton ball/correction C.

## 1. Composition is a literal generic all-regional value estimate

`ContinuationBreakingValueUniqueness/Core.lean:168–182` proves

```
||remainder (T.spatialSection ...) (T.spatialLinearization ...) x||
  ≤ 2L ||T.fullBoundedValue x|| ||x||
```

for x in the original region and `||T.fullBoundedValue x||<r`, assuming the actual principal and fibre-Hadamard coefficients have the displayed fibre-Lipschitz bounds on that smaller fibre ball. The type has **no source-ball, equation-zero or selected-C hypothesis**. The body at188–231 estimates the literal coefficient differences against the original already-weighted triple jet and takes its L4 norm. This is precisely why large raw derivatives do not invalidate the value bound.

The offset version235–254 retains an arbitrary nonzero offset and takes the **actual Frechet derivative** at0; the framed version273–295 rewrites the identical original restored section via its section_eq field. Its K is arbitrary, so an actual H_T framed equation is within the binder; the fixed-K family constructor is not being applied to H.

The already checked common finite-clock coefficient construction supplies L and r before T, using the exact current natural-readout/compact true-jet binding of the still-Open composition frame producer. No new geometric assumption is added. Thus for **every** original regional y with values v≤nu<r,

```
||N_T(y)|| ≤ K v ||y|| ≤ K nu ||y||.
```

This controls all source norms, not merely y inside the Newton radius.

## 2. End breaking: actual all-state equation and derivative

Use the original X_R,Y_R,trace planes,positive weight,original sigma interval,canonical relativeMovingTube and original offset e_R. `MovingTube.lean:87–100` gives the same value reader,radius,core,region by rfl for every sigma. `MovingFreeze.lean:48–59,72–98` gives all-target neighborhood identity and full all-fibre zeroth equality on the fixed physical tails |s|≥|tau0|+3. This suffices for sigma and mixed derivatives there to vanish; a selected-zero-only tail assertion would not suffice.

Write bg_R for the true original source jet background, P for the actual principal, f for the actual zeroth and B for the **fibre Hadamard factor of f**, with sigma among its parameters. The exact all-completed-state formula, in the same L4 target, is

```
F_R(x,sigma)=e_R+As x+P(sigma,bg_R,V_Rx)At x
                       +B(sigma,bg_R,V_Rx)A0 x+c_R(sigma),
c_R(sigma)=w*[f(sigma,bg_R,0)-f(0,bg_R,0)],  w=exp(delta|s|).
```

This follows from `Floer/V4/PairExistence/SpatialStripOffsetEquation.lean:56–85` (arbitrary nonzero offset and all regional completed states), `Analysis/RelativeJetSection.lean:87–95` (literal relative differences on weighted slots), exact all-state freezing to remove the source cutoff, and `Analysis/LocalHadamardFactor.lean:74–77` (fibre factorization without a zero base value). Smoothness of that factor is50–71. In particular no native-solution centre or small source norm is smuggled into this identity.

The true derivative at(0,0) is

```
D_R(h,a)=As h+P(0,bg_R,0)At h+B(0,bg_R,0)A0 h+c_R'(0)a.
```

State derivatives of coefficient maps multiply At0=A00=0, so no additional terms occur. `Native/SpatialRelativeSection.lean:161–201`, `spatialRelativeSection_parameter_at_center`, has **no hzero premise** and identifies the actual unfactored parameter column as the weighted derivative of the complete zeroth residual. The actual f contains the inverse frame/shear and physical map. Therefore c_R'(0) automatically includes the derivative of the inverse frame multiplying the original **nonzero** preglue residual. It is not the derivative of the Hamiltonian alone with a frozen frame.

e_R is independent of sigma in this original relative-plus-offset constructor. This does **not** make F_R(0,sigma) constant: its actual variation is c_R(sigma), retained throughout.

## 3. Fresh value estimate for every regional pair

Choose fixed r1 below the original common finite-dimensional fibre radius and s1 below the original eta interval; take smaller closed balls strictly inside those open domains. The common compact coefficient data and C-infinity Hadamard factor give one L such that, for every actual bg_R(z), |sigma|≤s1 and |v|≤r1,

```
||P(sigma,bg_R(z),v)-P(0,bg_R(z),0)|| ≤ L(|sigma|+||v||),
||B(sigma,bg_R(z),v)-B(0,bg_R(z),0)|| ≤ L(|sigma|+||v||).
```

The segment(t sigma,t v) stays in the actual sigma/fibre domain. These are pointwise coefficient bounds on the **whole smaller fibre ball**, independent of the Banach source norm. Thus every regional x whose value norm is≤r1/2 satisfies them at every source point, regardless of its raw derivative size.

The parameter-only c_R has fixed physical support[-L_e,L_e]×(0,1), L_e=|tau0|+3, independent of R. Smooth compact coefficient differentiation followed by the original finite-window multiplier gives

```
||c_R''(sigma)||_L4 ≤ C_f exp(delta L_e)(2L_e)^(1/4)=C_c,
||c_R(sigma)-c_R'(0)sigma|| ≤ (C_c/2)|sigma|².
```

This differentiates an L4-valued finite-window map, rather than assuming pointwise smoothness controls an infinite-strip norm. No exp(delta R) factor or weighted translation is used.

For p=(x,sigma), v=||V_Rx||_infinity and s=|sigma|, subtracting e_R and the **actual D_R p** gives the exact remainder

```
N_R(p)=[P(sigma,bg_R,V_Rx)-P(0,bg_R,0)]At x
      +[B(sigma,bg_R,V_Rx)-B(0,bg_R,0)]A0 x
      +c_R(sigma)-c_R'(0)sigma.
```

A0,As,At are the original weighted raw-slot projections (`StripSpatialSection.lean:37–38`, `StripNonlinearSection.lean:37–44`) with uniform norm bound C_A. L-infinity coefficient multiplication into original L4 yields

```
||N_R(p)|| ≤ 2C_A L(v+s)||x||+(C_c/2)s²
           ≤ (2C_A L+C_c/2)(v+s)||p||.
```

The last inequality uses only ||x||≤||p|| and |sigma|≤||p|| in the **original max product norm**. No source-norm bound on p was used. This is a new derivation of the value-form estimate from the exact quasilinear residual, not an implication from `||N(p)||≤C||p||²`.

The optional augmented BCF reader `(V_Rx(z),sigma)` has norm max(v,s), so original separate premises v≤nu and s≤nu imply `||N_R(p)||≤2K nu||p||`. This augmented reader is only a bounded-value observation on the original product Banach source. The constant sigma function is **not** installed as a new global weighted W1,4 component; that would be unjustified on the infinite strip. The author does not make that invalid substitution.

## 4. Original inverse range, absorption and same-C pair equality

For composition the original inverse Q_T of the actual D_T has full range and norm≤M. For end breaking let H_R=ker(lambda_R)×Real with its original inherited product norm. The original uniform inverse says D_R restricted to H_R is an isomorphism with inverse norm≤M. Composing that inverse with the isometric inclusion into X_R×Real gives

```
D_R Q_R=id,  ||Q_R||≤M,  range Q_R=H_R.
```

The unknown(y,sigma) is in this range by its original phase premise. This keeps sigma as its actual second coordinate; the continuation component w and sigma are never phase-normalized.

For every such zero, choose nu>0 before the neck with2M Knu≤1 in composition or4M Knu≤1 at end breaking. The all-regional value estimate supplies exactly the hypothesis of `Polygon/Close/SliceValueClose.lean:72–86`, `norm_le_of_zero_mem_range`, whose E is arbitrary and therefore permits the actual product source. Its body rewrites the same zero as Q of its actual linearized equation and absorbs the remainder; it has no small source-ball hypothesis. It gives

```
||y||≤2M||F_T(0)||                    (composition),
||(y,sigma)||≤2M||F_R(0,0)||          (end breaking).
```

The composition estimate is precisely the original additionally requested quantitative norm bound. End breaking controls the **entire pair**.

The original preglue error tends to0 in the identical original target. Increase only the permitted neck threshold until2M||e_neck||≤r_C, where r_C is the original common positive Newton uniqueness radius of the once-chosen C. Hence each formerly arbitrary small-valued regional zero now lies in the same original Newton ball and inverse range. `SliceValueClose.lean:91–99`, `eq_of_zero_mem_range_of_remainder_value`, applies the original huniq to this very zero. Alternatively the same-range quadratic comparison at `ContinuationBreakingValueUniqueness/Core.lean:122–151` proves literal equality.

No new correction is selected. In the end case the conclusion is the **pair equality**

```
(y,sigma)=(x_(e,R),sigma_(e,R)).
```

Thus tau0+sigma is the actual originally selected homotopy time, not tau0. This verifies the exact original contract for both attachment signs and all configurations in the retained finite carrier.

## Integration qualifications and ledger

Retire only composition-value-uniqueness and end-breaking-value-uniqueness. Both have sole surviving direct consumer `cylindrical-comparison--identify-end-complexes` at baseline5540. Conservatively substitute their original uniform-inverse, nonlinear-remainder and equation-continuity prerequisites there, then apply any **separately accepted** recursive substitutions for those removed nonlinear/continuity actions. This referee does not independently retire a continuity node. Retain the original pointwise coherent-C construction, full radius uniqueness, original residual decay, actual phase, frames, weighted norms and common selected witnesses in consumer evidence.

Archive the full old records/source references. No new coefficient packet may be presumed from bare numerical frame bounds: the previously verified current natural-readout/compact true-jet/actual relative-section binding must remain explicit. The finite-clock scale correction `relativeScale=gate*exp(-T)` from the nonlinear referee still applies to that shared construction.

Source line corrections to the author are editorial: the abstract absorption/uniqueness theorem heads are SliceValueClose72 and91 (not81/102); the current exact Hadamard factorization is LocalHadamardFactor74 (not94). These do not change the proof.

Net extra Open change: **−2; new Open adapters0**. No new exported Lean theorem acceptance or source/status promotion is asserted. Weighted coordinates, full-strip closeness, original phase construction, physical jets, class/index/energy convergence, native topology, proper-ray and two-sided coverage all retain their duties. No compiles or canonical changes were made.
