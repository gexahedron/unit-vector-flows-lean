# Independent topology-tail subcheck of TD1

Verdict: **ESTABLISHED, conditional on the unchanged exact raw-family and once-selected ray premises.** This subcheck addresses only the topology and original physical-scale readback, not the analytic construction of the nearby source zero.

I read the raw sources `JainFirst/Topology/ProperRay.lean`, `ProperRayFinitePrefixes.lean`, `ProperRayLastHits.lean`, `JainFirst/NativeInterface/Boundary.lean`, `JainFirst/NativeInterface/V2/Gluing.lean`, and the actual `blueprint/milestones.json` coverage record and `discCofinalCollars` selected-family record. I ran no builds or author checking code and changed no canonical files.

## Exact data retained

For the same original face, correction family C, common admissible scale range and positive epsilon0 selected once below its thresholds, let

    c(t) = [g_(epsilon0/(t+1))],  t >= 0.

The `discCofinalCollars` record at milestones.json:1453ff fixes this raw curve in the ORIGINAL class-B/full-index-two quotient, chooses the WHOLE gamma/theta/exact-tail tuple ONCE, and defines the collar at u in (0,1) by gamma(1/u), with literal representative g_(epsilon0/(theta(1/u)+1)). The physical scale is this old epsilon. It is not u.

`ExactProperRay` at ProperRay.lean:199ff provides:

- t_(n+1) >= t_n+1;
- gamma((n,infinity)) = c((t_n,infinity));
- gamma(r)=c(theta(r));
- theta(n)=t_n;
- theta(r) in [t_n,t_n+1] if n<r<n+1;
- prefix boundedness and cofinal/sequence readbacks.

`oldTail` is literally the image of STRICT old times (ProperRayFinitePrefixes.lean:27), and the reverse inclusion of `image_rayAbove_eq_oldTail` is actually proved by the open/closed separation argument (ProperRay.lean:93ff). A mere forward tail inclusion would not suffice.

## Independent deduction of every physical bound

Write t_n for the real value of the selected old time. Since t_0 >= 0 and t_(n+1)>=t_n+1, induction gives t_n>=n and monotonicity of t_n. If r>n, distinguish r an integer or not. At an integer k>n, `reader_integer` gives theta(r)=t_k>=t_n. Otherwise k=floor(r)>=n and the strict slab clause gives theta(r)>=t_k>=t_n. Thus

    r>n  ==>  epsilon0/(theta(r)+1) <= epsilon0/(t_n+1).

Given ANY positive original bound b, select n>=1 large enough that epsilon0/(t_n+1)<b. This is possible since t_n>=n. If the analytic deduction has already given each original approaching quotient point as [g_(epsilon_m)] with the SAME original C and epsilon_m->0, eventually

    0 < epsilon_m < epsilon0/(t_n+1).

Then s_m=epsilon0/epsilon_m-1 is a nonnegative old time and s_m>t_n. Hence

    [g_(epsilon_m)] = c(s_m) in c((t_n,infinity))
                    = gamma((n,infinity)).

Choose its gamma parameter r_m>n. The originally chosen gamma is injective, so this is also the unique parameter in that chosen collar. Its chosen literal representative is g_(epsilon0/(theta(r_m)+1)), whose physical scale is <b by the preceding estimate. Equality of raw curve values at distinct old times causes no problem: s_m and theta(r_m) need not coincide. The proof bounds theta(r_m) directly rather than attempting to identify old times.

The n>=1 restriction ensures the same point belongs to the actual collar u=1/r in (0,1), and u is its unique selected collar parameter. Both the strict-tail equality and the theta readback concern the same selected gamma tuple; changing the tuple by sequence or by b would not meet the original contract.

## Endpoint and native contract

The raw fields also supply the exact endpoint equivalence: original epsilon(theta(r_m))->0 iff theta(r_m)->infinity iff r_m->infinity iff u_m=1/r_m->0. For the middle reverse implication one needs the supplied prefix-bounded/sequence readback, not cofinality of theta alone. Neither continuity of theta nor eventual injectivity of c is required.

`NativeInterface.EndGluingAcceptance` (Boundary.lean:79ff) additionally requires exact class equality and equivalence with the original convergence predicate, while V2 `NativeEndGluingAcceptance` also supplies actual native representatives and uniform frame realizations. This subcheck does not manufacture these facts. In particular full raw native convergence and its signed labelled-class hypothesis must remain supplied for the same C, nodes, marked face and original epsilon. The topology proof only transfers the already fixed literal representatives through the pointwise reader. No class addition follows from the tail argument.

No additional topological action is needed once those exact existing premises are paid. The generic proper-ray action remains charged according to its present graph status; source existence alone is not a new receipt or acceptance claim.
