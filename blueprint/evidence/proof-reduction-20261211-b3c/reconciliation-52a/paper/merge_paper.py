#!/usr/bin/env python3
"""Semantic paper reconciliation; reads Git-exported inputs, writes tmp only."""
from pathlib import Path
import hashlib,json,re,difflib

D=Path(__file__).resolve().parent
ours=(D/'ours.tex').read_text();peer=(D/'peer.tex').read_text();base=(D/'base.tex').read_text()
merged=ours

# Preserve the peer's initial weight cap and its exact weighted scale estimate.
weight=r'''Choose the common exponential weight initially with $0<\delta<1$,
as well as below all endpoint spectral gaps and decay bounds, before
selecting the comparison members and their auxiliary parameters.
The endpoint admissibility conditions hold for every positive weight
below a common cap, so imposing this extra bound preserves the same
selection order. Keep that one weight throughout the argument.
'''
anchor='one curvature allowance, which is added to the geometric area bound.\n'
assert merged.count(anchor)==1 and weight in peer
merged=merged.replace(anchor,anchor+weight)
scale=r'''On either translated window, whose width is fixed, $|s|\le T+C$.
Thus the chosen scale satisfies
\[
 e^{\delta|s|}\alpha(T)
 \le e^{\delta C}e^{-(1-\delta)T}\qquad(T\ge1).
\]
This is the positive decay rate contributed by the relative parameter
in the weighted estimates; its use retains the initially chosen weight.
'''
anchor='exactly the selected comparisons $P^\\pm_{b_\\pm}$.\n'
assert merged.count(anchor)==1 and scale in peer
merged=merged.replace(anchor,anchor+scale)

start=merged.index(r'\paragraph{Local convergence for the homotopy.}')
end=merged.index(r'\paragraph{Matching the extracted levels.}',start)
passage=r'''\paragraph{Local convergence for the homotopy.}
Fix the selected relative parameter $c_*$ and write
$H_\tau=H_{\tau,c_*}$. Put $S=\mathbb R\times[0,1]$.
Fix the small-energy constants before choosing any sequence.
After straightening the moving boundary, the local forms used
for the uniform estimate are compact families of graph equations.
For each form $i$, retain a graph threshold $d_i>0$ and
an energy comparison constant $A_i>0$, so that on a relative disc
of radius $r$,
\[
 r^2+E_{\mathrm{graph},i}
 \le (1+4A_i)r^2+A_iE_{\mathrm{strip}}.
\]
Let $\varepsilon_{\mathrm{SE}}>0$ be a common small-energy threshold
for the original mass $r^2+E_{\mathrm{strip}}$, and initially choose
\[
 0<\hbar\le\tfrac12\varepsilon_{\mathrm{SE}},\qquad
 \hbar\le\min_i\frac{d_i}{1+4A_i}.
\]
Keep this one concentration threshold throughout. Consider any
bounded-energy sequence of the original strips $u_n$, with parameters
$\tau_n\ge0$ and the prescribed full endpoint chords, and put
$v_n(s,t)=u_n(s+a_n,t)$. Suppose that the shifted coefficients
and actual boundary tracks converge smoothly locally and that,
outside a finite set $Z\subset\mathbb C$, every point has a disc
on which the shifted energy is eventually less than $\hbar$.
Shrink its radius, keeping it at most $1/4$, so that
$(1+4A_i)r^2<d_i/4$ for every $i$ and $r^2<\varepsilon_{\mathrm{SE}}/2$.
Positivity of energy gives the strict mass bound on every smaller
concentric disc. Also $A_iE_{\mathrm{strip}}<d_i/4$.
The original small-energy estimates therefore bound the physical
and graph derivatives locally, even if those energies approach
$\hbar$ from below. Compact confinement and Arzel\`a--Ascoli give
one subsequence converging locally uniformly on $S\setminus Z$.
No threshold is lowered after an extraction has been fixed.

Here are the possible coefficient readings, after further subsequences.
If $\tau_n\to T<\infty$, a finite $a_n\to a$ gives
$H_T(s+a,t)$, whereas $a_n\to\pm\infty$ gives an exact exterior
autonomous datum on each bounded window. This includes $T=0$.
If $\tau_n\to\infty$, set
$\ell_n=a_n+\tau_n$ and $r_n=a_n-\tau_n$.
A finite limit of either offset gives the corresponding translated
selected comparison. In the moving round trip its actual equation
before the limit is the affine family at
$\lambda_n=\alpha(\tau_n)=e^{-\tau_n}$; at $\lambda=0$ it is
the originally selected member. If neither offset has a finite
limit, $\ell_n-r_n=2\tau_n$ leaves the left exterior, right
exterior or middle regime. For the moving round trip these are
exact autonomous equations and labels on every bounded window.
For compact fixed-boundary comparisons the transition windows are
eventually exactly the selected members. A bounded middle window
instead retains the original affine perturbation at
$\lambda_n=\alpha(\tau_n)\to0$, with intermediate autonomous
limit; it is not asserted exact at finite neck. Outside the fixed
relative-perturbation support that equation is exact. These same
readings retain the actual boundary tracks.

To obtain all boundary derivatives, regard the varying real scalar
as a constant coordinate in an auxiliary complex line. For each
case let $D_\lambda$ be its actual smooth local family and let
$G_\lambda$ preserve the source coordinate and apply the prescribed
planar boundary shear with clock $(1-t)\rho_\lambda(s)$.
It carries one fixed lower Lagrangian $L_0$ to the actual lower
boundary and fixes the upper Lagrangian $L_1$, so its inverse
straightens the boundary. For fixed boundaries use the identity
gauge. With the bounded source offset $b_n$, set
\[
 g_n(z)=G_{\lambda_n}^{-1}(z+b_n,v_n(z)),\qquad
 \widehat g_n(z)=(\lambda_n,g_n(z)).
\]
For a finite neck $(\lambda_n,b_n)=(\tau_n,a_n)$; near the
moving transitions they are $(\alpha(\tau_n),\ell_n)$ or
$(\alpha(\tau_n),r_n)$. Use the corresponding constant family
for an exact autonomous window. If $J^{\mathrm{gr}}_\lambda$
is the almost complex structure of the straightened source graph,
one fixed structure is
\[
 \widehat J_{(\zeta,q)}(\xi,w)
   =\bigl(i\xi,J^{\mathrm{gr}}_{\operatorname{Re}\zeta}(q)w\bigr).
\]
The exact equation and translation chain rule make $\widehat g_n$
holomorphic for this structure on every relevant window. Its
constant auxiliary coordinate adds no derivative or area. Its two
boundary conditions are the fixed closed product Lagrangians
\[
 \mathbb R\times\mathbb R\times L_0,\qquad
 \mathbb R\times(\mathbb R+i)\times L_1.
\]
The auxiliary factor is the real axis on both sides.

On a bounded source window all parameters, source coordinates
and physical images lie in compact sets. Smooth inverse gauges
give one compact graph image and preserve local uniform convergence.
Positivity on the physical vertical subspace and compactness give
one sufficiently large $A>0$ for which
\[
 \widehat\omega
   =\omega_{\mathrm{aux}}+A\omega_{\mathrm{src}}+\omega_X
\]
tames $\widehat J$ near that image; the displayed boundary labels
are Lagrangian for this form. Here the first two forms are the
standard area forms on the auxiliary and source lines, and
$\omega_X$ is the original target form. The inverse gauge transfers
the physical derivative bound by the chain rule. Boundary elliptic
estimates \cite[Appendix~C, especially Lemma~C.3]{RS01} give bounds
for every graph derivative. Compactness and uniqueness of the value
limit then give smooth convergence of the same sequence.
Each window may discard finitely many terms before its exact
family equation holds.

The smooth readback
$\Pi(\zeta,q)=\operatorname{pr}_XG_{\operatorname{Re}\zeta}(q)$
satisfies $\Pi\circ\widehat g_n=v_n$ and recovers every original
chart derivative, taken within the closed strip. First derivatives
and coefficient convergence pass the original Floer equation to
the limit, and the closed boundary labels recover the original
limiting tracks. Local conclusions agree on overlaps. A finite
offset $b$ is removed only when reading the limit as a solution
of the unshifted datum, by replacing $v(s,t)$ with $v(s-b,t)$.
Finally, this conclusion holds for every locally uniform limit:
any derivative-failure subsequence has a classified refinement
converging smoothly to that same value limit, a contradiction.
Thus all local chart derivatives converge along the entire
given value-convergent subsequence.

'''
merged=merged[:start]+passage+merged[end:]

start=merged.index(r'\paragraph{The corrected composition strips.}')
end=merged.index(r'In a fixed ambient embedding',start)
composition=r'''\paragraph{Composition pregluing and correction.}
Fix a pair $(u_1,u_2)$ of index-zero strips for the selected
comparison data, with their same full matching chord $z$.
Choose one common-chord flow chart using the original transverse
Lagrangian pair. For the moving-boundary comparison the endpoint
Hamiltonian is zero, so $z(t)=z_*$ is a constant intersection and
its flow and inverse are the identity. Write $\psi$ for its chart
centred at $z_*$, which sends both boundary Lagrangians to linear
subspaces. Fix the original smooth cutoff $\beta$, equal to one
for $s\le-1$ and zero for $s\ge1$. On the middle band put
\[
 \begin{aligned}
 \xi_\tau(s,t)
   ={}&\beta(s)\psi\bigl(u_1(s+\tau,t)\bigr)\\
     &+\beta(-s)\psi\bigl(u_2(s-\tau,t)\bigr),\\
 U_\tau(s,t)&=
 \begin{cases}
  u_1(s+\tau,t),&s\le-1,\\
  \psi^{-1}\bigl(\xi_\tau(s,t)\bigr),&-1<s<1,\\
  u_2(s-\tau,t),&s\ge1.
 \end{cases}
 \end{aligned}
\]
For compact fixed-boundary comparisons retain the full possibly
nonconstant chord: apply this same formula to the component maps
in its straightened chord-flow coordinates and restore the same
flow afterward. The two exterior formulas are still literally the
original translated maps.

Uniform end convergence puts both translated maps in the chart on
the larger band $|s|\le2$, with coordinate values tending uniformly
to zero. Their displayed sum therefore lies in a fixed ball in the
chart image. On that band the three formulas agree with the smooth
inverse-chart formula wherever they overlap, proving smoothness
at both seams and both boundary lines. For $\tau\ge3$ the moving
lower boundary is the common intermediate Lagrangian on this band;
its linear trace plane and that of the fixed upper brane are
preserved by the sum. Outside, the exact translated component maps
have the original boundaries and full outer chord paths. A maximum
over the original finite matched-pair set fixes one threshold before
the pair is chosen. Use these same preglued maps in every estimate
and correction below.
'''
merged=merged[:start]+composition+merged[end:]

anchor='one positive exponential weight $\\delta$ below this gap and the\nend-decay bounds. This weight is fixed for the whole family.'
replacement='one positive exponential weight $\\delta<1$ below this gap and the\nend-decay bounds. This initial weight is fixed for the whole family.'
assert merged.count(anchor)==1 and replacement in peer
merged=merged.replace(anchor,replacement)

# Retain the peer's explicit compactness dependency sentence, without replacing
# this campaign's later level-matching, topology or operator-index arguments.
old='The common compact target window and the energy bound give\ncompactness up to breaking for each required index. The regular\nzero-dimensional moduli spaces are finite.'
new='The local convergence above supplies equation passage in the\nbounded-energy extraction. Ordered levels, removal of singularities,\ncomplete chord limits and conservation of energy and the original\nrelative class give compactness up to breaking for each required\nindex. The regular zero-dimensional moduli spaces are finite.'
assert merged.count(old)==1
merged=merged.replace(old,new)

assert not re.search(r'^(<<<<<<<|=======|>>>>>>>)',merged,re.M)
labels=lambda s:set(re.findall(r'\\label\{([^}]+)\}',s))
assert labels(merged)==labels(ours)==labels(peer)
bib=lambda s:set(re.findall(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}',s))
assert bib(merged)==bib(ours)==bib(peer)
margin=lambda s:s.split('% Full references appear in the margin',1)[1].split(r'\begin{document}',1)[0]
assert margin(merged)==margin(ours)==margin(peer)
(D/'merged.tex').write_text(merged)
(D/'ours-to-merged.patch').write_text(''.join(difflib.unified_diff(ours.splitlines(True),merged.splitlines(True),fromfile='3326-reviewed.tex',tofile='merged.tex')))
receipt={'ours':'3326f87a9','peer':'52a746cb','base':'955a0083','sourceSha256':hashlib.sha256(merged.encode()).hexdigest(),'labels':len(labels(merged)),'labelsPreserved':True,'bibKeysPreserved':True,'marginPreambleUnchanged':True,'compileRequired':True,'canonicalWrites':False}
(D/'merge-review.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
