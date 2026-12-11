#!/usr/bin/env python3
"""Preserve the accepted arbitrary-sequence bubble proof in the reviewed full paper.

Read/write scope is this temporary directory only. No build or Git mutation.
"""
from pathlib import Path
import re,json,hashlib,difflib

D=Path(__file__).resolve().parent
ours=(D/'ours.tex').read_text();peer=(D/'peer.tex').read_text()
start=peer.index(r'\paragraph{Bubble extraction in the relative family.}')
end=peer.index(r'\paragraph{The low-index possibilities for the relative family.}',start)
bubble=peer[start:end]
old='''Suppose that every neighbourhood of $z_0\\in S$ eventually carries
shifted energy at least the same $\\hbar>0$. Use the parameter
classification and the graphs $\\widehat g_n$ above on a fixed
neighbourhood of $z_0$. On their compact parameter, source and
'''
new='''Suppose that every neighbourhood of $z_0\\in S$ eventually carries
shifted energy at least the same $\\hbar>0$. First pass to a
subsequence in the parameter and offset classification above.
It supplies the actual local smooth family and its graph construction
on a fixed neighbourhood of $z_0$. This algebraic construction uses
only the equation and its boundary tracks: no finite concentration
set or convergence away from $z_0$ is assumed, and the earlier
small-energy derivative bound is not used here. On the compact parameter, source and
'''
assert bubble.count(old)==1
bubble=bubble.replace(old,new)
anchor=r'\paragraph{Matching the extracted levels.}'
assert ours.count(anchor)==1 and r'\paragraph{Bubble extraction' not in ours
merged=ours.replace(anchor,bubble+anchor)

start=peer.index(r'\bibitem[FZ15]{FZ15}')
end=peer.index(r'\bibitem[GKMRR25]{GKMRR25}',start)
bib=peer[start:end]
anchor=r'\bibitem[GKMRR25]{GKMRR25}'
assert ours.count(anchor)==1 and r'\bibitem[FZ15]' not in ours
merged=merged.replace(anchor,bib+anchor)

labels=lambda s:set(re.findall(r'\\label\{([^}]+)\}',s))
keys=lambda s:re.findall(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}',s)
margin=lambda s:s.split('% Full references appear in the margin',1)[1].split(r'\begin{document}',1)[0]
assert labels(merged)==labels(ours)==labels(peer)
assert [k for k in keys(merged)if k!='FZ15']==keys(ours)
assert keys(merged)==keys(peer)
assert margin(merged)==margin(ours)==margin(peer)
assert not re.search(r'^(<<<<<<<|=======|>>>>>>>)',merged,re.M)
(D/'merged.tex').write_text(merged)
(D/'ours-to-merged.patch').write_text(''.join(difflib.unified_diff(ours.splitlines(True),merged.splitlines(True),fromfile='092363-reviewed.tex',tofile='merged.tex')))
r={'ours':'092363d20','peer':'0c258c123bd967353161a9765d81e59d5897c792','inputSha256':{'ours':hashlib.sha256(ours.encode()).hexdigest(),'peer':hashlib.sha256(peer.encode()).hexdigest()},'mergedSha256':hashlib.sha256(merged.encode()).hexdigest(),'labels':len(labels(merged)),'allLabelsPreserved':True,'oldBibliographyKeysInOriginalOrder':True,'bibliographyKeys':keys(merged),'newBibKeys':['FZ15'],'marginPreambleUnchanged':True,'peerBubbleArgumentPreserved':True,'onlyProsePrecisionAddition':'Graph construction/parameter classification applies to arbitrary bounded-energy concentration sequence; no finite concentration set or off-concentration convergence assumed.','canonicalWrites':False,'buildRequired':True}
(D/'merge-review.json').write_text(json.dumps(r,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({k:r[k]for k in ['mergedSha256','labels','newBibKeys','marginPreambleUnchanged','buildRequired']}))
