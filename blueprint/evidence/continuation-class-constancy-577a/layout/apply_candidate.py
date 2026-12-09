#!/usr/bin/env python3
"""Check, then optionally apply, the four bounded prepared blueprint files.

Default: read-only verification. This does not certify Lean acceptance, alter
source-audit evidence, run Git, or publish anything. The integrator must finish
the source audit/status update and ordinary blueprint build after acceptance.
Re-run prepare_candidate.py on a fresh checkout if any guarded input has changed.
"""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

def sha(b):
    return hashlib.sha256(b).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,required=True)
    p.add_argument('--prepared',type=Path,required=True)
    p.add_argument('--expect-head',required=True,
                   help='The exact freshly reviewed current checkout HEAD')
    p.add_argument('--apply',action='store_true')
    a=p.parse_args()
    repo,prepared=a.repo.resolve(),a.prepared.resolve()
    report=json.loads((prepared/'report.json').read_text())
    head=subprocess.run(['git','rev-parse','HEAD'],cwd=repo,check=True,
                        capture_output=True,text=True).stdout.strip()
    assert head==a.expect_head,('checkout HEAD changed',head,a.expect_head)
    originals={}
    candidates={}
    for name,digest in report['sourceFilesSha256'].items():
        content=(repo/'blueprint'/name).read_bytes()
        assert sha(content)==digest,('source changed; re-prepare against latest checkout',name)
        originals[name]=content
    for name,digest in report['candidateFilesSha256'].items():
        content=(prepared/'candidate'/name).read_bytes()
        assert sha(content)==digest,('candidate changed',name)
        candidates[name]=content
    assert set(candidates)=={'milestones.json','frozen.json','frozen_layout.json','frozen.lock.json'}
    assert report['unchangedNodeSubtrees']==790 and report['unchangedEdgeSubtrees']==2327
    print(json.dumps({'mode':'APPLY' if a.apply else 'READ-ONLY CHECK',
                      'head':head,'files':list(candidates),
                      'nextStep':'After Lean/evidence acceptance, update the original source-audit record and proof status as justified, then run ordinary blueprint/build.py with all guards.'},indent=2))
    if not a.apply:
        return
    # Check every current input again before the first reversible file update.
    for name,content in originals.items():
        assert (repo/'blueprint'/name).read_bytes()==content,('concurrent input update',name)
    for name,content in candidates.items():
        destination=repo/'blueprint'/name
        temporary=destination.with_name(destination.name+'.577a-layout-tmp')
        assert not temporary.exists(),('unexpected temporary file',temporary)
        with temporary.open('xb') as f:
            f.write(content);f.flush();os.fsync(f.fileno())
        temporary.replace(destination)

if __name__=='__main__':
    main()
