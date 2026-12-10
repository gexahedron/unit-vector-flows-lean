#!/usr/bin/env python3
"""Recheck every isolated-admission source using bounded inventory parsing."""
import hashlib,json,subprocess,time
import qualify as q
from stream_json import object_members

def main():
    admission_path=q.BUILD/'resume-qualification.json'
    admission=json.loads(admission_path.read_bytes())
    modules={};counts={};stats={}
    def verify(module,expected,kind):
        assert module not in modules,module
        source=q.source(module)
        assert source.is_file(),str(source)
        actual=q.sha(source)
        assert actual==expected,(module,actual,expected)
        modules[module]={'source_sha256':actual,'source_path':str(source),'kind':kind}
        counts[kind]=counts.get(kind,0)+1
    baseline=q.BUILD/'predecessor-cone-qualification.json'
    for module,row in object_members(baseline,'modules','{',stats):
        verify(module,row['source_sha256'],'baseline')
        if len(modules)%2000==0:
            print(json.dumps({'rechecked_admitted_sources':len(modules)}),flush=True)
    assert stats['file_sha256']==admission['baseline_stream']['file_sha256']
    assert stats['member_count']==11372
    unchanged_path=q.BUILD/'predecessor-unaffected-qualification.json'
    unchanged=json.loads(unchanged_path.read_bytes())
    for module,row in unchanged['modules'].items():
        verify(module,row['source_sha256'],'unchanged-predecessor')
    completed=admission['completed_upstream_modules_pinned']
    fresh=['JainFirst.Analysis.UniformBanachParameter',
        'JainFirst.Pairwise.NativeTrineRestoredEquationModel',
        'JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach',
        'JainFirst.Unconditional.DiscEquationContinuity.Generic',
        'JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue',
        *completed,*['JainFirst.Unconditional.ContinuationNativeContinuity.'+x
                    for x in ['Core','Interfaces','Families','Paper']]]
    gate=q.REPO/'tools/lean/lean_gate.py';gate_hash=q.sha(gate)
    receipts={}
    for module in fresh:
        receipt=q.BUILD/'receipts'/(module+'.json')
        row=json.loads(receipt.read_bytes())
        assert row['status']=='passed' and row['exit_code']==0 and row['inputs_stable'] is True
        assert row['gate_sha256']==gate_hash,(module,'gate changed')
        verify(module,row['source_sha256'],'completed-diagnostic')
        receipts[module]=q.sha(receipt)
    assert len(modules)==admission['admitted_modules']==11423
    assert set(modules).isdisjoint(admission['remaining_upstream_modules_excluded'])
    inventory_hash=hashlib.sha256(json.dumps(modules,sort_keys=True,separators=(',',':')).encode()).hexdigest()
    primary='d66911d240fa17ae910f449fdb7a54b0c1396c82'
    head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=q.REPO,text=True).strip()
    assert head==primary
    gate_blob=subprocess.check_output(['git','rev-parse',primary+':tools/lean/lean_gate.py'],cwd=q.REPO,text=True).strip()
    data=gate.read_bytes();actual_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
    assert actual_blob==gate_blob
    report={'schema':'jain-440d-isolated-resume-source-recheck/v1',
        'status':'passed','created_unix':time.time(),'module_count':len(modules),'counts':counts,
        'source_inventory_sha256':inventory_hash,'source_inventory_digest_format':'SHA256 of sorted compact JSON mapping module to source_sha256, source_path, kind',
        'baseline_stream':stats,'unchanged_qualification_sha256':q.sha(unchanged_path),
        'completed_receipt_sha256':receipts,'original_admission_sha256':q.sha(admission_path),
        'gate_sha256':gate_hash,'gate_git_blob':gate_blob,'actual_local_head':head,
        'script_sha256':q.sha(__file__),'bounded_reader_sha256':q.sha(q.BUILD/'stream_json.py'),
        'clarification':'Original bounded admission freshly checked all output facets and inherited prior source qualifications; this separate pass explicitly rehashed all 11423 admitted source files. It is not a successful final compiler gate.'}
    q.write(q.BUILD/'resume-source-recheck.json',report)
    print(json.dumps(report,indent=2),flush=True)

if __name__=='__main__':main()
