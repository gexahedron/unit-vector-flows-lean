#!/usr/bin/env python3
"""Read-only bounded binary/reference metadata inspection, without Lean loading."""
import collections
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import zipfile

BASE = Path('/home/agent/jain-a822')
OUT = BASE/'review/artifact-safety-v4'
REPO = BASE/'repo'
PROOF = 'e5c73b8dd1ce617983554552d2610fa97e990345'
ZIP_SHA = 'f41d525f6d27472a4cf856fa3a93ab5331bfa4e1615cc6bc83dc64bffc200d02'
sha = lambda b: hashlib.sha256(b).hexdigest()
binary_exts = ('.olean.private','.olean.server','.ir.sig','.olean','.ir')
prior_path = BASE/'review/artifact-safety-v2/binary-facet-review-v1.json'
prior = json.loads(prior_path.read_text())
patterns = {k:re.compile(v) for k,v in prior['scan_patterns'].items()}

def unique_obj(items):
    out = {}
    for k,v in items:
        assert k not in out, 'Duplicate JSON key'
        out[k]=v
    return out

def git(*args):
    return subprocess.check_output(['git','-C',str(REPO),*args],
        env={**os.environ,'GIT_NO_LAZY_FETCH':'1'})

def scan_views(data, counts):
    for codec,offset in [('utf-8',0),('utf-16le',0),('utf-16le',1),('utf-16be',0),('utf-16be',1)]:
        text = data[offset:].decode(codec,errors='ignore')
        for k,p in patterns.items():
            counts[k] += sum(1 for _ in p.finditer(text))

def json_strings(x):
    if isinstance(x,str): yield x
    elif isinstance(x,dict):
        for k,v in x.items():
            yield k
            yield from json_strings(v)
    elif isinstance(x,list):
        for v in x: yield from json_strings(v)

raw = (BASE/'hosted-fourth.zip').read_bytes()
assert len(raw)==9933423 and sha(raw)==ZIP_SHA
z=zipfile.ZipFile(BASE/'hosted-fourth.zip')
inventory=json.loads(z.read('file-inventory.json'))
assert inventory['proof_commit']==PROOF
prov=json.loads(z.read('verification-provenance/source.json'))
assert prov['proof_commit']==PROOF and prov['inputs_unchanged'] is True
assert prov['source_sha256_before']==prov['source_sha256_after']
assert prov['proof_tree']==git('rev-parse',PROOF+'^{tree}').decode().strip()
owned=set(prov['owned_roots']);assert len(owned)==13
source_bindings={};source_texts=[]
for m in sorted(owned):
    p=m.replace('.','/')+'.lean';n='verification-provenance/bound-sources/'+p
    data=z.read(n)
    assert sha(data)==inventory['files_sha256'][n]==prov['source_sha256_before'][p]
    assert data==git('show',PROOF+':'+p)
    source_bindings[p]={'sha256':sha(data),'bound_source_matches_proof_git_object':True}
    source_texts.append(data.decode())
source_text='\n'.join(source_texts)
primary={}
for path,h in prior['primary_source_sha256'].items():
    data=Path(path).read_bytes();assert sha(data)==h;primary[path]=h

rows=[];ilean=[];aggregate=collections.Counter();classification=collections.Counter()
unclassified={};pairing=collections.defaultdict(dict);part_map=collections.defaultdict(list)
for info in z.infolist():
    name=info.filename
    ext=next((e for e in binary_exts+('.ilean',) if name.endswith(e)),None)
    if ext is None:continue
    module='JainFirst.'+name.split('/JainFirst/',1)[1][:-len(ext)].replace('/','.')
    assert module in owned
    if name.startswith('partial-incremental-facets/'):
        stage='incremental'
    else:
        assert name.startswith('runs/1796836010047703032/strict/')
        stage='fresh-strict'
    data=z.read(info);digest=sha(data)
    assert digest==inventory['files_sha256'][name]
    counts=collections.Counter({k:0 for k in patterns})
    scan_views(data,counts);aggregate.update(counts)
    _,_,_,_,_,_,_,_,_,nlen,xlen=struct.unpack_from('<IHHHHHIIIHH',raw,info.header_offset)
    start=info.header_offset+30+nlen+xlen;end=start+info.compress_size
    parts=[]
    for index in range(start//524288,(end-1)//524288+1):
        a,b=max(start,index*524288),min(end,(index+1)*524288)
        parts.append(index)
        part_map[index].append({'member':name,'member_sha256':digest,'compressed_payload_overlap':[a,b],'bytes':b-a})
    common={'path':name,'module':module,'stage':stage,'bytes':len(data),'sha256':digest,
        'compressed_payload_interval':[start,end],'part_indices':parts,
        'inventory_hash_matches':True,'pattern_matches_across_decoding_views':dict(counts),
        'candidate_contents_recorded':False}
    if ext=='.ilean':
        parsed=json.loads(data.decode('utf-8'),object_pairs_hook=unique_obj)
        assert set(parsed)=={'decls','directImports','module','references','version'}
        assert parsed['version']==5 and parsed['module']==module
        assert isinstance(parsed['decls'],dict) and isinstance(parsed['references'],dict)
        assert isinstance(parsed['directImports'],list)
        decoded_counts=collections.Counter({k:0 for k in patterns});string_count=0
        for text in json_strings(parsed):
            string_count+=1
            for k,p in patterns.items():decoded_counts[k]+=sum(1 for _ in p.finditer(text))
        aggregate.update(decoded_counts)
        common.update({'version':5,'keys':sorted(parsed),'decl_count':len(parsed['decls']),
            'direct_import_count':len(parsed['directImports']),'reference_count':len(parsed['references']),
            'decoded_json_string_count':string_count,'decoded_json_pattern_counts':dict(decoded_counts)})
        ilean.append(common)
    else:
        assert data[:7]==b'olean\x02\x01'
        assert data[7:40].split(b'\0',1)[0]==b'4.36.0'
        assert data[40:81].split(b'\0',1)[0]==b'611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
        runs=re.findall(rb'[\x20-\x7e]{8,}',data)
        for token in runs:
            if len(token)<24:continue
            text=token.decode('ascii')
            if text in source_text:
                classification['exact_fragment_of_bound_public_source']+=1
            elif re.fullmatch(r"[A-Za-z0-9_.'-]+",text):
                classification['identifier_or_version_like']+=1
            else:
                classification['unclassified_printable_run']+=1
                unclassified.setdefault(sha(token),{'sha256':sha(token),'bytes':len(token),'occurrences':0})['occurrences']+=1
        common.update({'facet':ext,'header_hex':data[:22].hex(),
            'header_observed':'olean compacted region v2 marker, Lean4.36.0, compiler revision611c117b',
            'ascii_printable_runs_at_least8':len(runs)})
        rows.append(common)
    assert ext not in pairing[(module,stage)]
    pairing[(module,stage)][ext]=digest
assert len(rows)==130 and len(ilean)==26
assert len(pairing)==26
assert all(set(f)==set(binary_exts+('.ilean',)) for f in pairing.values())
assert not any(aggregate.values()), 'Candidate indicator found; inspect privately without printing contents'
assert sha((BASE/'hosted-fourth.zip').read_bytes())==ZIP_SHA
report={'schema':'jain-a822-fourth-binary-facet-independent-review-v4','reviewer':'ownership_audit',
 'reviewed_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'archive_sha256':ZIP_SHA,'archive_bytes':len(raw),'proof_commit':PROOF,
 'review_kind':'Expected binary format, complete bounded string scans, full reference-JSON parse, exact source/inventory binding.',
 'binary_entry_count':len(rows),'binary_uncompressed_bytes':sum(r['bytes'] for r in rows),
 'ilean_entry_count':len(ilean),'ilean_uncompressed_bytes':sum(r['bytes'] for r in ilean),
 'aggregate_pattern_match_counts':dict(aggregate),'ascii_runs_at_least24_classification':dict(classification),
 'unclassified_printable_run_hashes':list(unclassified.values()),
 'binary_facets':rows,'ilean_metadata':ilean,'binary_and_ilean_part_overlaps':dict(part_map),
 'source_bindings':source_bindings,'primary_source_sha256':primary,
 'scan_pattern_source_sha256':sha(prior_path.read_bytes()),'scan_patterns':prior['scan_patterns'],
 'decoding_views':['UTF-8 invalid bytes ignored','UTF-16LE at both byte alignments, invalid units ignored',
    'UTF-16BE at both byte alignments, invalid units ignored','Every decoded ilean JSON string/key separately'],
 'provenance':{k:prov[k] for k in ['proof_commit','proof_tree','controller_commit','producer_run_id','producer_attempt','inputs_unchanged']},
 'inspection_script_sha256':sha(Path(__file__).read_bytes()),
 'assessment':'All130 binary facets have the expected Lean4.36 compacted-region header and belong to13 source-bound public modules in both incremental and strict outputs. All26 ilean metadata files match the expected version5 module-reference schema. No credential/private-path indicators found.',
 'execution_or_deserialization_performed':False,'extraction_to_filesystem_performed':False,
 'upload_or_publication_attempted':False,'no_secrets_or_candidate_contents_printed':True,
 'limitations':['No full binary object deserialization, compiler invocation or independent byte reproduction was performed.',
    'Printable-token pattern scans cannot prove absence of arbitrary hidden, encoded, encrypted, compressed or specially split data.',
    'Bound public source and authenticated provenance associate outputs with public code; association is not independent reproduction of every emitted byte.',
    'The .private suffix identifies Lean declaration visibility, not confidentiality.',
    'Only binary and ilean members are assessed here; the runtime reviewer separately checks all other members and complete chunk framing.']}
OUT.mkdir(parents=True,exist_ok=True)
path=OUT/'binary-facet-review-v4.json';path.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
md='''# Independent binary and reference-metadata review of fourth hosted artifact

The exact fourth hosted ZIP has SHA256 `'''+ZIP_SHA+'''` and 9,933,423 bytes. This review read it without extraction, loading compiled Lean objects, executing code or uploading anything.

All 130 binary members have the expected Lean compacted-region v2 marker, Lean 4.36.0 version string and compiler revision. They comprise five binary facets for each of the 13 owned modules, present in both incremental and fresh strict outputs. All 26 `.ilean` files parse as the expected version-5 reference metadata for those same modules. Every inspected member matches its archive inventory digest; all 13 bound source copies match exact Git bytes at proof commit `e5c73b8dd1ce617983554552d2610fa97e990345`.

Complete bounded string scans covered UTF-8 and UTF-16 in both byte orders and alignments. Every decoded `.ilean` JSON string and key was also scanned. No credential, private-home-path, personal-data, signed-URL or other configured indicator was found. Printable sequences of at least 24 characters were classified as public-source fragments or identifier/version-like strings; any remaining runs are recorded only by length and digest for follow-up.

The report includes the exact compressed byte intervals and every intersecting 512-KiB part for all 156 inspected members. The runtime reviewer owns complete ZIP framing, remaining text/JSON/log/C members and final per-part evidence.

The installed primary Lean sources describe compacted regions, the exported/server/private facets, IR outputs and the version-5 `.ilean` schema. The `.private` extension is declaration visibility metadata. Format checks and string scans are bounded evidence; they do not prove absence of arbitrary encoded content or independently reproduce compiler bytes. This report does not grant mathematical acceptance or perform publication.

Machine-readable report SHA256: `'''+sha(path.read_bytes())+'`.\n'
(OUT/'binary-facet-review-v4.md').write_text(md)
print(json.dumps({'binary_count':len(rows),'ilean_count':len(ilean),
 'patterns_found':sum(aggregate.values()),'classification':dict(classification),
 'unclassified_unique':len(unclassified),'json_sha256':sha(path.read_bytes()),
 'md_sha256':sha((OUT/'binary-facet-review-v4.md').read_bytes())}))
