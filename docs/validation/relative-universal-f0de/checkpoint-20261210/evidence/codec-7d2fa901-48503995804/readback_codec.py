from pathlib import Path, PurePosixPath
import collections, hashlib, json, re, stat, zipfile

BASE = Path('/workspace/scratch/f0de6eca1495/work/.lean-ci/relative-universal-f0de/evidence/codec-7d2fa901-48503995804')
HEAD = '7d2fa901e3d608b55364cdc2ccc2cab2d60dc124'
RUN = 48503995804
JOB = 149005094731
SCHEMA = 'relative-universal-kernel-expr-dag-metadata-free-v1'
WORKFLOW = '.github/workflows/relative-universal-codec-check-f0de.yml'
DOCS = 'docs/validation/relative-universal-f0de/codec-check/'
ZIP = BASE / 'artifact-16383780297.zip'

def strict_object(pairs):
    out = {}
    for key, value in pairs:
        assert key not in out, ('duplicate JSON key', key)
        out[key] = value
    return out

def parse(text):
    def reject(value):
        raise ValueError(value)
    return json.loads(text, object_pairs_hook=strict_object, parse_constant=reject)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def nat(value):
    assert isinstance(value, str) and re.fullmatch(r'0|[1-9][0-9]*', value), value
    return int(value)

provider = parse((BASE / 'provider-receipt.json').read_text())
run = parse((BASE / 'run-provider.json').read_text())
job = parse((BASE / 'jobs-provider.json').read_text())['jobs'][0]
expected = {x['path']: x for x in parse((BASE / 'expected-source-receipt.json').read_text())}
assert provider['id'] == 16383780297 and provider['workflow_run']['id'] == RUN
assert provider['workflow_run']['head_sha'] == HEAD
assert run['id'] == RUN and run['head_sha'] == HEAD and run['event'] == 'push'
assert run['head_branch'] == 'codex/relative-universal-codec-check-f0de'
assert run['path'] == WORKFLOW and run['run_attempt'] == 1
assert run['status'] == 'completed' and run['conclusion'] == 'success'
assert job['id'] == JOB and job['run_id'] == RUN and job['head_sha'] == HEAD
assert job['status'] == 'completed' and job['conclusion'] == 'success'
raw_zip = ZIP.read_bytes()
assert len(raw_zip) == provider['size_in_bytes']
assert 'sha256:' + sha(raw_zip) == provider['digest']
actual = {}
content = {}
with zipfile.ZipFile(ZIP) as z:
    names = z.namelist()
    assert len(names) == len(set(names))
    for entry in z.infolist():
        path = PurePosixPath(entry.filename)
        assert not path.is_absolute() and '..' not in path.parts
        assert not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16)
        data = z.read(entry)
        assert len(data) == entry.file_size
        actual[entry.filename] = {'bytes': len(data), 'sha256': sha(data)}
        if entry.filename in ('result.json', 'codec-compiler.log') or entry.filename.startswith('source/'):
            content[entry.filename] = data
report = parse(content['result.json'])
assert report['proof_acceptance'] is False and report['codec_check_passed'] is True
assert report['schema'] == 'relative-universal-codec-diagnostic-v1'
assert report['source_commit'] == HEAD
assert report['producer']['GITHUB_SHA'] == HEAD
assert report['producer']['GITHUB_RUN_ID'] == str(RUN)
assert report['producer']['GITHUB_RUN_ATTEMPT'] == '1'
assert report['producer']['GITHUB_REPOSITORY'] == 'gexahedron/unit-vector-flows-lean'
assert report['producer']['GITHUB_WORKFLOW_REF'] == 'gexahedron/unit-vector-flows-lean/' + WORKFLOW + '@refs/heads/codex/relative-universal-codec-check-f0de'
assert report['exit_code'] == 0 and report['timed_out'] is False
for flag in ('source_inputs_unchanged', 'compiled_source_unchanged', 'mandatory_outputs_present', 'valid_terminal_summary'):
    assert report[flag] is True
assert report['compiler_sha256'] == 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
assert report['liblean_sha256'] == 'e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252'
assert report['toolchain_archive_sha256'] == '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
assert report['toolchain_archive_bytes'] == 607649028
assert report['compiler_version'] == 'Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)'
command = report['command']
assert len(command) == 9
assert command[0].endswith('/lean-4.36.0-linux/bin/lean')
assert command[1:5] == ['-DwarningAsError=true', '-j1', '-M2000', '-o']
assert command[5].endswith('/evidence/CodecCheck.olean') and command[6] == '-i'
assert command[7].endswith('/evidence/CodecCheck.ilean') and command[8] == 'CodecCheck.lean'
missing = sorted(set(report['files']) - set(actual))
assert missing == ['source/' + WORKFLOW], missing
assert set(actual) - set(report['files']) == {'result.json'}
for name, record in report['files'].items():
    if name in actual:
        assert actual[name] == record, name
    else:
        exact = (BASE / 'expected-source' / WORKFLOW).read_bytes()
        assert record == {'bytes': len(exact), 'sha256': sha(exact)}
assert set(report['source_hashes']) == set(expected)
for name, record in expected.items():
    exact = (BASE / 'expected-source' / name).read_bytes()
    assert len(exact) == record['bytes'] and sha(exact) == record['sha256']
    blob = hashlib.sha1(b'blob ' + str(len(exact)).encode() + b'\0' + exact).hexdigest()
    assert blob == record['git_blob_sha1']
    assert report['source_hashes'][name] == sha(exact)
    if 'source/' + name in content:
        assert content['source/' + name] == exact
manifest = parse(content['source/' + DOCS + 'source-manifest.json'])
codec = content['source/' + DOCS + 'CodecCheck.lean']
frozen = content['source/' + DOCS + 'FrozenAuditV1.lean']
start = frozen.index(b'open Lean Elab Command\n')
end = frozen.index(b'-- This preceding command', start)
helper = frozen[start:end]
assert manifest['proof_acceptance'] is False
assert start == manifest['helper_start_byte'] and end == manifest['helper_end_byte']
assert len(helper) == manifest['helper_bytes'] and sha(helper) == manifest['helper_sha256']
assert codec.startswith(b'module\n\nimport Lean\n\n' + helper)
assert re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)', codec.decode(), re.M) == ['Lean']
assert sha(frozen) == manifest['frozen_audit_sha256']
assert sha(codec) == manifest['codec_source_sha256'] and len(codec) == manifest['codec_source_bytes']
assert content['source/lean-toolchain'].decode().strip() == 'leanprover/lean4:v4.36.0'

# Check every serialized row and reference without expanding shared expressions.
tables = {}
roots = {}
phases = []
summaries = []
markers = collections.Counter()
node_rows = 0
def table_set(payload):
    return tables.setdefault(payload, {k: [] for k in ('string', 'name', 'level', 'expr')})
def ref(t, kind, value):
    index = nat(value)
    assert index < len(t[kind]), (kind, index)
    return index
def fields(value, expected_fields):
    assert set(value) == set(expected_fields), (value, expected_fields)
def check_node(t, kind, value):
    if kind == 'string':
        assert isinstance(value, str)
        return
    assert isinstance(value, dict)
    tag = value.get('tag')
    specs = {
      'name': {'anonymous': {}, 'str': {'parent':'name','string':'string'}, 'num':{'parent':'name','number':'nat'}},
      'level': {'zero':{},'succ':{'level':'level'},'max':{'left':'level','right':'level'},'imax':{'left':'level','right':'level'},'param':{'name':'name'},'mvar':{'name':'name'}},
      'expr': {'bvar':{'index':'nat'},'fvar':{'name':'name'},'mvar':{'name':'name'},'sort':{'level':'level'},'const':{'name':'name','levels':'levels'},'app':{'fn':'expr','arg':'expr'},'lam':{'name':'name','domain':'expr','body':'expr','binder':'binder'},'forallE':{'name':'name','domain':'expr','body':'expr','binder':'binder'},'letE':{'name':'name','type':'expr','value':'expr','body':'expr','nondep':'bool'},'natVal':{'value':'nat'},'strVal':{'string':'string'},'proj':{'name':'name','index':'nat','struct':'expr'}}
    }
    assert tag in specs[kind], (kind, tag)
    spec = specs[kind][tag]
    fields(value, ['tag', *spec])
    for field, typ in spec.items():
        x = value[field]
        if typ in t: ref(t, typ, x)
        elif typ == 'nat': nat(x)
        elif typ == 'bool': assert type(x) is bool
        elif typ == 'levels':
            assert isinstance(x, list)
            for child in x: ref(t, 'level', child)
        elif typ == 'binder': assert x in ('default','implicit','strictImplicit','instImplicit')
        else: raise AssertionError(typ)

log = content['codec-compiler.log'].decode('utf-8')
assert log.endswith('\n')
for line_number, line in enumerate(log.splitlines(), 1):
    tag, space, serialized = line.partition(' ')
    assert space
    row = parse(serialized)
    markers[tag] += 1
    if tag == 'RELATIVE_CONTINUATION_UNIVERSAL_PHASE':
        fields(row, ['module','name','phase'])
        assert row['module'] == 'CodecDiagnostic'
        phases.append(row)
    elif tag == 'RELATIVE_CONTINUATION_UNIVERSAL_DAG_NODE':
        fields(row, ['schema','payload','table','id','value'])
        assert row['schema'] == SCHEMA
        payload = nat(row['payload'])
        assert 0 <= payload < 8 and payload not in roots
        t = table_set(payload)
        kind = row['table']
        assert kind in t and nat(row['id']) == len(t[kind])
        check_node(t, kind, row['value'])
        t[kind].append(row['value'])
        node_rows += 1
    elif tag == 'RELATIVE_CONTINUATION_UNIVERSAL_DAG_ROOT':
        fields(row, ['schema','payload','role','owner','declaration','level_params','root','counts','metadata_free','roundtrip'])
        payload = nat(row['payload'])
        assert payload not in roots and payload in tables
        t = tables[payload]
        assert row['schema'] == SCHEMA and row['role'] == 'required_type'
        assert row['metadata_free'] is True and row['roundtrip'] == 'Expr.equal'
        fields(row['counts'], t.keys())
        assert {k:nat(v) for k,v in row['counts'].items()} == {k:len(v) for k,v in t.items()}
        ref(t,'name',row['owner']);ref(t,'name',row['declaration']);ref(t,'expr',row['root'])
        for p in row['level_params']: ref(t,'name',p)
        roots[payload] = row
    elif tag == 'RELATIVE_UNIVERSAL_CODEC_CHECK_SUMMARY':
        summaries.append(row)
        assert line_number == len(log.splitlines())
    else:
        raise AssertionError(('unexpected raw output line',line_number,tag))
assert list(roots) == list(range(8)) and node_rows == 250
assert len(summaries) == 1 and summaries == report['terminal_summaries']
summary = summaries[0]
assert summary['proof_acceptance'] is False and summary['codec_check_passed'] is True
assert summary['schema'] == summary['source_schema'] == SCHEMA == manifest['expected_source_schema']
assert summary['helper_sha256'] == manifest['helper_sha256']
assert summary['successful_fixtures'] == manifest['expected_successful_fixtures']
assert summary['rejected_fixtures'] == manifest['expected_rejected_fixtures']
assert summary['successful_fixture_count'] == manifest['expected_successful_fixture_count'] == 9
assert summary['successful_payload_count'] == manifest['expected_successful_payload_count'] == 8
assert summary['rejected_fixture_count'] == manifest['expected_rejected_fixture_count'] == 5

def name(t, value):
    index = nat(value)
    components = []
    while True:
        node = t['name'][index]
        if node['tag'] == 'anonymous':
            return tuple(reversed(components))
        if node['tag'] == 'str':
            components.append(('str', t['string'][nat(node['string'])]))
        else:
            components.append(('num', nat(node['number'])))
        index = nat(node['parent'])
def simple(*parts):
    return tuple(('str',p) for p in parts)
root_descriptors = []
for payload, root in roots.items():
    t = tables[payload]
    fixture = manifest['expected_successful_fixtures'][payload]
    assert name(t,root['owner']) == simple('CodecDiagnostic')
    assert name(t,root['declaration']) == simple('CodecFixture',fixture)
    wanted = ['u','v'] if payload in (0,1,3) else ['v','u'] if payload == 7 else []
    assert [name(t,x) for x in root['level_params']] == [simple('CodecFixture',x) for x in wanted]
    root_descriptors.append({'payload':payload,'fixture':fixture,'counts':{k:len(v) for k,v in t.items()},'root':nat(root['root']),'level_params':wanted})
    expected_phases = [{'module':'CodecDiagnostic','name':'CodecFixture.'+fixture,'phase':phase} for phase in ('metadata_free_check','dag_encoding','dag_roundtrip')]
    assert phases[3*payload:3*payload+3] == expected_phases
assert phases[24:] == [{'module':'CodecDiagnostic','name':'codecMetadataProbe','phase':'metadata_free_check'}] * 4

assert {x['tag'] for x in tables[0]['expr']} == {'bvar','fvar','mvar','sort','const','app','lam','forallE','letE','natVal','strVal','proj'}
t = tables[1]
binders = [(x['tag'],name(t,x['name']),x['binder']) for x in t['expr'] if x['tag'] in ('lam','forallE')]
assert set(binders) == {(k,simple('CodecFixture',n),b) for k in ('lam','forallE') for n in ('binderA','binderB') for b in ('default','implicit','strictImplicit','instImplicit')}
assert len(binders) == 16
lets = [x for x in tables[2]['expr'] if x['tag']=='letE']
assert len(lets) == 2 and {x['nondep'] for x in lets} == {False,True}
assert {k:v for k,v in lets[0].items() if k!='nondep'} == {k:v for k,v in lets[1].items() if k!='nondep'}
t = tables[3]
for tag in ('max','imax'):
    pairs = [(x['left'],x['right']) for x in t['level'] if x['tag']==tag]
    assert len(pairs)==2 and pairs[0] == pairs[1][::-1] and pairs[0][0] != pairs[0][1]
consts = [x for x in t['expr'] if x['tag']=='const']
assert len(consts)==2 and consts[0]['levels'] == consts[1]['levels'][::-1]
t=tables[4]
const_names={name(t,x['name']) for x in t['expr'] if x['tag']=='const'}
for n in ((), simple('CodecFixture')+(('num',1),), simple('CodecFixture','1'), simple('a.b'), simple('a','b'), simple('CodecFixture','λ雪"\\')):
    assert n in const_names, n
t=tables[5]
assert [nat(x['value']) for x in t['expr'] if x['tag']=='natVal'] == [2**100 + 12345678901234567890]
escaped = 'quote="; slash=\\; newline=\n; tab=\t; Unicode=λ雪😀' + '\0'
assert [t['string'][nat(x['string'])] for x in t['expr'] if x['tag']=='strVal'] == [escaped]
t=tables[6]
assert len(t['expr'])==33 and t['expr'][0] == {'tag':'natVal','value':'7'}
for i,node in enumerate(t['expr'][1:],1):
    assert node == {'tag':'app','fn':str(i-1),'arg':str(i-1)}
t=tables[7]
e=t['expr'][nat(roots[7]['root'])]
assert e['tag']=='const' and name(t,e['name']) == simple('CodecFixture')
assert [name(t,t['level'][nat(x)]['name']) for x in e['levels']] == [simple('CodecFixture','u'),simple('CodecFixture','v')]

readback = {
 'schema':'relative-universal-codec-artifact-readback-v1',
 'proof_acceptance':False,
 'codec_diagnostic_success_verified':True,
 'source_commit':HEAD,'run':RUN,'job':JOB,
 'original_zip':str(ZIP),'original_zip_bytes':len(raw_zip),'original_zip_sha256':sha(raw_zip),
 'run_event':'push','producer_event_sha':report['producer']['GITHUB_SHA'],
 'source_files_verified':len(expected),'archived_source_files_physically_compared':5,
 'source_workflow_absent_from_original_zip':{
    'path':'source/'+WORKFLOW,
    'producer_recorded_sha256':report['source_hashes'][WORKFLOW],
    'separate_exact_commit_copy':str(BASE/'expected-source'/WORKFLOW),
    'verification':'Exact GitHub commit file bytes, Git blob SHA1 and producer source hash agree; not claimed to be inside the original ZIP.'},
 'all_original_zip_members_hashed':len(actual),'compiled_output_files_verified':6,
 'compiler_sha256_reported_and_pinned':report['compiler_sha256'],
 'liblean_sha256_reported_and_pinned':report['liblean_sha256'],
 'compiler_version':report['compiler_version'],
 'compiler_binary_and_standard_library_archive_present_locally':False,
 'compiler_scope':'Producer verifier hashes compiler/shared library and exact official archive; those bytes are not included in this small artifact and were not rehashed locally.',
 'command_verified':command,'exit_code':report['exit_code'],'elapsed_seconds':report['elapsed_seconds'],
 'producer_child_max_rss_kib':report['child_max_rss_kib'],
 'source_inputs_unchanged':report['source_inputs_unchanged'],
 'compiled_source_unchanged':report['compiled_source_unchanged'],
 'helper_sha256':sha(helper),'helper_exact_extraction_verified':True,
 'raw_compiler_log':actual['codec-compiler.log'],
 'physical_log_lines':sum(markers.values()),'marker_counts':dict(markers),
 'dag_node_rows':node_rows,'dag_root_rows':len(roots),
 'topological_references_and_counts_verified':True,
 'fixture_inventory_exact':True,'fixture_descriptors':root_descriptors,
 'checked_output_distinctions':['all 12 metadata-free Expr constructors','16 binder name/annotation/kind combinations','both let nondep flags','ordered max/imax and constant universe lists','numeric versus string names and component boundaries','arbitrary-size natural and escaped Unicode/NUL string','32 shared applications represented by exactly 33 nodes','ordered level parameters distinct from constant level list','four metadata probes emit no DAG payload before their expected rejection','fifth decoder metadata-tag rejection recorded by exact successful harness summary'],
 'terminal_summary':summary,
 'scope':'Isolated pinned-standard-library codec diagnostic only. No project/Floer imports, full Audit, proof-source activation or mathematical acceptance.',
 'files':actual
}
data=(json.dumps(readback,indent=2,ensure_ascii=False,sort_keys=True)+'\n').encode()
(BASE/'readback.json').write_bytes(data)
(BASE/'archive-file-sha256.json').write_text(json.dumps(actual,indent=2,sort_keys=True)+'\n')
(BASE/'fixture-descriptors.json').write_text(json.dumps(root_descriptors,indent=2,sort_keys=True)+'\n')
(BASE/'terminal-summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print(json.dumps({'readback':str(BASE/'readback.json'),'readback_sha256':sha(data),'codec_diagnostic_success_verified':True,'proof_acceptance':False,'members_hashed':len(actual),'source_files_verified':len(expected),'compiled_outputs_verified':6,'raw_log_bytes':len(content['codec-compiler.log']),'dag_nodes':node_rows,'dag_roots':len(roots),'fixture_counts':[9,5,8]},indent=2))

