#!/usr/bin/env python3
"""Publish the three unchanged mathematical contracts only after exact hosted acceptance."""
from pathlib import Path
import argparse, collections, copy, gzip, hashlib, importlib.util, json, shutil, subprocess, tarfile

R = Path('/tmp/jain-606cb51aed47')
B = Path('/tmp/jain-606cb51aed47-build')
E = R / 'blueprint/evidence'
D = E / 'retained-cylindrical-profile-mass'
MASS = 'cross-block-bubbles--profile-bubble-mass'
RESIDUAL = 'cross-block-bubbles--residual-chain-index'
EXCLUDE = 'cross-block-bubbles'
ENERGY = 'cross-block-bubbles--relative-chain-energy-index'
FINITE = 'cylindrical-test-curves--member-chords-finite'
WEIGHTS = 'cross-block-equation--broken-end-weights'
CHANGED = [MASS, RESIDUAL, EXCLUDE, WEIGHTS]
PREFIX = 'JainFirst.Pairwise.NativeCylindricalProfileMass'
OWN = [PREFIX, PREFIX+'Weights', PREFIX+'Audit', PREFIX+'Unconditional',
       PREFIX+'Selected', PREFIX+'SelectedAudit']

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def dump(path, value):
    Path(path).write_text(json.dumps(value, ensure_ascii=False, indent=2)+'\n')

def source(module):
    return module.replace('.', '/')+'.lean'

def node_sha(node):
    return hashlib.sha256(json.dumps(node, sort_keys=True, ensure_ascii=False).encode()).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('accepted', type=Path)
    args = parser.parse_args()
    accepted = json.loads(args.accepted.read_text())
    assert accepted['schema'] == 'jain-first.profile-mass-hosted-independent-acceptance.v1'
    assert accepted['status'] == 'PASS', 'A failed or pending run cannot promote an action'
    files = {source(m): sha(R/source(m)) for m in OWN}
    assert files == accepted['sourceHashes']
    assert files == json.loads((B/'profile-mass-referee-all-sources.json').read_text())
    for path, digest in accepted['projectSourceSha256'].items():
        assert sha(R/path) == digest, f'Changed accepted project dependency: {path}'
    for path, digest in accepted['rootConfigSha256'].items():
        assert sha(R/path) == digest, f'Changed accepted root configuration: {path}'
    assert len(accepted['strictChecks']) == 6
    assert {x['module'] for x in accepted['strictChecks']} == set(OWN)
    artifact = Path(accepted['artifactDirectory'])
    candidate = artifact/'cylindrical-profile-mass-acceptance-candidate.json'
    assert sha(candidate) == accepted['candidateSha256']
    assert sha(artifact/'manifest.json') == accepted['manifestSha256']
    manifest = json.loads((artifact/'manifest.json').read_text())
    assert manifest['candidate_complete']
    assert sha(B/'accept_profile_mass_hosted.py') == accepted['acceptorSha256']
    actual_inventory = {str(p.relative_to(artifact)) for p in artifact.rglob('*') if p.is_file()}
    assert actual_inventory == set(manifest['files']) | {'manifest.json'}
    for name, binding in manifest['files'].items():
        path = artifact/name
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        assert path.resolve().is_relative_to(artifact.resolve())
        assert path.is_file() and not path.is_symlink()
        assert path.stat().st_size == binding['bytes'] and sha(path) == binding['sha256']
    providers = {}
    for kind, field in [('run','providerRunMetadata'),
                        ('artifact','providerArtifactMetadata')]:
        provider = Path(accepted[field])
        assert provider.is_file() and not provider.is_symlink()
        assert sha(provider) == accepted[field+'Sha256'], f'Changed provider {kind} object'
        providers[kind] = provider
    ms = R/'blueprint/milestones.json'
    cat = R/'blueprint/atomic/catalogue.json'
    sa = E/'complete-source-audit.json'
    data = json.loads(ms.read_text())
    catalogue = json.loads(cat.read_text())
    audit = json.loads(sa.read_text())
    byid = {n['id']:n for n in data['nodes']}
    before = copy.deepcopy(data)
    previous = {i:copy.deepcopy(byid[i]) for i in CHANGED}
    assert byid[MASS]['status'] == 'open'
    assert byid[RESIDUAL]['status'] == byid[EXCLUDE]['status'] == 'conditional'
    assert byid[ENERGY]['status'] == byid[FINITE]['status'] == 'proved'
    assert byid[WEIGHTS]['status'] == 'open'
    assert FINITE not in byid[MASS]['needs']
    D.mkdir(parents=True, exist_ok=True)
    for module in OWN:
        for folder, suffix in [('receipts','.json'), ('logs','.log')]:
            p = artifact/folder/(module+suffix)
            assert p.is_file()
            shutil.copyfile(p, D/(module+suffix))
    # Preserve every manifested text byte, including external bootstrap provenance,
    # source/configuration snapshots and helper bytes. Binary owned output parts
    # are retained separately below. Inherited evidence remains inherited evidence.
    archive = {}
    for name in manifest['files']:
        if not name.startswith('target-artifacts/'):
            p = artifact/name
            assert sha(p) == manifest['files'][name]['sha256']
            archive[name] = p.read_bytes().decode('utf-8')
    (D/'dependency-evidence.json.gz').write_bytes(gzip.compress(
        json.dumps(archive, ensure_ascii=False, sort_keys=True).encode(), mtime=0))
    shutil.copyfile(artifact/'manifest.json', D/'hosted-artifact-manifest.json')
    shutil.copyfile(candidate, D/candidate.name)
    shutil.copyfile(args.accepted, D/'independent-hosted-acceptance.json')
    for kind, provider in providers.items():
        shutil.copyfile(provider,D/f'provider-{kind}.json')
    for name in ['profile-mass-referee.md','profile-mass-selected-referee.md',
                 'profile-mass-referee-all-sources.json','accept_profile_mass_hosted.py',
                 'repair_profile_mass_edge.py','integrate_selected_profile_mass.py']:
        shutil.copyfile(B/name, D/name)
    for name in ['profile-mass-hosted-extended-referee.md',
                 'profile-mass-hosted-extended-referee-sources.json',
                 'extended-independent-static-review.json','extended-independent-resource-review.json']:
        shutil.copyfile(B/'hosted'/name, D/name)
    for path in (B/'hosted').glob('profile-mass-hosted-memory-referee*'):
        if path.is_file():
            shutil.copyfile(path,D/path.name)
    for path in (artifact/'helpers').iterdir():
        if path.is_file():
            q = D/'hosted-helpers'/path.name
            q.parent.mkdir(exist_ok=True)
            shutil.copyfile(path, q)
    # Small owned compiled outputs are retained, independently of expiring Actions artifacts.
    with tarfile.open(D/'owned-compiled-artifacts.tar.gz', 'w:gz') as out:
        for path in sorted((artifact/'target-artifacts').rglob('*')):
            if path.is_file():
                out.add(path, arcname=str(path.relative_to(artifact/'target-artifacts')), recursive=False)
    paper = json.loads((B/'paper/build-validation.json').read_text())
    assert paper['status'] == 'PASS'
    assert sha(R/paper['source']) == paper['sourceSha256']
    assert sha(R/paper['pdf']) == paper['pdfSha256']
    for old, new in [('build-validation.json','manuscript-validation.json'),
                     ('reference-locations.json','manuscript-reading-locations.json'),
                     ('rebuild.py','manuscript-build.py'),
                     ('s2_flows_bridgeless_graphs.log','manuscript-final-build.log')]:
        shutil.copyfile(B/'paper'/old, D/new)
    evidence_ref = 'evidence/retained-cylindrical-profile-mass.json'
    common = (' Six exact owned modules have fresh strict checks; two exhaustive actual-origin audits '
              'check all generated/private declarations and seventeen public heads (fifteen theorems '
              'and two definitions) recursively against only the standard three axioms. Independent '
              'full-contract, same-witness, manuscript and source-bound artifact reviews passed. See '+evidence_ref+'.')
    byid[MASS]['needs'].append(FINITE)
    byid[MASS]['evidence'] = (
        'The literal retained outgoing and required incoming members construct one strict original '
        'subsequence and a nonempty finite RetainedProfileChain, preserving complete exterior and '
        'intermediate chords, separated centres, physical convergence and compact original-density '
        'mass readback. Its total original energy plus 2π is at most the source energy. The compact '
        'window, closed Lagrangian embeddings, finite transverse full chord carrier and actual factor-period '
        'bubble cost are derived on the same retainedData hQ W p s b. The unconditional outgoing/incoming '
        'theorems supply the now-proved retained-member energy–index identity on the same physical selection. '
        'There is no independent mass/cost certificate, regularity, distinct-end, index budget, class '
        'conservation, no-neck equality or complete bubble inventory premise. Incoming covers exactly '
        'edge ∉ s, including the empty stage.'+common)
    byid[RESIDUAL]['evidence'] = (
        'retainedData_outgoing_retainedChain_indexNonpos and retainedData_incoming_retainedChain_indexNonpos '
        'obtain one actual retained chain from the unconditional mass construction and preserve that same '
        'chain, strict subsequence and original +2π energy budget in the conclusion. Applying the proved '
        'energy–index identity to u 0 and that exact c.toMatchedChain gives total full index ≤0. No second '
        'chain is selected through the weaker mass projection, and no regularity or independent energy/index '
        'budget is assumed. The earlier conditional implication and its evidence remain preserved.'+common)
    byid[EXCLUDE]['evidence'] = (
        'select_originalPacket_regularCylindricalMembers_noConcentration calls the original complete '
        'packet/member selector exactly once and returns every original witness and field, including '
        'β, rate, positive δ, F, aL, pStar, S and bStar. At each required incoming stage its selection is '
        'literally S.inSelect s hs (bStar s), with regularity supplied by the same selector. A concentrating '
        'full-index-two original sequence supplies one retained chain whose index is ≤0; chainIndex_pos '
        'gives >0 for that exact c.toMatchedChain using regularity at the original weight and the distinct '
        'full cross-block chords. The final selector has no separate hEI, hMass or hReg premise. Every '
        'supplied actual full-ambient profile also has empty concentration set at its own centres and '
        'positive extraction cost. This is fixed-member concentration exclusion; gradient-blowup bridges, '
        'full compactification, collars and the weighted boundary count remain separate.'+common)
    bindings = {
        MASS: (PREFIX+'Unconditional', 'retainedData_outgoing_retainedChain; retainedData_incoming_retainedChain'),
        RESIDUAL: (PREFIX+'Unconditional', 'retainedData_outgoing_retainedChain_indexNonpos; retainedData_incoming_retainedChain_indexNonpos'),
        EXCLUDE: (PREFIX+'Selected', 'select_originalPacket_regularCylindricalMembers_noConcentration'),
        WEIGHTS: (PREFIX+'Weights', 'retained_crossIncoming_original_exponents_of_energyIndex; retained_crossIncoming_original_weights_of_energyIndex')}
    for key in [MASS, RESIDUAL, EXCLUDE]:
        byid[key]['status'] = 'proved'
        byid[key].pop('conditionalOn', None)
        assert all(byid[i]['status'] == 'proved' for i in byid[key]['needs'])
        additions = [source(bindings[key][0]), source(PREFIX+'SelectedAudit')]
        if key == MASS:
            additions += [source(PREFIX),source(PREFIX+'Audit')]
        byid[key]['files'] = list(dict.fromkeys(byid[key]['files']+additions))
    byid[WEIGHTS]['files'] = list(dict.fromkeys(byid[WEIGHTS]['files']+
        [source(PREFIX), source(PREFIX+'Weights'), source(PREFIX+'Audit')]))
    byid[WEIGHTS]['evidence'] += (
        ' The strictly checked NativeCylindricalProfileMassWeights consumers remove the separate physical '
        'mass premise from the original integral exponent and inverse-circulation quotient-weight products, '
        'retaining the supplied original sequence/profiles/centres, physical selection, regularity weight, '
        'full chords and coefficients. Actual convergence/order/complement-mass premises remain explicit; '
        'the full compactified boundary and collar obligations remain Open. See '+evidence_ref+'.')
    for i, node in enumerate(catalogue['nodes']):
        if node['id'] in CHANGED:
            catalogue['nodes'][i] = copy.deepcopy(byid[node['id']])
    counts = dict(collections.Counter(n['status'] for n in data['nodes']))
    summary = {'date':'2026-12-06','evidence':evidence_ref,'actions':[MASS,RESIDUAL,EXCLUDE],
               'actionStatus':'proved','supportingAction':WEIGHTS,'supportingActionStatusUnchanged':True,
               'statementsAndAssumptionsUnchanged':True,'addedDependency':[FINITE,MASS],
               'existingPositionsAndRoutesUnchanged':True}
    for key in CHANGED:
        contract = audit['activeContracts'][key]
        contract['nodeSha256'] = node_sha(byid[key])
        contract.setdefault('reviewBasis',[]).append('retainedCylindricalProfileMass')
        module, declarations = bindings[key]
        contract.setdefault('sourceChecks',[]).append({'path':source(module),
            'sourceSha256':files[source(module)],'declaration':declarations,
            'materialHypotheses':('Same original datum, full chords and physical selections. Actual energy–index '
                'identity and mass are supplied; final selected exclusion uses the one original selector. '
                'Only the coefficient corollaries retain their actual supplied-profile/regularity premises.')})
    audit['sourceSha256'].update(files)
    audit['statusCounts'] = counts
    audit['activeNodeCount'] = len(data['nodes'])
    audit['activeEdgeCount'] = sum(len(n['needs']) for n in data['nodes'])
    audit['retainedCylindricalProfileMass'] = summary
    catalogue['sourceEvidence']['retainedCylindricalProfileMass'] = copy.deepcopy(summary)
    receipt = {'schema':'jain-first.retained-cylindrical-profile-mass.v2','date':'2026-12-06',
        'status':'PASS','actions':{key:'proved' for key in [MASS,RESIDUAL,EXCLUDE]},
        'sourceHashes':files,'strictChecks':accepted['strictChecks'],'audit':accepted['audit'],
        'validationScope':accepted['validationScope'],'validationCounts':accepted['validationCounts'],
        'proofSourceCommit':accepted['proofSourceCommit'],'runId':accepted['runId'],
        'artifactId':accepted['artifactId'],'artifactSha256':accepted['artifactSha256'],
        'rawDependencyEvidence':'evidence/retained-cylindrical-profile-mass/dependency-evidence.json.gz',
        'rawDependencyEvidenceSha256':sha(D/'dependency-evidence.json.gz'),
        'ownedCompiledArtifacts':'evidence/retained-cylindrical-profile-mass/owned-compiled-artifacts.tar.gz',
        'ownedCompiledArtifactsSha256':sha(D/'owned-compiled-artifacts.tar.gz'),
        'providerMetadata':{kind:{'path':'evidence/retained-cylindrical-profile-mass/provider-'+kind+'.json',
                                 'sha256':sha(D/('provider-'+kind+'.json'))}
                            for kind in providers},
        'independentAcceptance':'evidence/retained-cylindrical-profile-mass/independent-hosted-acceptance.json',
        'independentReviews':['evidence/retained-cylindrical-profile-mass/profile-mass-referee.md',
                              'evidence/retained-cylindrical-profile-mass/profile-mass-selected-referee.md'],
        'paper':paper,'addedDependency':[FINITE,MASS],
        'scopeLimit':'No unconditional Jain proof, full compactification, gluing/collars, continuation bubbling or weighted boundary identity is claimed.'}
    dump(E/'retained-cylindrical-profile-mass.json',receipt)
    dump(D/'prior-action-records.json',previous)
    for path, doc in [(ms,data),(cat,catalogue),(sa,audit)]:
        dump(path,doc)
    for old in before['nodes']:
        new = byid[old['id']]
        for key in ['id','title','statement','assumptions','group','paper','paperLabel']:
            assert old.get(key) == new.get(key), (old['id'],key)
        assert new['needs'] == old['needs']+([FINITE] if old['id']==MASS else [])
        if old['id'] not in CHANGED:
            assert old == new
    spec = importlib.util.spec_from_file_location('repair_profile_mass_edge',B/'repair_profile_mass_edge.py')
    repair = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(repair)
    reason = ('Owner, 6 Dec 2026: work to formalize the biggest main gaps close to the paper, '
        'and fix correspondence where needed; commit, push and merge authorized. The independent '
        'profile-mass referee requires exactly the finite complete member-chord prerequisite into '
        'profile-bubble mass. Add that single edge; retain every existing node, panel and edge geometry.')
    transition = repair.apply_repair(R,reason)
    manifest_path = R/'blueprint/atomic/manifest.json'
    am = json.loads(manifest_path.read_text())
    am['counts']['activeActions'] = len(data['nodes'])
    am['counts']['dependencyArrows'] = audit['activeEdgeCount']
    am['counts']['cataloguedActions'] = len(catalogue['nodes'])
    am['retainedCylindricalProfileMass'] = summary
    dump(manifest_path,am)
    subprocess.run(['python','blueprint/build.py'],cwd=R,check=True)
    transition.update({'before':dict(collections.Counter(n['status'] for n in before['nodes'])),
        'after':counts,'nodes':len(data['nodes']),'edges':audit['activeEdgeCount'],
        'statusChanges':{key:[previous[key]['status'],'proved'] for key in [MASS,RESIDUAL,EXCLUDE]},
        'otherActionsUnchangedExceptSupportingWeightEvidence':True})
    dump(D/'blueprint-transition.json',transition)
    print(json.dumps({'counts':counts,'actions':[MASS,RESIDUAL,EXCLUDE],
                      'nodes':len(data['nodes']),'edges':audit['activeEdgeCount']},indent=2))

if __name__ == '__main__':
    main()
