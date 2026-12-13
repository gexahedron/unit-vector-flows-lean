"""Connect numbered v2 conclusions to the selected proof without changing its DAG."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
STATUS = {'proved': 'Lean match', 'partial': 'Partial', 'conditional': 'Conditional', 'open': 'Open'}
KINDS = ('theorem', 'lemma', 'proposition', 'corollary', 'conjecture')


def sha256(text):
    return hashlib.sha256(text.encode()).hexdigest()


def manuscript_results(source):
    """Read the manuscript's shared theorem counter and retain the actual TeX."""
    # Keep line offsets stable for the source links, including commented lines.
    text = re.sub(r'(?<!\\)%[^\n]*', '', source)
    kinds = '|'.join(KINDS)
    declared = set(re.findall(r'\\declaretheorem(?:\[[^]]*\])?\{([^}]+)\}', text))
    assert declared == set(KINDS), 'Review v2 theorem environments and numbering'
    assert not re.search(r'\\(?:set|addto)counter\{(?:section|theorem)\}', text), 'Review v2 numbering'
    tokens = re.compile(r'\\section\s*\{|\\(begin|end)\{(' + kinds + r')\}')
    section = serial = 0
    current = None
    results = {}
    for token in tokens.finditer(text):
        event, kind = token.groups()
        if event != 'end':
            assert current is None, 'Unclosed or nested v2 result'
            if event == 'begin':
                assert section, 'Unnumbered v2 result'
                current = token
                serial += 1
            else:
                section += 1
                serial = 0
            continue
        assert current and current[2] == kind, 'Mismatched v2 environment'
        block = text[current.start():token.end()]
        # A statement may itself contain a labelled equation.
        label = re.match(r'\s*(?:\[[^]]*\])?\s*\\label\{([\w:-]+)\}', text[current.end():token.start()])
        assert label, f'Missing v2 statement label in {block[:90]}'
        key = label[1]
        assert key not in results and text.count(r'\label{' + key + '}') == 1, f'Duplicate v2 label {key}'
        first = text.count('\n', 0, current.start()) + 1
        if kind != 'conjecture':
            results[key] = dict(label=key, kind=kind, number=f'{section}.{serial}', tex=block,
                                first=first, last=first + block.count('\n'),
                                texSha256=sha256(' '.join(block.split())))
        current = None
    assert current is None and results, 'Missing or unclosed v2 results'
    return results


def declaration_locations(pins, root):
    """Check exact files and resolve declaration names to lines in this checkout."""
    locations = {}
    for name, digest in pins.items():
        path = (root / name).resolve()
        assert path.is_relative_to(root / 'JainFirst') and path.suffix == '.lean' and path.is_file(), name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, f'Review v2 Lean evidence in {name}'
        for line, text in enumerate(path.read_text().splitlines(), 1):
            decl = re.match(r'^(?:@\[[^]]+\] )?(?:(?:noncomputable|public|protected) )*'
                            r'(theorem|lemma|def|abbrev) ([^\s(:{]+)', text)
            if decl:
                key = name + '#' + decl[2]
                locations.setdefault(key, []).append(dict(path=name, name=decl[2], line=line, kind=decl[1]))
    return locations


def result_status(actions):
    states = {action['status'] for action in actions}
    if len(states) == 1:
        return next(iter(states))
    return 'partial' if states & {'open', 'partial'} else 'conditional'


def compile_paper(registry, manuscript, nodes, root=ROOT):
    """A graph alias follows its live status. Supporting work cannot close a gap."""
    records = {r['label']: r for r in registry['results']}
    assert len(records) == len(registry['results']), 'Duplicate v2 result record'
    assert records.keys() == manuscript.keys(), f'Unmapped or stale v2 results: {records.keys() ^ manuscript.keys()}'
    locations = declaration_locations(registry['sourceSha256'], root)
    used, action_ids, results = set(), set(), []
    for label, entry in manuscript.items():
        row = records[label]
        assert set(row) == {'label', 'title', 'texSha256', 'actions', 'uses'}, label
        assert row['texSha256'] == entry['texSha256'], f'Review changed v2 statement {label}'
        assert row['title'].strip() and row['actions'], f'Missing v2 actions for {label}'
        uses = row['uses']
        assert len(set(uses)) == len(uses) and set(uses) <= records.keys() - {label}, label
        actions = []
        for act in row['actions']:
            assert set(act) <= {'id', 'statement', 'node', 'gap', 'match', 'support', 'lean'}, label
            modes = set(act) & {'node', 'gap', 'match'}
            assert len(modes) == 1, f'Choose exactly one v2 binding for {label}'
            mode = modes.pop()
            assert act[mode].strip(), f'Empty {mode} for {label}'
            if mode == 'node':
                key = act['node']
                assert key in nodes and 'id' not in act and 'statement' not in act, f'Invalid v2 alias {key}'
                statement = nodes[key]['statement']
                status = nodes[key]['status']
            else:
                key = act['id']
                assert re.fullmatch('v2-[a-z0-9-]+', key) and key not in nodes, key
                statement = act['statement']
                status = 'open' if mode == 'gap' else 'proved'
            assert statement.strip() and key not in action_ids, f'Empty or duplicate v2 action {key}'
            action_ids.add(key)
            support = act.get('support', [])
            assert len(set(support)) == len(support) and set(support) <= nodes.keys() - {key}, key
            sources = []
            assert len(set(act.get('lean', []))) == len(act.get('lean', [])), key
            for ref in act.get('lean', []):
                assert len(locations.get(ref, [])) == 1, f'Missing or ambiguous Lean declaration {ref}'
                source = locations[ref][0]
                used.add(source['path'])
                sources.append(source)
            if mode == 'match':
                assert any(s['kind'] in ('lemma', 'theorem') for s in sources), f'No Lean theorem for {key}'
                assert all(nodes[n]['status'] == 'proved' for n in support), f'Unfinished input for {key}'
            actions.append(dict(id=key, statement=statement, status=status, mode=mode,
                                note='' if mode == 'node' else act[mode], support=support, sources=sources))
        results.append(dict(entry, title=row['title'], uses=uses, actions=actions,
                            status=result_status(actions)))
    assert used == registry['sourceSha256'].keys(), 'Unused v2 evidence pins'
    return summary(results)


def summary(results):
    counts = Counter(r['status'] for r in results)
    total = sum(counts.values())
    assert total, 'No numbered v2 results'
    return dict(results=results, counts=dict(counts), total=total, statuses=STATUS,
                matched=counts['proved'], percent=f"{100 * counts['proved'] / total:.1f}%")


def proof_results(report):
    """Keep only the printed argument leading to the main theorem."""
    records = {r['label']: r for r in report['results']}
    selected, visiting = set(), set()

    def visit(key):
        assert key not in visiting, f'Circular paper argument at {key}'
        if key in selected:
            return
        visiting.add(key)
        for dependency in records[key]['uses']:
            visit(dependency)
        visiting.remove(key)
        selected.add(key)

    visit('thm:main')
    return summary([r for r in report['results'] if r['label'] in selected])


def add_paper_actions(data, source):
    registry = json.loads((HERE / 'v2-actions.json').read_text())
    proof_labels = {r['label'] for r in registry['results']}
    registry['results'].extend(json.loads((ROOT / 'docs/v2-consequences.json').read_text()))
    manuscript = manuscript_results((ROOT / source['tex']).read_text())
    nodes = {n['id']: n for n in data['nodes']}
    report = compile_paper(registry, manuscript, nodes)
    data['paper'] = proof_results(report)
    assert {r['label'] for r in data['paper']['results']} == proof_labels, \
        'The v2 blueprint must contain exactly the proof of the main theorem'
    data['paper']['links'] = graph_links(data['paper']['results'], nodes)
    return report


def graph_links(results, nodes):
    """Find the closest paper uses downstream, keeping indirect links distinct."""
    consumers = {key: set() for key in nodes}
    for key, node in nodes.items():
        for parent in node['needs']:
            consumers[parent].add(key)
    direct = {key: set() for key in nodes}
    for row in results:
        for action in row['actions']:
            if action['mode'] == 'node':
                direct[action['id']].add(row['label'])
            for key in action['support']:
                direct[key].add(row['label'])
    links = {}
    for key in nodes:
        seen, level = set(), {key}
        while level:
            labels = set().union(*(direct[n] for n in level))
            if labels:
                links[key] = dict(direct=bool(direct[key]),
                                  labels=[r['label'] for r in results if r['label'] in labels])
                break
            seen.update(level)
            level = set().union(*(consumers[n] for n in level)) - seen
        assert key in links, f'No downstream v2 result for {key}'
    return links


def write_paper_index(paper, source, nodes):
    """Readable on GitHub as well as in the two offline diagram views."""
    proof = proof_results(paper)
    lines = [
        '# Version 2 results and proof actions', '',
        '<!-- Generated by blueprint/build.py from v2-actions.json, v2-consequences.json and the manuscript. -->', '',
        f"**{proof['matched']} of {proof['total']} numbered results ({proof['percent']}) in the "
        "[proof of Jain’s conjecture](../blueprint/index.html#v2) have Lean matches for every conclusion.** "
        f"Including the separate consequences gives {paper['matched']} of {paper['total']} ({paper['percent']}). "
        "Each result counts once.", '',
        "A Lean match identifies declarations for the printed claim under its hypotheses. "
        "Partial means that only some conclusions match. Conditional means that an application still needs an input. "
        "Open means the full claim lacks a recorded match. The [proof diagram](../blueprint/index.html) counts individual steps of the chosen proof. "
        "This comparison does not certify the proof.", '',
        '| Paper | Result | Coverage | Matched actions |', '| --- | --- | --- | ---: |']
    labels = {r['label'] for r in proof['results']}
    for r in paper['results']:
        title = f"{r['kind'].title()} {r['number']}"
        if r['label'] not in labels:
            title += ' (consequence)'
        link = f"[{title}](../{source['tex']}#L{r['first']}-L{r['last']})"
        actions = r['actions']
        matched = sum(a['status'] == 'proved' for a in actions)
        lines.append(f"| {link} | [{r['title']}](#{r['label'].replace(':', '-')}) | "
                     f"{STATUS[r['status']]} | {matched}/{len(actions)} |")
    lines += ['', '## Actions by result']
    for r in paper['results']:
        lines += ['', f"""<a id="{r['label'].replace(':', '-')}"></a>""", '',
                  f"### {r['kind'].title()} {r['number']} · {r['title']}", '']
        for a in r['actions']:
            refs = [f"[`{s['name']}`](../{s['path']}#L{s['line']})" for s in a['sources']]
            ids = ([a['id']] if a['mode'] == 'node' else []) + a['support']
            lines.append(f"- **{STATUS[a['status']]}** · {a['statement']}" +
                         (f" {a['note']}" if a['note'] else ''))
            if a['mode'] == 'node' and nodes[a['id']].get('assumptions'):
                lines.append(f"  - Hypotheses · {nodes[a['id']]['assumptions']}")
            if refs:
                heading = 'Lean' if a['status'] == 'proved' else 'Supporting declarations'
                lines.append(f"  - {heading} · " + ' · '.join(refs))
            if ids:
                lines.append("  - Graph · " + ' · '.join(f"[`{key}`](../blueprint/index.html#{key})" for key in ids))
    (ROOT / 'docs/v2-results.md').write_text('\n'.join(lines) + '\n')
