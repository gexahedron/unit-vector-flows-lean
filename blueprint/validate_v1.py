"""Check the earlier manuscripts' proof coverage and attach Lean line anchors."""

import re


def check_actions(data, root):
    manuscript = (root / data['mathSources']['manuscript']['tex']).read_text()
    proof = manuscript.split(r'\section{Consequences}')[0]
    proof = re.sub(r'(?<!\\)%[^\n]*', '', proof)
    section = serial = 0
    numbered = {}
    for kind, key in re.findall(
            r'\\section\s*\{|\\begin\{(theorem|lemma|proposition)\}\s*(?:\[[^]]*\]\s*)?\\label\{([^}]+)\}', proof):
        if not kind:
            section, serial = section + 1, 0
        else:
            serial += 1
            numbered[key] = f'{kind.title()} {section}.{serial}'
    nodes = {n['id']: n for n in data['nodes']}
    assert nodes[data['meta']['proofRoot']]['paperResult'] == 'thm:main'
    steps = {n['paperResult']: n['paperLabel'] for n in data['nodes'] if 'paperResult' in n}
    assert steps == numbered, 'Numbered manuscript proof coverage changed'
    for ref in data['mathReferences'].values():
        first, last = ref['lines']
        assert 1 <= first <= last <= len(proof.splitlines()), ref
    source = {}
    for n in data['nodes']:
        assert n['status'] in {'proved', 'conditional', 'open'}
        assert n['statement'].strip() and len(n['needs']) == len(set(n['needs'])), n['id']
        assert not n.keys() & {'done', 'todo', 'summary', 'scopeNote', 'panel', 'area'}
        if n.get('paperResult'):
            assert numbered[n['paperResult']] == n['paperLabel']
        if n['status'] == 'conditional':
            assert {p['node']: p['hypothesis'] for p in n['conditionalOn']} == {
                key: nodes[key]['statement'] for key in n['needs'] if nodes[key]['status'] != 'proved'
            }, f"Missing or outdated premise on {n['id']}"
        assert set(n['files']) == {entry['path'] for entry in n['leanReferences']}
        if n['status'] != 'open':
            assert any('declaration' in entry for entry in n['leanReferences']), n['id']
        for entry in n['leanReferences']:
            if 'declaration' not in entry:
                continue
            path = entry['path']
            if path not in source:
                source[path] = (root / path).read_text()
            # A declaration may be qualified at the definition or live in a namespace.
            namespace, _, name = entry['declaration'].rpartition('.')
            pattern = (r"\b(?:theorem|lemma|def|structure|abbrev|instance|inductive|class)\s+"
                       r"(?:[\w.']+\.)?" + re.escape(name) + r"(?![\w'.])")
            if entry.get('audit'):
                # Imported results point to their pinned axiom check in the repository.
                pattern = r"(?m)^#print axioms " + re.escape(entry['declaration']) + r"\s*$"
            matches = list(re.finditer(pattern, source[path]))
            if len(matches) > 1 and not namespace:
                matches = [m for m in matches if m.group().split()[-1] == name]
            if len(matches) > 1 and namespace:
                # Disambiguate identically named fields in adjacent namespaces.
                matches = [m for m in matches if namespace + '.' + name in m.group()
                           or source[path].rfind('namespace ' + namespace, 0, m.start())
                           > source[path].rfind('end ' + namespace, 0, m.start())]
            assert len(matches) == 1, f"Missing or ambiguous declaration in {path}: {entry['declaration']}"
            match, = matches
            entry['line'] = source[path].count('\n', 0, match.start()) + 1
