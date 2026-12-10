#!/usr/bin/env python3
"""Independent exact-schema validator for lean-expr-dag-v1 audit records.

Checks postorder references, every constructor field, metadata order and all
reachable roots. Recomputes loose-bound-variable ranges and free/metavariable
flags without Lean's cached Expr.Data. Full records remain in the audit log;
this verifier retains only graph edges, closure data and a cumulative digest.
"""
from __future__ import annotations
from collections import Counter
import hashlib
import json
import re

FORMAT = 'lean-expr-dag-v1'
NAT = re.compile(r'(?:0|[1-9][0-9]*)\Z')
INT = re.compile(r'(?:0|[1-9][0-9]*|-[1-9][0-9]*)\Z')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def string(value):
    require(type(value) is str, 'Expected a string')


def natural(value):
    require(type(value) is str and NAT.fullmatch(value) is not None, 'Noncanonical natural string')


def integer(value):
    require(type(value) is str and INT.fullmatch(value) is not None, 'Noncanonical integer string')


def boolean(value):
    require(type(value) is bool, 'Expected an exact Boolean')


def array(value, size=None):
    require(type(value) is list and (size is None or len(value) == size), 'Wrong array shape')


def name(value):
    # Iterative descent preserves all anonymous/string/numeric prefix fields.
    while True:
        array(value)
        require(bool(value), 'Empty Name constructor')
        tag = value[0]
        if tag == 'anonymous':
            array(value, 1)
            return
        require(tag in ('str', 'num'), 'Unknown Name constructor')
        array(value, 3)
        (string if tag == 'str' else natural)(value[2])
        value = value[1]


def level(value):
    """Validate complete level structure and return its metavariable flag."""
    stack = [value]
    has_mvar = False
    while stack:
        item = stack.pop()
        array(item)
        require(bool(item), 'Empty Level constructor')
        tag = item[0]
        if tag == 'zero':
            array(item, 1)
        elif tag == 'succ':
            array(item, 2)
            stack.append(item[1])
        elif tag in ('max', 'imax'):
            array(item, 3)
            stack.extend(item[1:])
        elif tag in ('param', 'mvar'):
            array(item, 2)
            name(item[1])
            has_mvar = has_mvar or tag == 'mvar'
        else:
            raise ValueError('Unknown Level constructor')
    return has_mvar


def substring(value):
    array(value, 3)
    string(value[0])
    natural(value[1])
    natural(value[2])
    # Substring.Raw permits invalid positions; imposing slice validity would
    # reject valid raw constructor data and would not be a lossless decoder.


def source_info(value):
    array(value)
    require(bool(value), 'Empty SourceInfo constructor')
    tag = value[0]
    if tag == 'none':
        array(value, 1)
    elif tag == 'synthetic':
        array(value, 4)
        natural(value[1])
        natural(value[2])
        boolean(value[3])
    elif tag == 'original':
        array(value, 5)
        substring(value[1])
        natural(value[2])
        substring(value[3])
        natural(value[4])
    else:
        raise ValueError('Unknown SourceInfo constructor')


def preresolved(value):
    array(value)
    require(bool(value), 'Empty Preresolved constructor')
    if value[0] == 'namespace':
        array(value, 2)
        name(value[1])
    elif value[0] == 'decl':
        array(value, 3)
        name(value[1])
        array(value[2])
        for field in value[2]:
            string(field)
    else:
        raise ValueError('Unknown Preresolved constructor')


def syntax(value):
    stack = [value]
    while stack:
        item = stack.pop()
        array(item)
        require(bool(item), 'Empty Syntax constructor')
        tag = item[0]
        if tag == 'missing':
            array(item, 1)
        elif tag == 'node':
            array(item, 4)
            source_info(item[1])
            name(item[2])
            array(item[3])
            stack.extend(item[3])
        elif tag == 'atom':
            array(item, 3)
            source_info(item[1])
            string(item[2])
        elif tag == 'ident':
            array(item, 5)
            source_info(item[1])
            substring(item[2])
            name(item[3])
            array(item[4])
            for choice in item[4]:
                preresolved(choice)
        else:
            raise ValueError('Unknown Syntax constructor')


def data_value(value):
    array(value, 2)
    validators = {'ofString': string, 'ofBool': boolean, 'ofName': name,
                  'ofNat': natural, 'ofInt': integer, 'ofSyntax': syntax}
    require(type(value[0]) is str and value[0] in validators, 'Unknown DataValue constructor')
    validators[value[0]](value[1])


def metadata(value):
    array(value)
    # Keep the actual list order and duplicate keys; never coerce to a dict.
    for entry in value:
        array(entry, 2)
        name(entry[0])
        data_value(entry[1])


FIELDS = {
    'bvar': {'index'}, 'fvar': {'name'}, 'mvar': {'name'}, 'sort': {'level'},
    'const': {'name', 'levels'}, 'app': {'fn', 'arg'},
    'lam': {'name', 'type', 'body', 'binder_info'},
    'forallE': {'name', 'type', 'body', 'binder_info'},
    'letE': {'name', 'type', 'value', 'body', 'nondep'}, 'lit': {'literal'},
    'mdata': {'metadata', 'body'}, 'proj': {'type_name', 'index', 'struct'},
}
CHILDREN = {'app': ('fn', 'arg'), 'lam': ('type', 'body'),
            'forallE': ('type', 'body'), 'letE': ('type', 'value', 'body'),
            'mdata': ('body',), 'proj': ('struct',)}


class LeanExprDAG:
    def __init__(self):
        self.edges = []
        self.closedness = []  # (looseBVarRange, hasFVar, hasMVar)
        self.constructor_counts = Counter()
        self.root_references = []
        self.root_keys = set()
        self.node_digest = hashlib.sha256()

    def add(self, row):
        require(type(row) is dict, 'Expr node must be an object')
        index = row.get('id')
        ctor = row.get('ctor')
        require(type(index) is int and index == len(self.edges), 'Nonconsecutive/duplicate Expr node id')
        require(type(ctor) is str and ctor in FIELDS, 'Unknown Expr constructor')
        require(set(row) == {'id', 'ctor'} | FIELDS[ctor], 'Missing/extra Expr constructor fields')
        child_ids = tuple(row[key] for key in CHILDREN.get(ctor, ()))
        require(all(type(i) is int and 0 <= i < index for i in child_ids), 'Invalid forward/cyclic Expr reference')
        child_stats = [self.closedness[i] for i in child_ids]
        loose = max((s[0] for s in child_stats), default=0)
        fvar = any(s[1] for s in child_stats)
        mvar = any(s[2] for s in child_stats)
        if ctor == 'bvar':
            natural(row['index'])
            loose = int(row['index']) + 1
        elif ctor in ('fvar', 'mvar'):
            name(row['name'])
            fvar, mvar = ctor == 'fvar', ctor == 'mvar'
        elif ctor == 'sort':
            mvar = level(row['level'])
        elif ctor == 'const':
            name(row['name'])
            array(row['levels'])
            # Validate every level even after the first metavariable is found.
            flags = [level(u) for u in row['levels']]
            mvar = any(flags)
        elif ctor in ('lam', 'forallE'):
            name(row['name'])
            require(row['binder_info'] in ('default', 'implicit', 'strictImplicit', 'instImplicit')
                    and type(row['binder_info']) is str, 'Wrong binder annotation')
            loose = max(child_stats[0][0], max(child_stats[1][0] - 1, 0))
        elif ctor == 'letE':
            name(row['name'])
            boolean(row['nondep'])
            loose = max(child_stats[0][0], child_stats[1][0], max(child_stats[2][0] - 1, 0))
        elif ctor == 'lit':
            array(row['literal'], 2)
            tag, value = row['literal']
            require(tag in ('natVal', 'strVal'), 'Wrong Literal constructor')
            (natural if tag == 'natVal' else string)(value)
        elif ctor == 'mdata':
            metadata(row['metadata'])
        elif ctor == 'proj':
            name(row['type_name'])
            natural(row['index'])
        # Application fields were fully checked by the exact key/reference schema.
        self.edges.append(child_ids)
        self.closedness.append((loose, fvar, mvar))
        self.constructor_counts[ctor] += 1
        encoded = json.dumps(row, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()
        self.node_digest.update(encoded + b'\n')

    def root(self, reference, owner, field, require_closed=True):
        require(type(reference) is dict and set(reference) == {'format', 'root'}, 'Wrong expression-root schema')
        require(reference['format'] == FORMAT, 'Wrong raw-expression format')
        root = reference['root']
        require(type(root) is int and 0 <= root < len(self.edges), 'Missing expression root')
        key = (owner, field)
        require(key not in self.root_keys, 'Repeated semantic expression root')
        self.root_keys.add(key)
        closed = self.closedness[root] == (0, False, False)
        require(not require_closed or closed, 'Open expression in required semantic root')
        self.root_references.append({'owner': owner, 'field': field, 'root': root,
                                     'closed': closed, 'loose_bvar_range': self.closedness[root][0],
                                     'has_fvar': self.closedness[root][1], 'has_mvar': self.closedness[root][2]})

    def finish(self, nodes, roots, require_closed=True):
        require(type(nodes) is int and nodes == len(self.edges), 'Wrong final Expr node count')
        require(type(roots) is int and roots == len(self.root_references), 'Wrong final semantic-root count')
        require(nodes > 0 and roots > 0, 'Empty expression inventory')
        require(not require_closed or all(r['closed'] for r in self.root_references), 'Required roots are not closed')
        reachable = set()
        stack = [r['root'] for r in self.root_references]
        while stack:
            index = stack.pop()
            if index in reachable:
                continue
            reachable.add(index)
            stack.extend(self.edges[index])
        require(len(reachable) == nodes, 'Unreachable/unassigned serialized expression nodes')
        return {'format': FORMAT, 'nodes': nodes, 'semantic_roots': roots,
                'constructor_counts': dict(sorted(self.constructor_counts.items())),
                'canonical_node_table_sha256': self.node_digest.hexdigest(),
                'all_nodes_reachable': True, 'closed_roots_required': require_closed,
                'root_references': self.root_references}
