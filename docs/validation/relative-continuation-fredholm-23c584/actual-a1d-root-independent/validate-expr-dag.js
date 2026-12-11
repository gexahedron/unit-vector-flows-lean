const EXPR_DAG_ROW_SHAPES = [
  [
    "string",
    "string"
  ],
  [
    "name.anonymous"
  ],
  [
    "name.str",
    "name-ref",
    "string-ref"
  ],
  [
    "name.num",
    "name-ref",
    "nat-decimal"
  ],
  [
    "level.zero"
  ],
  [
    "level.succ",
    "level-ref"
  ],
  [
    "level.max",
    "level-ref",
    "level-ref"
  ],
  [
    "level.imax",
    "level-ref",
    "level-ref"
  ],
  [
    "level.param",
    "name-ref"
  ],
  [
    "level.mvar",
    "name-ref"
  ],
  [
    "substring.raw",
    "string-ref",
    "nat-decimal",
    "nat-decimal"
  ],
  [
    "source.none"
  ],
  [
    "source.original",
    "substring-ref",
    "nat-decimal",
    "substring-ref",
    "nat-decimal"
  ],
  [
    "source.synthetic",
    "nat-decimal",
    "nat-decimal",
    "bool"
  ],
  [
    "syntax.missing"
  ],
  [
    "syntax.node",
    "source-ref",
    "name-ref",
    [
      "syntax-ref"
    ]
  ],
  [
    "syntax.atom",
    "source-ref",
    "string-ref"
  ],
  [
    "syntax.ident",
    "source-ref",
    "substring-ref",
    "name-ref",
    [
      "preresolved-ref"
    ]
  ],
  [
    "preresolved.namespace",
    "name-ref"
  ],
  [
    "preresolved.decl",
    "name-ref",
    [
      "string-ref"
    ]
  ],
  [
    "data.string",
    "string-ref"
  ],
  [
    "data.bool",
    "bool"
  ],
  [
    "data.name",
    "name-ref"
  ],
  [
    "data.nat",
    "nat-decimal"
  ],
  [
    "data.int",
    "int-decimal"
  ],
  [
    "data.syntax",
    "syntax-ref"
  ],
  [
    "metadata",
    [
      [
        "name-ref",
        "data-ref"
      ]
    ]
  ],
  [
    "expr.bvar",
    "nat-decimal"
  ],
  [
    "expr.fvar",
    "name-ref"
  ],
  [
    "expr.mvar",
    "name-ref"
  ],
  [
    "expr.sort",
    "level-ref"
  ],
  [
    "expr.const",
    "name-ref",
    [
      "level-ref"
    ]
  ],
  [
    "expr.app",
    "expr-ref",
    "expr-ref"
  ],
  [
    "expr.lam",
    "name-ref",
    "expr-ref",
    "expr-ref",
    "binder-info"
  ],
  [
    "expr.forallE",
    "name-ref",
    "expr-ref",
    "expr-ref",
    "binder-info"
  ],
  [
    "expr.letE",
    "name-ref",
    "expr-ref",
    "expr-ref",
    "expr-ref",
    "bool"
  ],
  [
    "expr.litNat",
    "nat-decimal"
  ],
  [
    "expr.litStr",
    "string-ref"
  ],
  [
    "expr.mdata",
    "metadata-ref",
    "expr-ref"
  ],
  [
    "expr.proj",
    "name-ref",
    "nat-decimal",
    "expr-ref"
  ]
];

function parseStrictJson(input) {
  let p = 0;
  function fail(message) { throw Error(message + " at JSON offset " + p); }
  function white() { while (p < input.length && /[ \t\r\n]/.test(input[p])) p++; }
  function string() {
    const start = p;
    if (input[p++] !== '"') fail("Expected JSON string");
    while (p < input.length) {
      const c = input[p++];
      if (c === '"') return JSON.parse(input.slice(start, p));
      if (c === "\\") {
        if (p >= input.length) fail("Unterminated JSON escape");
        const e = input[p++];
        if (e === "u") {
          if (!/^[0-9a-fA-F]{4}$/.test(input.slice(p,p+4))) fail("Invalid Unicode escape");
          p += 4;
        } else if (!'"\\/bfnrt'.includes(e)) fail("Invalid JSON escape");
      } else if (c.charCodeAt(0) < 32) fail("Unescaped JSON control");
    }
    fail("Unterminated JSON string");
  }
  function value(depth) {
    if (depth > 32) fail("Excessive JSON container depth");
    white();
    const c = input[p];
    if (c === '"') return string();
    if (c === "[") {
      p++; white(); const a = [];
      if (input[p] === "]") { p++; return a; }
      for (;;) {
        a.push(value(depth+1)); white();
        if (input[p] === "]") { p++; return a; }
        if (input[p++] !== ",") fail("Expected JSON array separator");
      }
    }
    if (c === "{") {
      p++; white(); const o = Object.create(null), keys = new Set();
      if (input[p] === "}") { p++; return o; }
      for (;;) {
        white(); if (input[p] !== '"') fail("Expected JSON object key");
        const k = string();
        if (keys.has(k)) fail("Duplicate JSON object key");
        keys.add(k); white();
        if (input[p++] !== ":") fail("Expected JSON colon");
        o[k] = value(depth+1); white();
        if (input[p] === "}") { p++; return o; }
        if (input[p++] !== ",") fail("Expected JSON object separator");
      }
    }
    for (const [word, result] of [["true",true],["false",false],["null",null]]) {
      if (input.slice(p,p+word.length) === word) { p += word.length; return result; }
    }
    const m = /^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(input.slice(p));
    if (!m) fail("Invalid JSON value");
    if (!/^(?:0|[1-9][0-9]*)$/.test(m[0])) fail("Noncanonical numeric node index");
    p += m[0].length; const n = Number(m[0]);
    if (!Number.isSafeInteger(n)) fail("Inexact numeric node index");
    return n;
  }
  const result = value(0); white();
  if (p !== input.length) fail("Trailing JSON data");
  return result;
}

function validateExprDag(text, limits = {}) {
  const maxWork = limits.maxWork === undefined ? 1000000 : limits.maxWork;
  const maxChars = limits.maxChars === undefined ? 90*1024*1024 : limits.maxChars;
  if (typeof text !== "string" || text.length > maxChars) throw Error("Expression record exceeds text bound");
  const graph = parseStrictJson(text);
  if (!graph || Array.isArray(graph) || typeof graph !== "object") throw Error("Expected graph object");
  const keys = Object.keys(graph).sort();
  if (JSON.stringify(keys) !== JSON.stringify(["nodes","root","roundtrip","schema"])) throw Error("Wrong graph fields");
  if (graph.schema !== "lean-expr-dag-v1" || graph.roundtrip !== true) throw Error("Wrong schema or roundtrip");
  const nodes = graph.nodes;
  if (!Array.isArray(nodes) || !nodes.length || nodes.length > maxWork) throw Error("Invalid node count");
  if (!Number.isSafeInteger(graph.root) || graph.root < 0 || graph.root >= nodes.length) throw Error("Invalid root index");
  const shapes = new Map(EXPR_DAG_ROW_SHAPES.map(row => [row[0],row]));
  const categories = [], edges = [], loose = [], anonymous = [], sorryName = [];
  const rowKeys = new Set();
  let cost = nodes.length;
  function category(tag) { return tag.includes(".") ? tag.split(".")[0] : tag; }
  function check(x, shape, index, refs) {
    if (Array.isArray(shape)) {
      if (shape.length !== 1 || !Array.isArray(x)) throw Error("Wrong ordered array shape");
      for (const child of x) {
        const item = shape[0];
        if (Array.isArray(item)) {
          if (!Array.isArray(child) || child.length !== item.length) throw Error("Wrong ordered tuple shape");
          for (let k=0;k<item.length;k++) check(child[k],item[k],index,refs);
        } else check(child,item,index,refs);
      }
      return;
    }
    if (shape.endsWith("-ref")) {
      const expected = shape.slice(0,-4);
      if (!Number.isSafeInteger(x) || x < 0 || x >= index || categories[x] !== expected) throw Error("Invalid typed postorder reference");
      refs.push(x); cost++;
      if (cost > maxWork) throw Error("Graph work budget exceeded");
      return;
    }
    if (shape === "string") {
      if (typeof x !== "string") throw Error("Invalid string payload");
      for (let k=0;k<x.length;k++) {
        const cp = x.codePointAt(k);
        if (cp >= 0xD800 && cp <= 0xDFFF) throw Error("Invalid Unicode scalar payload");
        if (cp > 0xFFFF) k++;
      }
    } else if (shape === "bool") {
      if (typeof x !== "boolean") throw Error("Invalid Boolean payload");
    } else if (shape === "nat-decimal") {
      if (typeof x !== "string" || !/^(?:0|[1-9][0-9]*)$/.test(x)) throw Error("Invalid natural decimal");
    } else if (shape === "int-decimal") {
      if (typeof x !== "string" || !/^(?:0|-?[1-9][0-9]*)$/.test(x)) throw Error("Invalid integer decimal");
    } else if (shape === "binder-info") {
      if (!["default","implicit","strictImplicit","instImplicit"].includes(x)) throw Error("Invalid binder annotation");
    } else throw Error("Unknown grammar payload");
  }
  for (let i=0;i<nodes.length;i++) {
    const row = nodes[i];
    if (!Array.isArray(row) || typeof row[0] !== "string") throw Error("Invalid constructor row");
    const shape = shapes.get(row[0]);
    if (!shape || row.length !== shape.length) throw Error("Wrong constructor or arity");
    const refs = [];
    for (let j=1;j<shape.length;j++) check(row[j],shape[j],i,refs);
    categories.push(category(row[0])); edges.push(refs);
    const key = JSON.stringify(row);
    if (rowKeys.has(key)) throw Error("Duplicate exact constructor row");
    rowKeys.add(key);
    anonymous.push(row[0] === "name.anonymous");
    sorryName.push(row[0] === "name.str" && anonymous[row[1]] && nodes[row[2]][1] === "sorryAx");
    const tag = row[0];
    if (tag === "expr.fvar" || tag === "expr.mvar" || tag === "level.mvar") throw Error("Open variable in closed expression");
    if (tag === "expr.const" && sorryName[row[1]]) throw Error("sorryAx in closed expression");
    let bound = 0;
    if (tag === "expr.bvar") {
      if (row[1].length > String(nodes.length).length || Number(row[1]) >= nodes.length) throw Error("Unclosable bound variable");
      bound = Number(row[1])+1;
    } else if (tag === "expr.app") bound = Math.max(loose[row[1]],loose[row[2]]);
    else if (tag === "expr.lam" || tag === "expr.forallE") bound = Math.max(loose[row[2]],Math.max(0,loose[row[3]]-1));
    else if (tag === "expr.letE") bound = Math.max(loose[row[2]],loose[row[3]],Math.max(0,loose[row[4]]-1));
    else if (tag === "expr.mdata") bound = loose[row[2]];
    else if (tag === "expr.proj") bound = loose[row[3]];
    loose.push(bound);
  }
  if (categories[graph.root] !== "expr" || loose[graph.root] !== 0) throw Error("Root is not a closed expression");
  const seen = new Uint8Array(nodes.length), order = [], stack = [[graph.root,false]];
  while (stack.length) {
    const [i,done] = stack.pop();
    if (done) { order.push(i); continue; }
    if (seen[i]) continue;
    seen[i] = 1; stack.push([i,true]);
    for (let j=edges[i].length-1;j>=0;j--) stack.push([edges[i][j],false]);
  }
  if (order.length !== nodes.length) throw Error("Unreachable constructor nodes");
  for (let i=0;i<order.length;i++) if (order[i] !== i) throw Error("Noncanonical first-occurrence postorder");
  const canonical = JSON.stringify({schema:graph.schema,root:graph.root,nodes:graph.nodes,roundtrip:true});
  return {graph,canonical,nodes:nodes.length,edges:cost-nodes.length,work:cost,closed:true,complete:true};
}
