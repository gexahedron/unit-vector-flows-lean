
function buildExprDagFixtures() {
  const shapes = new Map(EXPR_DAG_ROW_SHAPES.map(r => [r[0],r]));
  const N = (tag,...fields) => ({tag,fields});
  const anonymous = () => N("name.anonymous");
  const string = s => N("string",s);
  const name = s => N("name.str",anonymous(),string(s));
  const zero = () => N("level.zero");
  const sort = () => N("expr.sort",zero());
  const raw = () => N("substring.raw",string("λx. x 🌸"),"1","999999999999999999999999999");
  const leaf = cat => {
    switch(cat) {
      case "string": return string("value 🌸");
      case "name": return anonymous();
      case "level": return zero();
      case "expr": return sort();
      case "substring": return raw();
      case "source": return N("source.none");
      case "syntax": return N("syntax.missing");
      case "preresolved": return N("preresolved.namespace",anonymous());
      case "data": return N("data.string",string("literal ⋯"));
      case "metadata": return N("metadata",[[anonymous(),N("data.bool",true)]]);
      default: throw Error("Unknown fixture category "+cat);
    }
  };
  const field = shape => {
    if (Array.isArray(shape)) {
      const item=shape[0];
      return [Array.isArray(item) ? item.map(field) : field(item)];
    }
    if (shape.endsWith("-ref")) return leaf(shape.slice(0,-4));
    if (shape === "string") return "value 🌸";
    if (shape === "bool") return true;
    if (shape === "nat-decimal") return "0";
    if (shape === "int-decimal") return "-900719925474099312345678901";
    if (shape === "binder-info") return "instImplicit";
    throw Error("Fixture shape");
  };
  const make = tag => N(tag,...shapes.get(tag).slice(1).map(field));
  function wrap(n) {
    const cat=n.tag.split(".")[0];
    if(cat === "expr") return n.tag === "expr.bvar" ? N("expr.lam",name("bound"),sort(),n,"default") : n;
    if(cat === "level") return N("expr.sort",n);
    if(cat === "name") return N("expr.const",n,[]);
    if(cat === "string") return N("expr.litStr",n);
    if(cat === "source") n=N("syntax.atom",n,string("atom"));
    else if(cat === "substring") n=N("syntax.ident",N("source.none"),n,name("identifier"),[]);
    else if(cat === "preresolved") n=N("syntax.ident",N("source.none"),raw(),name("identifier"),[n]);
    if(n.tag.startsWith("syntax.")) n=N("data.syntax",n);
    if(n.tag.startsWith("data.")) n=N("metadata",[[name("payload"),n]]);
    return N("expr.mdata",n,sort());
  }
  function encode(spec) {
    const nodes=[],intern=new Map();
    function visit(n) {
      const shape=shapes.get(n.tag);
      if(!shape || n.fields.length!==shape.length-1) throw Error("Bad fixture spec");
      function conv(x,s) {
        if(Array.isArray(s)) return x.map(y=>Array.isArray(s[0])?y.map((z,i)=>conv(z,s[0][i])):conv(y,s[0]));
        return s.endsWith("-ref")?visit(x):x;
      }
      const row=[n.tag,...n.fields.map((x,i)=>conv(x,shape[i+1]))];
      const key=JSON.stringify(row);
      if(intern.has(key)) return intern.get(key);
      const id=nodes.length;nodes.push(row);intern.set(key,id);return id;
    }
    const root=visit(spec);
    return {schema:"lean-expr-dag-v1",root,nodes,roundtrip:true};
  }
  const fixtures=[];
  const add=(label,graph,accept=true) => fixtures.push({label,text:typeof graph==="string"?graph:JSON.stringify(graph),accept});
  for(const row of EXPR_DAG_ROW_SHAPES) add("constructor:"+row[0],encode(wrap(make(row[0]))),!["expr.fvar","expr.mvar","level.mvar"].includes(row[0]));
  const base=encode(sort());
  const mutate=(label,f) => {const g=JSON.parse(JSON.stringify(base));f(g);add(label,g,false);};
  mutate("extra-envelope-field",g=>g.hidden=true);
  mutate("missing-roundtrip",g=>delete g.roundtrip);
  mutate("false-roundtrip",g=>g.roundtrip=false);
  mutate("unknown-constructor",g=>g.nodes[1][0]="expr.unknown");
  mutate("wrong-arity",g=>g.nodes[1].push("hidden"));
  mutate("boolean-reference",g=>g.nodes[1][1]=true);
  mutate("self-reference",g=>g.nodes[1][1]=1);
  mutate("forward-reference",g=>g.nodes[1][1]=2);
  mutate("negative-reference",g=>g.nodes[1][1]=-1);
  mutate("wrong-reference-category",g=>g.nodes[0]=["name.anonymous"]);
  mutate("unreachable-node",g=>g.nodes.push(["string","hidden"]));
  mutate("duplicate-exact-row",g=>g.nodes.push(["level.zero"]));
  mutate("non-expression-root",g=>g.root=0);
  mutate("root-out-of-range",g=>g.root=2);
  mutate("root-string",g=>g.root="1");
  mutate("root-null",g=>g.root=null);
  add("duplicate-object-key",'{"schema":"lean-expr-dag-v1","root":1,"root":0,"nodes":[["level.zero"],["expr.sort",0]],"roundtrip":true}',false);
  add("noncanonical-float-index",JSON.stringify(base).replace('"root":1','"root":1.0'),false);
  add("noncanonical-exponent-index",JSON.stringify(base).replace('"root":1','"root":1e0'),false);
  add("negative-zero-index",JSON.stringify(base).replace('"expr.sort",0','"expr.sort",-0'),false);
  add("trailing-json",JSON.stringify(base)+" true",false);
  add("unbound-variable",encode(N("expr.bvar","0")),false);
  add("sorry-axiom",encode(N("expr.const",name("sorryAx"),[])),false);
  add("similar-valid-constant",encode(N("expr.const",name("other.sorryAx"),[])),true);
  add("large-natural-literal",encode(N("expr.litNat","900719925474099312345678901234567890")),true);
  add("large-numeric-name",encode(N("expr.const",N("name.num",anonymous(),"900719925474099312345678901"),[])),true);
  add("leading-zero-natural",encode(N("expr.litNat","01")),false);
  add("negative-natural",encode(N("expr.litNat","-1")),false);
  add("negative-zero-integer",encode(wrap(N("data.int","-0"))),false);
  add("literal-ellipsis",encode(N("expr.litStr",string("literal ⋯ remains data"))),true);
  add("lone-surrogate",encode(N("expr.litStr",string("\ud800"))),false);
  add("valid-astral-scalar",encode(N("expr.litStr",string("🌸"))),true);
  const pair=[name("duplicate-key"),N("data.int","-7")];
  add("ordered-duplicate-metadata",encode(N("expr.mdata",N("metadata",[pair,pair]),sort())),true);
  for(const bi of ["default","implicit","strictImplicit","instImplicit"]) add("binder:"+bi,encode(N("expr.lam",name("x"),sort(),N("expr.bvar","0"),bi)),true);
  add("invalid-binder",encode(N("expr.lam",name("x"),sort(),N("expr.bvar","0"),"omitted")),false);
  for(const b of [false,true]) add("let-nondep:"+b,encode(N("expr.letE",name("x"),sort(),sort(),N("expr.bvar","0"),b)),true);
  for(const p of ["10","11"]) add("metadata-source-position:"+p,encode(wrap(N("source.synthetic",p,"12",true))),true);
  for(const n of ["x","y"]) add("binder-name:"+n,encode(N("expr.lam",name(n),sort(),N("expr.bvar","0"),"default")),true);
  const noncanonical={schema:"lean-expr-dag-v1",root:4,nodes:[["level.zero"],["expr.sort",0],["string","right"],["expr.litStr",2],["expr.app",3,1]],roundtrip:true};
  add("noncanonical-dfs-order",noncanonical,false);
  const shared=encode(N("expr.litNat","0"));
  for(let i=0;i<10000;i++) {shared.nodes.push(["expr.app",shared.root,shared.root]);shared.root++;}
  add("ten-thousand-shared-levels",shared,true);
  return fixtures;
}
function testExprDagValidator() {
  const fixtures=buildExprDagFixtures(), results=[];
  for(const f of fixtures) {
    let accepted=false, reason=null;
    try {validateExprDag(f.text);accepted=true;} catch(e) {reason=e.message;}
    results.push({label:f.label,expected:f.accept,accepted,passed:accepted===f.accept,reason});
  }
  const f=fixtures.find(x=>x.label==="constructor:expr.sort");
  let budgetRejected=false;try{validateExprDag(f.text,{maxWork:2});}catch{budgetRejected=true;}
  results.push({label:"budget-not-raised",expected:false,accepted:!budgetRejected,passed:budgetRejected});
  const get=label=>validateExprDag(fixtures.find(x=>x.label===label).text).canonical;
  for(const [a,b] of [["binder-name:x","binder-name:y"],["metadata-source-position:10","metadata-source-position:11"],["let-nondep:false","let-nondep:true"]]) {
    results.push({label:"distinct:"+a+"/"+b,passed:get(a)!==get(b)});
  }
  return {fixtures,results,passed:results.filter(x=>x.passed).length,total:results.length};
}
