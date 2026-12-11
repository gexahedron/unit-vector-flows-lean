#!/usr/bin/env python3
"""Bounded verification of immutable original dependency receipts.

The receiver emits one complete cohort module per line. This verifier streams
those records, limits metadata sizes, hashes file contents in chunks, and keeps
large lookup tables in SQLite. It neither installs artifacts nor changes the
meaning of historical warningAsError=false receipts.
"""
import argparse,collections,hashlib,json,sqlite3,time
from pathlib import Path
BASE=Path('/home/agent/jain-d032');REPO=BASE/'repo';PACKAGES=Path('/workspace/scratch/c70ead4e90cf/jain-paper-gap/.lake/packages');TOOLCHAIN=Path('/workspace/library-files/jain-0b33-runtime-wwot0pf9/toolchain');EXPECTED_COMPILER='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00';EXTERNAL=Path('/workspace/library-files/jain-d032-local/external-cache/qualified-external-recovery.json');EXPECTED_EXTERNAL='7ba1ff82a722ba8536d17081cc99a644a9072f30bdc671621e52463408ec31a9';CURRENT=BASE/'build/1796832808791326150';SUFFIXES=['.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig'];MAX_METADATA=4*1024*1024

def digest(path):
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
 return h.hexdigest()

def small_json(path):
 p=Path(path);assert p.stat().st_size<=MAX_METADATA,('oversized individual metadata record',str(p))
 with p.open() as f:return json.load(f)

def small_top_field(path,key):
 marker='  '+json.dumps(key)+': ';lines=[];size=0;found=False
 with Path(path).open() as f:
  for line in f:
   assert len(line)<=MAX_METADATA,('oversized metadata line',str(path))
   if not found:
    if not line.startswith(marker):continue
    found=True
   lines.append(line);size+=len(line);assert size<=MAX_METADATA,('oversized requested metadata field',key)
   start=lines[0][len(marker):].strip()
   if len(lines)==1 and not start.startswith(('{','[')):break
   if len(lines)>1 and line.rstrip() in ['  },','  }','  ],','  ]']:break
 assert found,('missing field',key,str(path))
 return json.loads('{'+''.join(lines).strip().rstrip(',')+'}')[key]

def cohort_header(path):
 lines=[];size=0
 with Path(path).open() as f:
  for line in f:
   if line.rstrip()=='  "modules": {':
    return json.loads(''.join(lines)+'  "modules": {}\n}')
   size+=len(line);assert size<=1024*1024,'oversized cohort header';lines.append(line)
 raise ValueError('missing modules marker')

def cohort_records(path):
 entered=False;closed=False
 with Path(path).open() as f:
  for line in f:
   assert len(line)<=MAX_METADATA,'oversized individual cohort module line'
   if not entered:
    if line.rstrip()=='  "modules": {':entered=True
    continue
   if not line.strip():continue
   if line.rstrip()=='  }':closed=True;break
   assert line.startswith('    "JainFirst.'),('unexpected cohort row',line[:120])
   row=json.loads('{'+line.strip().removesuffix(',')+'}');assert len(row)==1
   yield next(iter(row.items()))
  assert entered and closed,'incomplete cohort module object'
  assert ''.join(f).strip()=='}','unexpected cohort suffix'

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--index',required=True,type=Path);ap.add_argument('--expected-index-sha256',required=True);ap.add_argument('--output',required=True,type=Path);a=ap.parse_args()
 assert digest(a.index)==a.expected_index_sha256,'cohort index authenticity mismatch'
 assert digest(EXTERNAL)==EXPECTED_EXTERNAL,'external qualification authenticity mismatch'
 header=cohort_header(a.index);assert digest(Path(header['transport_report']))==header['transport_report_sha256'];assert digest(Path(header['inventory_path']))==header['inventory_sha256'];assert digest(TOOLCHAIN/'bin/lean')==EXPECTED_COMPILER
 external_records=small_top_field(EXTERNAL,'records');assert small_top_field(EXTERNAL,'qualified') is True
 views={p:Path(d) for p,d in small_top_field(CURRENT/'qualification.json','external_package_views').items()}
 a.output.parent.mkdir(parents=True,exist_ok=True);dbpath=a.output.with_suffix('.sqlite3');assert not dbpath.exists(),'use a new immutable qualification output name'
 db=sqlite3.connect(dbpath);db.execute('PRAGMA cache_size=-2048');db.execute('PRAGMA temp_store=FILE');db.execute('PRAGMA mmap_size=0');db.executescript('''
 CREATE TABLE outputs(module TEXT,suffix TEXT,path TEXT,sha TEXT,bytes INTEGER,PRIMARY KEY(module,suffix));
 CREATE TABLE hashes(path TEXT PRIMARY KEY,stamp TEXT,sha TEXT);
 CREATE TABLE actual_inputs(path TEXT PRIMARY KEY,sha TEXT);
 CREATE TABLE logs(module TEXT PRIMARY KEY,path TEXT);
 CREATE TABLE verified(module TEXT PRIMARY KEY,record TEXT);
 CREATE TABLE failures(module TEXT PRIMARY KEY,reason TEXT);
 ''')
 count=0
 for module,entry in cohort_records(a.index):
  assert set(entry['outputs'])==set(SUFFIXES)
  for ext,row in entry['outputs'].items():db.execute('INSERT INTO outputs VALUES(?,?,?,?,?)',(module,ext,row['path'],row['sha256'],row['bytes']))
  count+=1
 assert count==header['module_count'];db.commit()
 for p in a.index.parent.glob('parts/part*/members/build/logs/*.log'):db.execute('INSERT INTO logs VALUES(?,?)',(p.name[:-4],str(p)))
 db.commit()
 def sha(path):
  p=Path(path);st=p.stat();stamp=json.dumps([st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns]);key=str(p);row=db.execute('SELECT stamp,sha FROM hashes WHERE path=?',(key,)).fetchone()
  if row and row[0]==stamp:return row[1]
  h=digest(p);db.execute('INSERT OR REPLACE INTO hashes VALUES(?,?,?)',(key,stamp,h));return h
 def suffix_module(rel):
  ext=next(e for e in sorted(SUFFIXES,key=len,reverse=True) if rel.endswith(e));return ext,rel[:-len(ext)].replace('/','.')
 def map_input(original):
  if '/.lake/packages/' in original:
   rel=original.split('/.lake/packages/',1)[1];pkg,tail=rel.split('/',1)
   if tail.startswith('.lake/build/lib/lean/'):
    leaf=tail[len('.lake/build/lib/lean/'):];ext,m=suffix_module(leaf)
    if m in external_records:return Path(external_records[m]['companions'][ext]['path'])
    return views.get(pkg,PACKAGES/pkg/'.lake/build/lib/lean')/leaf
   return PACKAGES/rel
  if '/.lake/build/lib/lean/' in original:
   rel=original.split('/.lake/build/lib/lean/',1)[1];ext,m=suffix_module(rel);row=db.execute('SELECT path FROM outputs WHERE module=? AND suffix=?',(m,ext)).fetchone()
   return Path(row[0]) if row else CURRENT/'strict'/rel
  if '/lib/lean/' in original:return TOOLCHAIN/'lib/lean'/original.split('/lib/lean/',1)[1]
  if '/JainFirst/' in original:return REPO/('JainFirst/'+original.split('/JainFirst/',1)[1])
  for name in ['lean-toolchain','lakefile.toml','lake-manifest.json']:
   if original.endswith('/'+name):return REPO/name
  raise ValueError(('unmapped original producer input',original))
 warning_counts=collections.Counter();checked_inputs=0;checked_outputs=0
 for i,(module,entry) in enumerate(cohort_records(a.index),1):
  try:
   assert sha(REPO/(module.replace('.','/')+'.lean'))==entry['source_sha256'];assert entry['compiler_sha256']==EXPECTED_COMPILER
   rp=Path(entry['receipt']);assert sha(rp)==entry['receipt_sha256'];rec=small_json(rp)
   assert rec['module']==module and rec['exit_code']==0 and rec['stable'] is True and rec['all_six_artifacts'] is True
   assert rec['source_and_imports_before']==rec['source_and_imports_after']==entry['source_and_imports']
   assert rec['compilerDistribution']['lean_binary_sha256']==EXPECTED_COMPILER
   historical={p.split('/.lake/build/lib/lean/',1)[1]:h for p,h in rec['artifacts'].items()};assert set(historical)=={module.replace('.','/')+e for e in SUFFIXES}
   for ext,row in entry['outputs'].items():
    p=Path(row['path']);assert historical[module.replace('.','/')+ext]==row['sha256']==sha(p) and p.stat().st_size==row['bytes'];checked_outputs+=1
   logrow=db.execute('SELECT path FROM logs WHERE module=?',(module,)).fetchone();assert logrow and sha(Path(logrow[0]))==rec['log_sha256']
   for original,h in entry['source_and_imports'].items():
    p=map_input(original);assert p.is_file() and sha(p)==h,('actual imported byte differs',original,str(p))
    prior=db.execute('SELECT sha FROM actual_inputs WHERE path=?',(str(p),)).fetchone();assert prior is None or prior[0]==h
    db.execute('INSERT OR IGNORE INTO actual_inputs VALUES(?,?)',(str(p),h));checked_inputs+=1
   warning_counts[str(rec['warningAsError']).lower()]+=1
   record={'source_sha256':entry['source_sha256'],'original_receipt_sha256':entry['receipt_sha256'],'original_warningAsError':rec['warningAsError'],'original_ci_execution':rec.get('ciExecution'),'output_suffixes':SUFFIXES,'mapped_import_count':len(entry['source_and_imports'])}
   db.execute('INSERT INTO verified VALUES(?,?)',(module,json.dumps(record,sort_keys=True)))
  except (AssertionError,KeyError,ValueError,OSError) as exc:db.execute('INSERT INTO failures VALUES(?,?)',(module,str(exc)))
  if i%100==0:db.commit();print('checked',i,'of',count,flush=True)
 db.commit();changed=0
 for path,stamp in db.execute('SELECT path,stamp FROM hashes'):
  st=Path(path).stat()
  if json.loads(stamp)!=[st.st_dev,st.st_ino,st.st_size,st.st_mtime_ns,st.st_ctime_ns]:changed+=1
 assert digest(a.index)==a.expected_index_sha256,'cohort index changed during verification'
 verified=db.execute('SELECT COUNT(*) FROM verified').fetchone()[0];failures=db.execute('SELECT COUNT(*) FROM failures').fetchone()[0]
 result={'schema':'d032-streamed-dependency-import-byte-qualification-v1','acceptance':'dependency acceleration only; unchanged historical receipt flags; no global installation or fresh owned-root acceptance','qualified':failures==0 and changed==0 and verified==count,'module_count':verified,'six_part_outputs_checked':checked_outputs,'original_input_bindings_checked':checked_inputs,'unique_actual_input_files':db.execute('SELECT COUNT(*) FROM actual_inputs').fetchone()[0],'original_warningAsError_counts':dict(warning_counts),'failure_count':failures,'files_changed_during_check':changed,'cohort_index_path':str(a.index),'cohort_index_sha256':a.expected_index_sha256,'original_inventory_sha256':header['inventory_sha256'],'transport_report_sha256':header['transport_report_sha256'],'external_qualification_sha256':EXPECTED_EXTERNAL,'compiler_sha256':EXPECTED_COMPILER,'qualifier_sha256':digest(Path(__file__)),'sqlite_diagnostic_path':str(dbpath),'metadata_module_line_limit_bytes':MAX_METADATA,'sqlite_page_cache_kib':2048}
 with a.output.open('w') as f:
  # Compact scalar header; each detailed record stays on one physical line.
  text=json.dumps(result,indent=2,sort_keys=True);f.write(text[:-2]+',\n  "verified_modules": {\n')
  first=True
  for module,row in db.execute('SELECT module,record FROM verified ORDER BY module'):
   if not first:f.write(',\n')
   first=False;f.write('    '+json.dumps(module)+': '+row)
  f.write('\n  },\n  "actual_input_sha256": {\n');first=True
  for path,h in db.execute('SELECT path,sha FROM actual_inputs ORDER BY path'):
   if not first:f.write(',\n')
   first=False;f.write('    '+json.dumps(path)+': '+json.dumps(h))
  f.write('\n  },\n  "failures": {\n');first=True
  for module,reason in db.execute('SELECT module,reason FROM failures ORDER BY module'):
   if not first:f.write(',\n')
   first=False;f.write('    '+json.dumps(module)+': '+json.dumps(reason))
  f.write('\n  }\n}\n')
 db.close();print('FINAL',json.dumps(result,sort_keys=True),flush=True);print('full_result_sha256',digest(a.output),flush=True)
 if not result['qualified']:raise SystemExit(1)
if __name__=='__main__':main()
