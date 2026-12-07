from pathlib import Path
import concurrent.futures, json, os, re, subprocess
t=Path(__file__).parent; p=t/'proof-source'; source=(p/'lake-manifest.json').read_bytes()
dest=p/'.lake/packages'; dest.mkdir(parents=True,exist_ok=True)
pins=json.loads(source)['packages']; assert len(pins)==10
def perform(x):
 name,url,rev=x['name'],x['url'],x['rev']
 assert re.fullmatch(r'[A-Za-z0-9._-]+',name) and re.fullmatch(r'https://github\.com/[A-Za-z0-9._-]+/[A-Za-z0-9._-]+',url) and re.fullmatch(r'[a-f0-9]{40}',rev)
 d=dest/name
 if not d.exists():
  d.mkdir()
  subprocess.run(['git','-C',str(d),'init','--quiet'],check=True)
  subprocess.run(['git','-C',str(d),'remote','add','origin',url],check=True)
 else:
  assert subprocess.check_output(['git','-C',str(d),'remote','get-url','origin'],text=True).strip()==url
 try:
  h=subprocess.check_output(['git','-C',str(d),'rev-parse','--verify','HEAD'],text=True,stderr=subprocess.DEVNULL).strip()
 except subprocess.CalledProcessError:
  h=None
 if h!=rev:
  subprocess.run(['git','-C',str(d),'fetch','--quiet','--no-tags','--depth=1','origin',rev],check=True,timeout=420)
  subprocess.run(['git','-C',str(d),'checkout','--quiet','--detach',rev],check=True)
 assert subprocess.check_output(['git','-C',str(d),'rev-parse','--verify','HEAD'],text=True).strip()==rev
 assert not subprocess.check_output(['git','-C',str(d),'status','--porcelain','--untracked-files=no'],text=True)
 print(f'Pinned {name} {rev}',flush=True)
os.environ['GIT_TERMINAL_PROMPT']='0'
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex: list(ex.map(perform,pins))
for n in ('TauCeti','mathlib'):
 s=dest/n/'.lake/packages'
 s.parent.mkdir(exist_ok=True)
 if not s.exists():s.symlink_to(dest,target_is_directory=True)
 else:assert s.is_symlink() and s.resolve()==dest
assert (p/'lake-manifest.json').read_bytes()==source
