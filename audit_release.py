#!/usr/bin/env python3
"""Build/audit the frozen release, optionally sharing only pinned dependencies."""
from pathlib import Path
import argparse, hashlib, json, re, subprocess, shutil, os, tempfile
P=Path(__file__).resolve().parent
p=argparse.ArgumentParser(); p.add_argument('--dependency-cache',type=Path); a=p.parse_args()
H=json.loads((P/'SOURCE_SHA256.json').read_text()); A=json.loads((P/'audit_names.json').read_text()); names=[n for k in sorted(A) for n in A[k]]
F=json.loads((P/'CONFIGURATION_SHA256.json').read_text()); allow={'propext','Classical.choice','Quot.sound'}
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest(); lake=shutil.which('lake') or str(Path.home()/'.elan/bin/lake')
assert len(H)==146 and len(names)==len(set(names))==630 and set(H)==set(A)
assert set(F)=={'lean-toolchain','lakefile.toml','lake-manifest.json'}
aggregate=''.join('import CollatzFormal.'+n+'\n' for n in sorted(H)); audit='import CollatzFormal\n'+''.join('#print axioms '+n+'\n' for n in names)
def verify():
 for n,h in H.items(): assert sha(P/'CollatzFormal'/f'{n}.lean')==h,n
 for f,h in F.items(): assert sha(P/f)==h,f
 assert {f.stem for f in (P/'CollatzFormal').glob('*.lean')}==set(H)
 assert (P/'CollatzFormal.lean').read_text()==aggregate
 assert (P/'Audit.lean').read_text()==audit
manifest=json.loads((P/'lake-manifest.json').read_text()); packages=manifest['packages']; assert manifest['packagesDir']=='.lake/packages'
cache=P/'.lake/packages'
def verify_deps(root):
 out={}
 for pkg in packages:
  assert pkg['type']=='git',pkg
  name=pkg['name']; assert re.fullmatch(r'[A-Za-z0-9_-]+',name)
  d=root/name
  head=subprocess.check_output(['git','-C',str(d),'rev-parse','HEAD'],text=True).strip()
  assert head==pkg['rev'],f'{name}: {head} != {pkg["rev"]}'
  dirty=subprocess.check_output(['git','-C',str(d),'status','--porcelain','--untracked-files=normal'],text=True).strip()
  assert not dirty,f'{name}: dependency working tree not clean: {dirty}'
  out[name]=head
 return out
verify(); result=P/'AUDIT_RESULT.json'; result.unlink(missing_ok=True)
if a.dependency_cache:
 shared=a.dependency_cache.expanduser().resolve(); assert shared.is_dir(),shared
 verify_deps(shared)
 assert not (P/'.lake').is_symlink(),'Refusing shared project build directory'
 cache.parent.mkdir(exist_ok=True)
 if cache.is_symlink(): assert cache.resolve()==shared,'Existing cache link points elsewhere'
 elif cache.exists(): raise RuntimeError('Local dependency cache already exists; rerun without --dependency-cache or choose a fresh stage')
 else: cache.symlink_to(shared,target_is_directory=True)
else:
 assert not cache.is_symlink(),'Existing shared cache: pass the same --dependency-cache explicitly'
 # A clean checkout can obtain pinned dependency artifacts with the normal Lake cache command.
 if not cache.is_dir():
  subprocess.run([lake,'exe','cache','get'],cwd=P,check=True)
pre=verify_deps(cache); verify()
env=os.environ.copy()
for key in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT','ELAN_TOOLCHAIN'): env.pop(key,None)
with (P/'audit_local.log').open('w') as log:
 def run(args):
  print('RUN:', ' '.join(args[:4]),flush=True); subprocess.run(args,cwd=P,stdout=log,stderr=subprocess.STDOUT,check=True,env=env)
 run([lake,'env','lean','--version'])
 # Attempt every new module even if an earlier candidate fails.
 logs=P/'r31_logs'; logs.mkdir(exist_ok=True)
 outcomes={}
 for n in sorted(H):
  if not re.match(r'GeneralG15[5-9]',n): continue
  print('BUILD:', n,flush=True)
  with (logs/(n+'.log')).open('w') as l:
   rc=subprocess.run([lake,'build','CollatzFormal.'+n],cwd=P,stdout=l,stderr=subprocess.STDOUT,env=env).returncode
  outcomes[n]='PASS_BUILD' if rc==0 else 'FAIL_BUILD'
  print(n+': '+outcomes[n],flush=True)
 (logs/'candidate_builds.json').write_text(json.dumps(outcomes,indent=2)+'\n')
 if any(x!='PASS_BUILD' for x in outcomes.values()): raise RuntimeError('R31 candidate compilation failed; see r31_logs')
 run([lake,'build','CollatzFormal'])
 run([lake,'env','lean','Audit.lean'])
s=(P/'audit_local.log').read_text(); found={}
for n,x in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s):found[n]=sorted(y.strip() for y in x.split(',') if y.strip())
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):found[n]=[]
assert all(n in found and set(found[n])<=allow for n in names),'missing or unexpected axioms'
verify(); assert verify_deps(cache)==pre
result.write_text(json.dumps({'status':'PASS','modules':len(H),'named_theorems':len(names),'axioms':{n:found[n] for n in names},'source_ledger_sha256':sha(P/'SOURCE_SHA256.json'),'audit_index_sha256':sha(P/'audit_names.json'),'configuration_sha256':F,'dependency_revisions':pre,'mode':'isolated release project, shared pinned dependency cache' if a.dependency_cache else 'isolated release project, local dependency cache','scope':'Named kernel audits; explicit premises retained; not a Collatz proof.'},indent=2)+'\n');print('PASS 146 sources / 630 named theorem audits')
