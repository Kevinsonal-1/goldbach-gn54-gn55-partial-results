"""Check the archive offline, or run via lake env from the pinned lean/ directory."""
import argparse, hashlib, json, os, re, subprocess, sys, tempfile
from pathlib import Path
from collections import Counter

root=Path(__file__).resolve().parent
modules=json.loads((root/'modules.json').read_text(encoding='utf8'))
ant=json.loads((root/'ant.json').read_text(encoding='utf8'))
allowed={'propext','Classical.choice','Quot.sound'}

def check(ok, name):
    if not ok:
        raise ValueError(name)

def lf(path):
    return path.read_bytes().replace(b'\r\n',b'\n')

def digest(data):
    return hashlib.sha256(data).hexdigest()

def imports(data):
    return re.findall(r'^(?:public )?import\s+([\w.]+)',data.decode('utf-8-sig'),re.M)

def basename(key):
    return key.split('/')[-1]

def verify():
    closures={}
    for k,o in modules.items():
        data=lf(root/o['file'])
        check(digest(data)==o['digest'],k)
        check(imports(data)==list(map(basename,o['dependencies'])),k+' imports')
        ancestors={k}
        for n in o['dependencies']:
            if n in ant or n=='Mathlib':
                ancestors.add(n)
            else:
                ancestors.update(closures[n])
        check(len(set(map(basename,ancestors)))==len(ancestors),k+' path collision')
        closures[k]=ancestors
        count=len(re.findall(rb'(?m)^\s*#print axioms\s',data))
        check(count==len(o['queries'])+len(o['pure']),k+' queries')
        for decl, row in o['queries']:
            check({a.strip() for a in row.split(',')}<=allowed,decl)
    return closures

def external(p):
    seen={}
    for n,o in ant.items():
        f=p/(n.replace('.','/')+'.lean')
        data=lf(f)
        check(digest(data)==o['original'],f)
        lines=data.decode().splitlines(keepends=True)
        for i,text in o['edits']:
            lines[i]=text
        source=(o['notice']+''.join(lines)).encode()
        check(digest(source)==o['adapted'],n)
        for dep in imports(source):
            check(dep in seen or dep.startswith('Mathlib'),(n,dep))
        seen[n]=source
    return seen

def build(where, name, data, roots, args, key=None):
    f=where/(name.replace('.','/')+'.lean')
    f.parent.mkdir(exist_ok=True,parents=True)
    f.write_bytes(data)
    env=os.environ.copy()
    env['LEAN_PATH']=os.pathsep.join([str(s) for s in roots]+[env.get('LEAN_PATH','')])
    cmd=['lean','-j1','-DwarningAsError=true','--root='+str(where)]
    if not (key or '').startswith('josephus/'):
        cmd+=['-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxHeartbeats=4000000']
    cmd+=['-o',str(f.with_suffix('.olean')),str(f)]
    if args.gate:
        cmd=[sys.executable,'-B',args.gate]+cmd
    result=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    check(result.returncode==0,result.stdout)
    if key:
        ax=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",result.stdout)
        nil=re.findall(r"'([^']+)' does not depend on any axioms",result.stdout)
        want=modules[key]
        def counts(rows):
            return Counter((n,tuple(sorted(x.strip() for x in r.split(',')))) for n,r in rows)
        check(counts(ax)==counts(want['queries']) and Counter(nil)==Counter(want['pure']),key+'\n'+result.stdout)
    print('OK',key or name,flush=True)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--run',choices=['all','gn53','josephus','robust','sparse'])
    parser.add_argument('--upstream',type=Path,help='goldbach-proofs/lean directory')
    parser.add_argument('--gate',help='optional Python compile wrapper')
    args=parser.parse_args()
    closures=verify()
    print('Archive:',len(modules),'sources,',sum(len(o['queries'])+len(o['pure']) for o in modules.values()),'queries')
    selected={'sparse':['auditRank/AverageDegree','auditRank/BridgeWords'],'robust':['auditFamily/GroupsJoint']}
    if args.run in selected:
        todo=set().union(*(closures[k] for k in selected[args.run]))
    else:
        todo=set().union(*(v for k,v in closures.items() if args.run=='all' or
                           args.run==('josephus' if k.startswith('josephus/') else 'gn53')))
    deps={}
    if args.upstream or todo.intersection(ant):
        deps=external((args.upstream or Path.cwd())/'Migrated/lixiang90/AnalyticNumberTheory-Lean')
        print('Upstream source hashes checked:',len(deps))
    if not args.run:
        return
    with tempfile.TemporaryDirectory() as folder:
        t=Path(folder)
        base,alt,lib=t/'base',t/'alternate',t/'ant'
        for s in [base,alt,lib]:s.mkdir()
        if todo.intersection(ant):
            for n,data in deps.items():
                build(lib,n,data,[lib],args)
        for k,o in modules.items():
            if k not in todo:continue
            roots=[alt,base,lib] if 'auditFamily/Grid' in closures[k] else [base,lib]
            build(roots[0],basename(k),lf(root/o['file']),roots,args,k)

if __name__=='__main__':
    main()
