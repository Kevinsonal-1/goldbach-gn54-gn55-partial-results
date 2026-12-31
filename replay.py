"""Run under lake env in the pinned goldbach-proofs/lean directory."""
import hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
base = Path(__file__).resolve().parent
groups = {
    "tensor": "Round5 Optimal Wheel Sift ForcedPair Stripe",
    "chord": "Chord Concentration Mirror Collision Residue3 Signed Shift Star Jump Isolation Rough Anchor",
}
community = {
    "Conjectures/Goldbach/ChenProgressionsNThirtieth/Core": "fd814705a8664b315f3b8cd79f667aac3358ce9500571649a9bdd8867ba2cd3c",
    "Conjectures/Goldbach/VaughanHighExactSplit": "61b740a0e966ccb5bf6f01faa76b14ce748a441bfeebfb4ea2eefad609020657",
}
def sha(data):
    return hashlib.sha256(data.replace(b"\r\n",b"\n")).hexdigest()
def require(test, reason):
    if not test:
        raise RuntimeError(reason)
def run():
    require(__debug__, "Do not use python -O")
    ver = subprocess.check_output(["lean","--version"],text=True).strip()
    require("version 4.36.0," in ver, ver)
    print(ver, flush=True)
    manifest=json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))
    rev=next(p["rev"] for p in manifest["packages"] if p["name"]=="mathlib")
    require(rev=="fc4f59e577feb1a4956671bc04ac18aaaf8cd842",rev)
    print("Mathlib",rev,flush=True)
    for script in ["verify_batch6.py","verify_row6.py"]:
        subprocess.run([sys.executable,"-B",script],cwd=base/"tensor",check=True)
    with tempfile.TemporaryDirectory() as tmp:
        root=Path(tmp)
        env=dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=str(root)+os.pathsep+os.environ["LEAN_PATH"])
        files=[]
        for group,names in groups.items():
            for name in names.split():
                files.append((group+"/"+name,base/group/(name+".lean"),name))
        for name,digest in reversed(list(community.items())):
            path=Path(name+".lean")
            require(sha(path.read_bytes())==digest, "Unexpected dependency "+name)
            files.insert(0,(name,path,name))
        total=0
        for key,source,name in files:
            dst=root/(name+".lean")
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,dst)
            args=["lean","-j1","-DwarningAsError=true","--root="+tmp,"-o",str(dst.with_suffix(".olean")),str(dst)]
            proc=subprocess.run(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
            require(proc.returncode==0,proc.stdout)
            audits=re.findall(r"depends on axioms: \[([^\]]*)\]",proc.stdout)
            for deps in audits:
                require(set(deps.split(", ")) <= {"propext","Classical.choice","Quot.sound"},deps)
            if name not in community:
                count=len(re.findall(r"(?m)^#print axioms ",dst.read_text(encoding="utf8")))
                require(count>0 and len(audits)==count,key+"\n"+proc.stdout)
                total+=count
            print(key,sha(dst.read_bytes()),len(audits),"OK",flush=True)
        print("Local #print axioms checks:",total)
if __name__=="__main__":
    run()
