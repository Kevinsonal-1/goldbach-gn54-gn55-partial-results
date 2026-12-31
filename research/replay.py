"""Run with lake env python -B -u /path/to/research/replay.py. No network or downloads."""
from pathlib import Path
import argparse, hashlib, json, os, re, subprocess, tempfile
from contextlib import nullcontext
root = Path(__file__).resolve().parent
groups = {
    "knapsack": "Base8 Narrow8 Short8 Transfer8 Cross8 Eighth Fifth Sixth Seventh Family Log",
    "josephus": "MassPartial",
    "josephus-refute": "RefuteCover All47 Twin GapIdentity ForcedCover",
    "curvature": "BaseCase Rank Block Same Mix Bulk GoodShift",
    "curvature-refute": "Cut Guard Boxes DeadPrefix"
}
def require(ok, message):
    if not ok:
        raise RuntimeError(message)
def main():
    a=argparse.ArgumentParser()
    a.add_argument("--group",choices=groups,action="append")
    a.add_argument("--gate",help="optional local wrapper before each lean command")
    args=a.parse_args()
    ver=subprocess.check_output(["lean","--version"],text=True).strip()
    require("version 4.36.0," in ver,ver)
    rev=next(t["rev"] for t in json.loads(Path("lake-manifest.json").read_text(encoding="utf8"))["packages"] if t["name"]=="mathlib")
    require(rev=="fc4f59e577feb1a4956671bc04ac18aaaf8cd842",rev)
    print(ver.strip()+"\nMathlib",rev,flush=True)
    total=0
    for group,names in groups.items():
        if args.group and group not in args.group:
            continue
        subtotal=0
        with tempfile.TemporaryDirectory() as d:
            env=dict(os.environ,LEAN_NUM_THREADS="1",LEAN_PATH=d+os.pathsep+os.environ["LEAN_PATH"])
            for name in names.split():
                f=Path(d)/(name+".lean")
                data=(root/group/f.name).read_bytes().replace(b"\r\n",b"\n")
                f.write_bytes(data)
                cmd=["lean","-j1","-DwarningAsError=true","--root="+d,"-o",str(f.with_suffix(".olean")),str(f)]
                if args.gate:
                    import sys
                    cmd=[sys.executable,"-B",args.gate]+cmd
                r=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
                require(r.returncode==0,r.stdout)
                pure=len(re.findall(r"does not depend on any axioms",r.stdout))
                audits=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",r.stdout)
                for deps in audits:
                    require({x.strip() for x in deps.split(",")}<={"propext","Classical.choice","Quot.sound"},deps)
                n=len(re.findall(r"(?m)^\s*#print axioms ",data.decode("utf8")))
                require(n==len(audits)+pure and (n or name=="Base8"),name+"\n"+r.stdout)
                print(group+"/"+f.name,hashlib.sha256(data).hexdigest(),n,"OK",flush=True)
                print(r.stdout.strip(),flush=True)
                subtotal+=n
        print("Group",group,subtotal,flush=True)
        total+=subtotal
    print("Checked #print axioms:",total,flush=True)
if __name__=="__main__":
    main()
