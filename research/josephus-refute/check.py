"""Windows x64. Use python -B check.py PATH_TO_LEAN_TOOLCHAIN [--full]."""
import os, re, subprocess, sys, tempfile
from pathlib import Path
if not __debug__:
    raise RuntimeError("Disable Python optimization first")
here=Path(__file__).resolve().parent
tool=Path(sys.argv[1]).resolve()
full="--full" in sys.argv
with tempfile.TemporaryDirectory(dir=here) as tmp:
    d=Path(tmp)
    os.environ.update(TMP=tmp,TEMP=tmp,TMPDIR=tmp)
    def run(name,*args,**kw):
        return subprocess.run([str(d/(name+".exe")),*map(str,args)],cwd=d,check=True,**kw)
    for name in ("scan","fast","independent","twinsteps"):
        subprocess.run([str(tool/"bin/clang.exe"),"--sysroot="+str(tool),"-fuse-ld=lld","-O3","-march=haswell",
                        str(here/(name+".c")),"-o",str(d/(name+".exe"))],cwd=d,check=True)
    mins={}
    for path in ("scan","fast","high"):
        for line in (here/(path+".txt")).read_text().splitlines():
            if not line.startswith("k="):
                continue
            v={key:int(val) for key,val in re.findall(r"(\w+)=(\d+)",line)}
            k=v["k"]
            if v["through"]==2**(k+1)-2:
                assert v["start"]==2**k
                if path=="scan":
                    mins[k]=(v["Wmin"],v["n"])
                else:
                    assert v["lower"]==k//3
    mins.update({19:(35,810332),20:(34,1767158),21:(37,2360992),22:(36,7970954)})
    assert set(mins)==set(range(18,31))
    out=run("scan",*range(18,31 if full else 25),capture_output=True,text=True).stdout
    for k in range(18,31 if full else 25):
        key="k=%d start=%d through=%d Wmin=%d n=%d "%(k,2**k,2**(k+1)-2,*mins[k])
        assert key in out,key
        print(key.strip())
    run("fast",*(range(31,34) if full else [18]))
    for k,(w,n) in sorted(mins.items()):
        out=run("independent",n,capture_output=True,text=True).stdout
        assert "W=%d threshold=%d\n"%(w,k//3) in out
        print("independent",k,n,w)
    with (d/"twinsteps.txt").open("wb") as f:
        run("twinsteps",70368752988420,stdout=f)
    subprocess.run([sys.executable,"-B",str(here/"twincheck.py")],cwd=d,check=True)
    assert (d/"twincert.tsv").read_text()==(here/"twincert.tsv").read_text()
    print("OK", "full" if full else "selected runs")
