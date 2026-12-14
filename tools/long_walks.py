"""Lossless read streams for the two extreme diagonal periods in the length-15 sheet."""
from hashlib import sha256
import json
import csv
from pathlib import Path
import subprocess

from verify_extensions import ROOT
from shape_geometry import MIRROR

DATA = ROOT/"data/fifteen"
TOOLS = ROOT/"tools"


def profiles():
    result = {}
    with (DATA/"crossings.csv").open() as f:
        for r in csv.DictReader(f):
            track = result.setdefault(r["rule"],[int(r["lower"]),[]])
            assert int(r["gap"])==len(track[1])+1 and int(r["lower"])==track[0]+len(track[1])
            track[1].append(int(r["crossings"]))
    return result


def compile_long(tmp):
    for compiler,std,source,binary in [
        ("c++","c++17","large_replay.cpp","giant"),
        ("cc","c11","large_forward.c","independent"),
        ("c++","c++17","long_geometry.cpp","geometry")]:
        subprocess.run([compiler,"-O3","-std="+std,TOOLS/source,"-o",tmp/binary],check=True)


def long_entry(a,folder,tmp,fresh):
    w,p = a["rule"],a["period"]
    assert (w,p) in (("LLRLRRLRRRLLLLL",34911892),("LLRLRRLLRLLLLLL",790488))
    info, = [z for z in json.loads((DATA/"long.json").read_text()) if z["rule"]==w]
    for k,v in a.items():
        assert str(info[k])==str(v)
    header = (folder/"meta.txt").read_text().split()
    assert header[0]==w and len(header)==15
    assert list(map(int,header[1:8]))==[a[k] for k in ("period","dx","dy","path","pose","full","certified_from")]
    assert int(a["phase"])==(a["certified_from"]-a["full"])%p
    assert int(header[-1])==-int(a["winding"])
    numbered = (folder/"mirror.txt").read_text().split()
    assert numbered[0]==a["numbered_word"]==w.translate(MIRROR)
    for j in range(1,15):
        value = int(header[j])
        if j in (2,8,11,14):
            value = -value
        if j in (10,13):
            value = -value%4
        assert int(numbered[j])==value
    raw = (folder/"reads.bin").read_bytes()
    assert len(raw)==a["full"]-a["path"]+1+p and max(raw)<len(w)
    assert sha256(raw).hexdigest()==a["window_sha256"]
    assert sha256(raw[-p:]).hexdigest()==a["trace_sha256"]
    for suffix,key in [(".png","overview"),("-detail.png","detail")]:
        assert sha256((DATA/(w+suffix)).read_bytes()).hexdigest()==info[key+"_sha256"]
    lower,counts = profiles()[w]
    assert sum(counts)==p and min(counts)>0 and all(v%2==0 for v in counts)
    assert len(counts)==(724 if p==34911892 else 172)
    if fresh:
        if not (tmp/"giant").exists():
            compile_long(tmp)
        for key,word in [("meta.txt",w),("mirror.txt",numbered[0])]:
            result = subprocess.check_output([tmp/"giant",word,str(p),tmp])
            assert result==(folder/key).read_bytes()
            assert (tmp/"reads.bin").read_bytes()==raw
        lines = subprocess.check_output([tmp/"independent",folder/"meta.txt",folder/"reads.bin"],
                                        text=True).splitlines()
        assert lines[1:]==[f"{lower+i},{count}" for i,count in enumerate(counts)]
        dims = list(map(int,subprocess.check_output([tmp/"geometry",folder]).split()))
        assert dims==info["size"] and dims[-1]==a["edges_per_repeat"]
        for name,key in [("raster.bin","raster_sha256"),("geometry.json","shape_id"),
                         ("canonical.txt","traversal_id")]:
            assert sha256((folder/name).read_bytes()).hexdigest()==info[key]
    return {"length":p,"image":"data/fifteen/"+w}
