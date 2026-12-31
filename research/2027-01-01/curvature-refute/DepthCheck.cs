using System;
using System.IO;
using System.Linq;
using System.Collections.Generic;
public sealed class Lanes{
 public int K,n,M,e,limit;
 public int[] ids,points,roots,first;
 public ushort[] arcs;
 public Lanes(int k,int target,int residue,bool[] comp){
    K=k;n=target;e=residue;M=1<<(k-1);limit=(M-1-e)/6;
    var sx=new List<int>();
    ids=new int[limit+1];Array.Fill(ids,-1);
    for(int j=0;j<=limit;j++){
       int x=6*j+e;
       if(x<5||comp[x]||comp[n-x])continue;
       ids[j]=sx.Count;sx.Add(j);
    }
    points=sx.ToArray();
    roots=Enumerable.Range(2,k*k-1).Where(r=>!comp[r]).ToArray();
    first=new int[limit+2];
    foreach(int z in points)foreach(int r in roots)if(z>=r)first[z-r+1]++;
    for(int j=1;j<first.Length;j++)first[j]+=first[j-1];
    arcs=new ushort[first[limit+1]];
    var ptr=(int[])first.Clone();
    foreach(int z in points)foreach(int r in roots)if(z>=r)arcs[ptr[z-r]++]=(ushort)r;
 }
 public int actual(int x){return e+6*x;}
}
public static class SparseInput{
 public static bool[] Sieve(int m){
  var c=new bool[m+1];c[0]=c[1]=true;
  for(int p=2;p*p<=m;p++)if(!c[p])for(int i=p*p;i<=m;i+=p)c[i]=true;
  return c;
 }
}
// Adapted from the project Lanes, SparseInput and Joint programs.
// Retain exact depths in two arrays and compare both critical sets.
public static class DepthCheck{
 const int K=25,N=60119912,D=(1<<K)/(6*K),cap=177;
 public static HashSet<int> Run(string dir,HashSet<int> banned,int length){
    bool[] comp=SparseInput.Sieve(N);
    foreach(int x in banned) comp[x]=true;
    var m=new Lanes(K,N,1,comp);
    int[] P=m.points,id=m.ids,first=m.first;
    ushort[] roots=m.arcs;
    int n=P.Length;
    int[] start=new int[n],offset=new int[n];
    int num=0;
    for(int j=0,i=0;j<n;j++){
       while(P[i]<P[j]-D)i++;
       start[j]=i;offset[j]=num-i;num=checked(num+(j-i));
    }
    Console.WriteLine("k={0} n={1} S={2} maxGap={3} points={4}",K,N,num,D*6,n);
    ushort[] buf=new ushort[num],back=new ushort[num];
    long edges=0;
    for(int j=0;j<n;j++){
       int y=P[j],row=offset[j];
       for(int i=start[j];i<j;i++){
           int x=P[i],d=y-x,c=x-d,a=0;
           if(c>=0){
              for(int z=first[c];z<first[c+1];z++){
                 int r=roots[z];if(r>=d)break;
                 int src=offset[i]+id[c+r];
                 int v=buf[src]+1;if(a<v)a=v;
                 edges++;
              }
           }else if(c>=-K*K){
              foreach(int r in m.roots){
                 if(r>=d)break;if(c+r<0||id[c+r]<0)continue;
                 int v=buf[offset[i]+id[c+r]]+1;if(a<v)a=v;
                 edges++;
              }
           }
           buf[row+i]=checked((ushort)a);
       }
       if(j%20000==0)Console.WriteLine("forward={0} edges={1}",j,edges);
    }

    var hist=new long[cap+1,cap+1];
    long reverse=0;
    var used=new HashSet<int>();
    var states=new HashSet<(int,int,int)>();
    foreach(string line in File.ReadLines(Path.Combine(dir,(length==354?"":"Residual")+"Critical.txt"))){
       var v=line.Split(' ');
       if(!states.Add((int.Parse(v[0]),int.Parse(v[1]),int.Parse(v[2]))))throw new Exception("duplicate state");
    }
    for(int j=n-1;j>=0;j--){
       int y=P[j],row=offset[j];
       for(int i=start[j];i<j;i++){
           int x=P[i],d=y-x,c=x-d,a=buf[row+i],b=back[row+i];
           hist[Math.Min(a,cap),Math.Min(b,cap)]++;
           if(a+b+2>length)throw new Exception("longer path");
           if(a+b+2==length){
              if(!states.Remove((a+2,m.actual(x),m.actual(y))))throw new Exception("missing state");
              used.Add(m.actual(x));used.Add(m.actual(y));
           }
           ushort rnew=checked((ushort)(b+1));
           if(c>=0){
              for(int z=first[c];z<first[c+1];z++){
                 int r=roots[z];if(r>=d)break;
                 int src=offset[i]+id[c+r];
                 if(back[src]<rnew)back[src]=rnew;
                 reverse++;
              }
           }else if(c>=-K*K){
              foreach(int r in m.roots){
                 if(r>=d)break;if(c+r<0||id[c+r]<0)continue;
                 int src=offset[i]+id[c+r];
                 if(back[src]<rnew)back[src]=rnew;
                 reverse++;
              }
           }
       }
       if(j%20000==0)Console.WriteLine("backward={0} edges={1}",j,reverse);
    }
    if(reverse!=edges)throw new Exception();

    if(states.Count!=0)throw new Exception("extra state");
    if(length==354){
        foreach(string line in File.ReadLines(Path.Combine(dir,"Histogram.txt"))){
            var v=line.Split(' '); int l=int.Parse(v[0]), r=int.Parse(v[1]);
            hist[l,r]-=long.Parse(v[2]);
        }
        foreach(long v in hist)if(v!=0)throw new Exception("histogram");
        if(used.Count!=1171)throw new Exception("support");
    }
    Console.WriteLine("length={0} edges={1} support={2} OK",length,edges,used.Count);
    return used;
 }
 public static void Check(string dir){
    var ban=Run(dir,new HashSet<int>(),354);
    GC.Collect();
    Run(dir,ban,339);
 }
}
