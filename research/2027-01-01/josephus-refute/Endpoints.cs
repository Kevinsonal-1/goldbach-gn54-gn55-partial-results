using System;
public static class Endpoints {
  public static void Emit(int k) {
    int m=k*k*k;
    var a=new int[m+1];
    var b=new int[m+1];
    Array.Fill(b,1);
    for(int size=3; size<=m; size++){
      for(int c=1;c<=m;c++){
        a[c]=(a[c]+c)%size;
        b[c]=(b[c]+c)%size;
      }
    }
    for(int c=1;c<=m;c++)Console.WriteLine("{0} {1} {2}",c,a[c],b[c]);
  }
}
