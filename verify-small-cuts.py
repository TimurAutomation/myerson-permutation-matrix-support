"""Verify the finite arithmetic certificate in supplement.tex, with no external dependencies."""
from pathlib import Path
import argparse,re,json
def require(c,msg):
 if not c:raise AssertionError(msg)
def verify(source,mutate=False):
 rows=[]
 for line in source.splitlines():
  if not re.match(r'^\d+&\d+&\d+&\d+&\d+&',line):continue
  line=line.strip().removesuffix(r'\\')
  line=line.replace(r'\(0^*\)','0')
  cells=line.split('&')
  if len(cells)==12 and all(x.isdigit() for x in cells):
   rows.append(tuple(map(int,cells)))
 require(len(rows)==13,('table rows',len(rows)))
 if mutate:
  row=list(rows[0]);row[7]+=1;rows[0]=tuple(row)
 exceptions=set()
 for h in range(6,13):
  for r in range(1,14):
   if h+r<12 or (h+r)%3:continue
   for a in range(r+1):
    for b in range(r-a+1):
     if not 0<a+b or a+2*b>h-5 or (2*h+a+2*b)%3!=1:continue
     c=min((h+4-a-2*b)//3,(a+2*(r-a-b)-2)//3)
     sm=max(0,4-c);N=h+r-1
     for q in range(1,min(6,r-a-b)+1):
      if (N-2-a-b-sm if q==1 else 2*N-4-2*(a+b)-2*sm)<4*q:
       exceptions.add((h,r,a,b,q,sm))
 require(exceptions=={row[:5]+(1 if row[:5]==(7,8,2,0,6) else row[5],) for row in rows},'exception set')
 cases=0;aggregates=[]
 for h,r,a,b,q,sm,d,g,A,B,C,E in rows:
  N=h+r-1
  for x in range(q+1):
   for y in range(q-x+1):
    z=q-x-y
    for xx in range(r-q+1):
     for yy in range(r-q-xx+1):
      zz=r-q-xx-yy
      if (h+x+xx+2*(y+yy))%3!=1:continue
      for p in (0,1):
       if p and not yy:continue
       for s in (0,1):
        if s and (sm==0 or p or z+zz not in (2,3)):continue
        cap=2*(z+zz)+2-6 if s else (2 if z+zz==0 else 4)
        k=min(5,x+min(2*y,cap-2*p))
        require(d*k>=g-A*z-B*p-C*s+E*(x-z),('local affine failure',(h,r,a,b,q,sm),x,y,z,xx,yy,zz,p,s))
        cases+=1
  slack=N*g-2*q*A-(a+b)*B-sm*C-4*d*q
  require(slack>=0,('aggregate failure',h,r,a,b,q,slack))
  aggregates.append(slack)
 require(cases==1251,('local coverage',cases))
 return dict(exceptions=len(rows),local_cases=cases,aggregate_slacks=aggregates)
if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument('source',nargs='?',type=Path,default=Path(__file__).with_name('supplement.tex'))
 args=parser.parse_args()
 source=args.source.read_text(encoding='utf-8')
 result=verify(source)
 try:verify(source,mutate=True)
 except AssertionError:result['mutated_affine_constant_rejected']=True
 else:raise AssertionError('mutant accepted')
 print(json.dumps(result,indent=2))
