import json,os,urllib.request as R
U=os.getenv("MAKEFUN_ENV_URL") or exit("MAKEFUN_ENV_URL is not set")
def post(p,b):
 q=R.Request(U+p,data=json.dumps(b).encode())
 try:
  with R.urlopen(q) as s:return json.load(s)
 except Exception:return {"status":"error"}
SB,SW,SK,JB,JW,JK=[[[] for _ in range(32)] for _ in range(6)]
MD=[[-1]*32 for _ in range(32)];NM=[""]*32;SQ={};M=[0]*32;MP=[0]*32;KP=[0]*32
for q in range(32):
 r=q//4;f=(q%4)*2+r%2;NM[q]="abcdefgh"[f]+str(r+1);SQ[NM[q]]=q
 M[q]=(7-r)*4+(f-((7-r)&1))//2;MP[q]=r*7
 for df,dr in ((1,1),(-1,1),(1,-1),(-1,-1)):
  a,b=f+df,r+dr
  if 0<=a<8 and 0<=b<8 and not (a+b)&1:
   t=b*4+(a-(b&1))//2;SK[q].append(t);(SB if dr>0 else SW)[q].append(t)
   a2,b2=f+2*df,r+2*dr
   if 0<=a2<8 and 0<=b2<8 and not (a2+b2)&1:
    l=b2*4+(a2-(b2&1))//2;JK[q].append((t,l));MD[q][l]=t;(JB if dr>0 else JW)[q].append((t,l))
MW=[-MP[M[q]] for q in range(32)];KW=[0]*32
TT={};KL=[0]*13;NB=20000;NN=0
class Cut(Exception):pass
def ev(BM,BK,WM,WK):
 m=p=n=0
 for b,v,t in((BM,100,MP),(BK,175,KP),(WM,-100,MW),(WK,-175,KW)):
  while b:
   l=b&-b;q=l.bit_length()-1;b^=l;m+=v;p+=t[q];n+=1
 return m+m*(24-n)//20+p
def dfs(q,path,BM,BK,WM,WK,sd,out):
 B=[BM,BK,WM,WK];o=2*sd
 isk=(B[o+1]>>q)&1;i=o+isk
 js=JK[q] if isk else (JB[q] if sd==0 else JW[q])
 f=False
 for mid,land in js:
  if (B[2-o]|B[3-o])>>mid&1 and not (B[0]|B[1]|B[2]|B[3])>>land&1:
   f=True;C=B[:]
   C[i]&=~(1<<q)
   if (B[2-o]>>mid)&1:C[2-o]&=~(1<<mid)
   else:C[3-o]&=~(1<<mid)
   C[i]|=1<<land
   if not isk and (land>>2)==7-7*sd:out.append(path+(land,))
   else:dfs(land,path+(land,),C[0],C[1],C[2],C[3],sd,out)
 if not f and len(path)>1:out.append(path)
def gen(BM,BK,WM,WK,sd):
 mm,mk=(BM,BK) if sd==0 else (WM,WK)
 caps=[];b=mm|mk
 while b:
  l=b&-b;q=l.bit_length()-1;b^=l;dfs(q,(q,),BM,BK,WM,WK,sd,caps)
 if caps:return caps,True
 out=[];occ=BM|BK|WM|WK
 for b,tb in((mm,SB if sd==0 else SW),(mk,SK)):
  while b:
   l=b&-b;q=l.bit_length()-1;b^=l
   for t in tb[q]:
    if not occ>>t&1:out.append((q,t))
 return out,False
def apply(BM,BK,WM,WK,sd,path):
 B=[BM,BK,WM,WK];o=2*sd;cap=False;s=path[0]
 isk=(B[o+1]>>s)&1;i=o+isk
 B[i]&=~(1<<s)
 for x,y in zip(path,path[1:]):
  m=MD[x][y]
  if m>=0:
   cap=True
   if (B[2-o]>>m)&1:B[2-o]&=~(1<<m)
   else:B[3-o]&=~(1<<m)
 e=path[-1]
 B[o+(isk or (e>>2)==7-7*sd)]|=1<<e
 return B[0],B[1],B[2],B[3],cap
def search(BM,BK,WM,WK,sd,d,a,b,nc):
 global NN
 NN+=1
 if NN>NB:raise Cut
 if nc>=40:return 0
 key=(BM,BK,WM,WK,sd,nc);e=TT.get(key)
 if e and e[0]>=d and(e[2]==0 or(e[2]==1 and e[1]>=b)or(e[2]==2 and e[1]<=a)):return e[1]
 mv,cap=gen(BM,BK,WM,WK,sd)
 if not mv:return -99999
 if d<=0 and not cap:
  v=ev(BM,BK,WM,WK) if sd==0 else -ev(BM,BK,WM,WK);return v*(40-nc)//40
 mv.sort(key=lambda p:(p!=(e[3] if e else 0),-len(p) if cap else 0,p!=KL[d]))
 best=-10**9;bmv=None;fl=2
 for p in mv:
  nb=apply(BM,BK,WM,WK,sd,p)
  v=-search(nb[0],nb[1],nb[2],nb[3],1-sd,d-1 if d>0 else 0,-b,-a,0 if nb[4] else nc+1)
  if v>best:best=v;bmv=p
  if best>a:a=best;fl=0
  if a>=b:
   fl=1
   if not cap:KL[d]=p
   break
 TT[key]=(d,best,fl,bmv)
 return best
def parse(p):
 s=p.split();t=s[0];B=[0]*4
 for i,c in enumerate(t):
  j="bBwW".find(c)
  if j>=0:B[j]|=1<<i
 return B[0],B[1],B[2],B[3],0 if s[1]=='b' else 1,int(s[2])
def choose(pos,legal):
 global NN
 BM,BK,WM,WK,sd,nc=parse(pos)
 cs=[(m,tuple(SQ[m[i:i+2]] for i in range(0,len(m),2))) for m in legal]
 cs.sort(key=lambda c:-len(c[1]))
 best=cs[0][0];NN=0
 for d in range(1,13):
  try:
   a=-10**9;vs={}
   for m,p in cs:
    nb=apply(BM,BK,WM,WK,sd,p)
    v=-search(nb[0],nb[1],nb[2],nb[3],1-sd,d-1,-10**9,-a,0 if nb[4] else nc+1)
    vs[m]=v
    if v>a:a=v;best=m
   cs.sort(key=lambda c:-vs[c[0]])
  except Cut:break
 return best
while True:
 g=post("/game",{})
 TT.clear();KL[:]=[0]*13
 if g.get("status")=="done":break
 if g.get("status")=="error":exit()
 while g.get("status")=="your_move":
  try:mv=choose(g["position"],g["legal_moves"])
  except Exception:mv=g["legal_moves"][0]
  h=post("/move",{"game":g["game"],"move":mv})
  if h.get("status")=="error" or "error" in h:exit()
  g=h
