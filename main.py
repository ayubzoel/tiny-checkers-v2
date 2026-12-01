import json,os,urllib.request as u
def P(p,b):
 return json.load(u.urlopen(u.Request(os.environ['MAKEFUN_ENV_URL']+p,json.dumps(b).encode())))
D=((1,-1),(1,1),(-1,-1),(-1,1))
MN=[-1,8,4,8,0,0,0,-1,1,5,5,2,4,7,7,3,6,10,10,7,11,14,14,10,15,16,16,16,0,0,0,-1]
KG=[-6,0,3,-3,0,6,3,-3,0,6,9,3,6,12,9,3,3,9,12,6,3,9,6,0,-3,3,6,0,-3,3,0,-6]
MW,KW=[[-x for x in T[::-1]]for T in(MN,KG)]
def C(m):return m>>10&0xffffffff
def jp(t,fr,sq,kg,om,em,cap,out):
 an=0;r=sq>>2;f=(sq&3)*2+(r&1)
 for a,b in(D if kg else D[:2]if t==0 else D[2:]):
  r1=r+a;f1=f+b
  if(r1|f1)>>3:continue
  m=r1*4+(f1>>1);r2=r+2*a;f2=f+2*b
  if(r2|f2)>>3:continue
  l=r2*4+(f2>>1)
  if not(em>>m)&1 or((om|em)>>l)&1:continue
  an=1;e2=em&~(1<<m);c2=cap|(1<<m)
  if not kg and(l>=28 if t==0 else l<4):out.append(fr|(l<<5)|(c2<<10)|(1<<42))
  else:jp(t,fr,l,kg,om,e2,c2,out)
 if not an and cap:out.append(fr|(sq<<5)|(cap<<10))
def G(bm,bk,wm,wk,t):
 om,em=(bm|bk,wm|wk)if t==0 else(wm|wk,bm|bk)
 out=[];x=om
 while x:
  b=x&-x;s=b.bit_length()-1;x^=b
  jp(t,s,s,(bk if t==0 else wk)>>s&1,om&~b,em,0,out)
 if out:return out
 oc=om|em;x=om
 while x:
  b=x&-x;s=b.bit_length()-1;x^=b
  kg=(bk if t==0 else wk)>>s&1;r=s>>2;f=(s&3)*2+(r&1)
  for a,b in(D if kg else D[:2]if t==0 else D[2:]):
   r1=r+a;f1=f+b
   if(r1|f1)>>3:continue
   l=r1*4+(f1>>1)
   if not(oc>>l)&1:out.append(s|(l<<5)|((1<<42)if not kg and(l>=28 if t==0 else l<4)else 0))
 return out
def AP(bm,bk,wm,wk,t,m):
 f=m&31;o=(m>>5)&31;c=(m>>10)&0xffffffff;cr=(m>>42)&1
 M,K,E,F=(bm,bk,wm,wk)if t==0 else(wm,wk,bm,bk)
 if(K>>f)&1:K^=(1<<f)|(1<<o)
 elif cr:M&=~(1<<f);K|=1<<o
 else:M^=(1<<f)|(1<<o)
 E&=~c;F&=~c
 return(M,K,E,F)if t==0 else(E,F,M,K)
def EV(bm,bk,wm,wk):
 a,b,c,d=map(int.bit_count,(bm,bk,wm,wk))
 ma=100*(a-c)+175*(b-d);s=ma
 for x,T in((bm,MN),(wm,MW),(bk,KG),(wk,KW)):
  while x:
   y=x&-x;s+=T[y.bit_length()-1];x^=y
 return s+int(ma*(24-a-b-c-d)/96)
I=10**9;MA=10**5;TT={};KL=[0]*99;N=[0,0]
def QS(bm,bk,wm,wk,t,a,b,pl,q):
 N[0]+=1
 if q>=40:return 0
 mv=G(bm,bk,wm,wk,t)
 if not mv:return -MA+pl
 s=EV(bm,bk,wm,wk)
 if t:s=-s
 cp=[m for m in mv if C(m)]
 if not cp:return s
 if s>=b:return b
 if s>a:a=s
 cp.sort(key=lambda m:-C(m).bit_count())
 for m in cp:
  sc=-QS(*AP(bm,bk,wm,wk,t,m),1-t,-b,-a,pl+1,0)
  if sc>a:a=sc
  if a>=b:break
 return a
def SR(bm,bk,wm,wk,t,d,a,b,pl,q):
 N[0]+=1
 if N[0]>N[1]:raise SystemExit
 if q>=40:return 0
 if d<=0:return QS(bm,bk,wm,wk,t,a,b,pl,q)
 k=bm|(bk<<32)|(wm<<64)|(wk<<96)|(t<<128)|(q<<129)
 e=TT.get(k)
 if e and e[0]>=d and(e[1]==0 or e[1]==1 and e[2]>=b or e[1]==2 and e[2]<=a):return e[2]
 tm=e[3]if e else 0
 mv=G(bm,bk,wm,wk,t)
 if not mv:return -MA+pl
 a0=a;be=-I;bv=0;kl=KL[pl]
 mv.sort(key=lambda m:((m==tm),(m==kl),C(m).bit_count()))
 for m in mv[::-1]:
  sc=-SR(*AP(bm,bk,wm,wk,t,m),1-t,d-1,-b,-a,pl+1,0 if C(m) else q+1)
  if sc>be:be=sc;bv=m
  if sc>a:a=sc
  if a>=b:KL[pl]=m;break
 if abs(be)<99500:TT[k]=(d,1 if be>=b else 2 if be<=a0 else 0,be,bv)
 return be
def CH(bm,bk,wm,wk,t,legal,ply,q):
 ms=[]
 for s in legal:
  q2=[(ord(b)-49)*4+((ord(a)-97)>>1)for a,b in zip(s[::2],s[1::2])]
  f=q2[0];o=q2[-1];c=0
  for a2,b2 in zip(q2,q2[1:]):
   r1=a2>>2;f1=(a2&3)*2+(r1&1);r2=b2>>2;f2=(b2&3)*2+(r2&1)
   c|=1<<((r1+r2)//2*4+((f1+f2)//2>>1))
  kg=(bk if t==0 else wk)>>f&1
  cr=0 if kg else(1 if(t==0 and o>=28 or t==1 and o<4)else 0)
  ms.append((f|(o<<5)|(c<<10)|(cr<<42),s))
 if len(ms)==1:return ms[0][1]
 N[0]=0;N[1]=20000 if ply<120 else 10000;TT.clear()
 be=ms[0];bs=-I
 for d in range(64):
  try:
   a=-I;bb=None
   ms.sort(key=lambda z:z[0]!=be[0])
   for m,st in ms:
    sc=-SR(*AP(bm,bk,wm,wk,t,m),1-t,d,-I,-a,1,0 if C(m) else q+1)
    if sc>a:a=sc;bb=(m,st);bs=sc
   be=bb
   if abs(bs)>99e3:break
  except SystemExit:break
 return be[1]
while 1:
 g=P('/game',{})
 if g['status']=='done':break
 while g['status']=='your_move':
  sq,sd,q=g['position'].split();q=int(q)
  B=[0]*4
  for i,c in enumerate(sq):
   v='bBwW'.find(c)
   if v>=0:B[v]|=1<<i
  bm,bk,wm,wk=B
  g=P('/move',{'game':g['game'],'move':CH(bm,bk,wm,wk,0 if sd=='b' else 1,g['legal_moves'],g['plies'],q)})
