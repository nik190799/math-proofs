# Local classes in A_p^*/(A_p^*2 Q_p^*) of (u - theta), p = 2, 3, for the ratio-3 curve
# D_3: w^2 = F(u), F = 9u^6+48u^5-150u^3+48u+81.  Known rational points vs. sampled
# p-adic points of the region a ratio-3 collision must lie in.
import cypari2, sys
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
lines=open('samples.out').read().split('\n')
S2=lines[1]; S3=lines[3]
for st in ['G=y^6+48*y^5-12150*y^3+314928*y+4782969', 'nf=nfinit(G)', 'th=Mod(y/9,G)', 'setup(p)={my(dec=idealprimedec(nf,p),r=List());   for(i=1,#dec,my(P=dec[i],e=P.e,k=if(p==2,2*e+1,1),pi=if(e==1,p,nfbasistoalg(nf,P.gen[2])));     if(nfeltval(nf,pi,P)!=1,error("unif"));     listput(r,[P,pi,idealstar(nf,idealpow(nf,P,k),1)]));   Vec(r)}', 'D=Map()', 'mapput(D,2,setup(2))', 'mapput(D,3,setup(3))', 'raw(x,p)={my(d=mapget(D,p),v=[]);   for(i=1,#d,my(P=d[i][1],pi=d[i][2],bid=d[i][3],val=nfeltval(nf,x,P),xx=x/pi^val,L=ideallog(nf,xx,bid),c=bid.cyc);     v=concat(v,[val%2]); for(j=1,#c,if(c[j]%2==0,v=concat(v,[L[j]%2]))));   v}', 'cs(p)=if(p==2,[1,-1,3,-3,2,-2,6,-6],[1,-1,3,-3])', 'CS=Map()', 'mapput(CS,2,[raw(Mod(c,G),2)|c<-cs(2)])', 'mapput(CS,3,[raw(Mod(c,G),3)|c<-cs(3)])', 'cls(x,p)={my(v=raw(x,p),W=mapget(CS,p)); vecsort([(v+w)%2|w<-W])[1]}']:
    pari(st)

print("primes above 2 (e,f):",pari('[[P[1].e,P[1].f]|P<-mapget(D,2)]'))
print("primes above 3 (e,f):",pari('[[P[1].e,P[1].f]|P<-mapget(D,3)]'))
known=['-29/5','-5','-7/3','-2','-1','-1/2','0','1/5','17/38','1/2','1','11/9','11/7','2','3']
K={}
for u in known:
    K[u]=(str(pari(f'cls({u}-th,2)')),str(pari(f'cls({u}-th,3)')))
K['inf']=(str(pari('cls(Mod(1,G),2)')),str(pari('cls(Mod(1,G),3)')))
for u,v in K.items(): print(u,v)
L2=set(str(pari(f'cls({u}-th,2)')) for u in S2.strip('[]').split(','))
L3=set(str(pari(f'cls({u}-th,3)')) for u in S3.strip('[]').split(','))
print("2-adic sample classes:",len(L2)); [print(' ',c) for c in L2]
print("3-adic sample classes:",len(L3)); [print(' ',c) for c in L3]
for u,v in K.items(): print(u,'ok at 2:',v[0] in L2,' ok at 3:',v[1] in L3)
