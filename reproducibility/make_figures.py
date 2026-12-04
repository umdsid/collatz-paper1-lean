#!/usr/bin/env python3
"""Regenerate every Paper I figure. Integer words/gcds exact; log weights float64.
No random sampling. Run: python3 make_figures.py [--out figures]
"""
from pathlib import Path
from collections import Counter
from math import log, gcd, comb, floor, exp
import argparse, csv, json, platform
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LogNorm, ListedColormap
from matplotlib.lines import Line2D
from matplotlib.ticker import MultipleLocator, LogFormatterMathtext

parser=argparse.ArgumentParser(); parser.add_argument('--out',type=Path,default=Path(__file__).resolve().parent/'figures'); parser.add_argument('--redraw-targeted',action='store_true',help='Redraw Figures 10 and 13 from existing frozen CSVs in --out'); args=parser.parse_args()
P=args.out.resolve(); P.mkdir(parents=True,exist_ok=True); DATA=P/'data';DATA.mkdir(exist_ok=True)
h,g=log(2),log(3); kap=g/h; beta=2.
plt.rcParams.update({'font.size':9,'axes.labelsize':10,'axes.titlesize':10,'legend.fontsize':8,'pdf.fonttype':42,'ps.fonttype':42,'axes.spines.top':False,'axes.spines.right':False,'lines.linewidth':1.5})
records=[]
def start(height=3.0): return plt.subplots(figsize=(5,height),layout='constrained')
def save(fig, name, columns, rows, kind):
    rows=list(rows)
    assert rows, name
    with (DATA/(name+'.csv')).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(columns);w.writerows(rows)
    fig.savefig(P/(name+'.pdf'),metadata={'Creator':'Paper I deterministic Matplotlib generator','CreationDate':None,'ModDate':None});plt.close(fig)
    records.append(dict(figure=name,kind=kind,data_rows=len(rows),data='data/'+name+'.csv'))
def entropy(k): return k*log(k)-(k-1)*log(k-1) if k>1 else 0.
def kstar(b): return min(kap,1/(-np.expm1(-b*h)))
def F(b):
    k=kstar(b);return entropy(k)-b*h*k
def tc(b): return (-b*h-F(b))/g
def aff(w):
    K=C=0
    for a in w:C=3*C+2**K;K+=a
    A=3**len(w); B=2**K;G=abs(A-B);d=gcd(G,C)
    return A,B,C,G,d,G//d

def words(r, cap=None, survivor=True):
    def rec(w,K):
        j=len(w)
        if j==r:yield w;return
        bound=(3**(j+1)).bit_length()-1 if survivor else cap-(r-j-1)
        for a in range(1,bound-K+1):yield from rec(w+(a,),K+a)
    yield from rec((),0)

def sectors(r):
    st=[(0,0)]
    for j in range(1,r+1):
        cap=(3**j).bit_length()-1
        st=[(k+a,3*c+2**k) for k,c in st for a in range(1,cap-k+1)]
    G={k:3**r-2**k for k in set(k for k,c in st)}
    return Counter((k,G[k]//gcd(G[k],c)) for k,c in st)

def arrays(c):
    return np.array([k for k,d in c]),np.array([log(d) for k,d in c]),np.log(np.array(list(c.values()),float))
def lse(a):
    m=np.max(a);return float(m+np.log(np.exp(a-m).sum()))
def weights(k,ld,lm,b,t):
    z=lm-b*h*k+t*ld; p=np.exp(z-lse(z)); assert abs(p.sum()-1)<1e-10;return p

def joint_plot(xb,yb,hist):
    fig,ax=start(3.35)
    cmap=ListedColormap(plt.get_cmap('Blues')(np.linspace(.28,1,256))); cmap.set_bad('white')
    positive=hist[hist>0]
    masked=np.ma.masked_less_equal(hist.T,0)
    im=ax.pcolormesh(xb,yb,masked,cmap=cmap,norm=LogNorm(vmin=10**floor(log(positive.min(),10)),vmax=1),shading='flat',edgecolors='none')
    cb=fig.colorbar(im,ax=ax,pad=.035,fraction=.055,format=LogFormatterMathtext())
    cb.set_label('Probability per bin (log scale)',fontsize=9); cb.ax.tick_params(labelsize=8)
    ax.axhline(g,color='0.45',ls=':',lw=.8,zorder=2)
    ax.scatter([1,kstar(beta)],[0,g],marker='o',s=50,facecolors='none',edgecolors='#b33b25',linewidths=1.6,zorder=4,label='Limiting phase points')
    ax.set(xlim=(xb[0],xb[-1]),ylim=(-.045,g+.055),xlabel=r'$K/r$',ylabel=r'$\log D/r$')
    ax.set_xticks([1,1.125,1.25,1.375,1.5]);ax.set_xticklabels(['1','1.125','1.25','1.375','1.5'])
    ax.set_yticks([0,.25,.5,.75,1.0,g]);ax.set_yticklabels(['0','0.25','0.5','0.75','1',r'$\log 3$'])
    ax.legend(loc='upper center',bbox_to_anchor=(.5,-.18),frameon=False)
    return fig

def modular_plot(R):
    fig,ax=start(3.65); n=R.shape[0]
    i,j=np.where(R & ~np.eye(n,dtype=bool))
    ax.scatter(j,i,marker='s',s=23,color='#245b82',linewidths=0,zorder=3)
    ax.scatter(np.arange(n),np.arange(n),marker='s',s=19,color='0.65',linewidths=0,zorder=2)
    ax.axhspan(-.5,.5,color='0.93',zorder=0); ax.axvspan(-.5,.5,color='0.93',zorder=0)
    ax.set(xlim=(-.65,n-.35),ylim=(-.65,n-.35),aspect='equal',xlabel='Prefix index $j$',ylabel='Prefix index $i$')
    ax.set_xticks([0,5,10,15,20]);ax.set_yticks([0,5,10,15,20])
    ax.grid(color='0.88',lw=.5,zorder=1);ax.set_axisbelow(True)
    handles=[Line2D([],[],marker='s',color='#245b82',ls='none',markersize=5,label='Distinct prefixes agree'),Line2D([],[],marker='s',color='0.65',ls='none',markersize=5,label='Diagonal')]
    ax.legend(handles=handles,loc='upper center',bbox_to_anchor=(.5,-.18),ncol=2,frameon=False,fontsize=8)
    return fig

def redraw_targeted():
    with (DATA/'joint_coexistence.csv').open() as fh: rows=list(csv.DictReader(fh))
    xb=np.array(sorted({float(row[k]) for row in rows for k in ('K_over_r_left','K_over_r_right')}))
    yb=np.array(sorted({float(row[k]) for row in rows for k in ('A_left','A_right')}))
    hist=np.zeros((len(xb)-1,len(yb)-1))
    for row in rows: hist[np.searchsorted(xb,float(row['K_over_r_left'])),np.searchsorted(yb,float(row['A_left']))]=float(row['mass'])
    assert abs(hist.sum()-1)<1e-10
    with (DATA/'modular_returns.csv').open() as fh: rows=list(csv.DictReader(fh))
    n=1+max(int(row['i']) for row in rows);R=np.zeros((n,n),dtype=int)
    for row in rows:R[int(row['i']),int(row['j'])]=int(row['return_indicator'])
    assert np.array_equal(R,R.T) and R[0].sum()==1
    for name,fig in [('joint_coexistence',joint_plot(xb,yb,hist)),('modular_returns',modular_plot(R))]:
        fig.savefig(P/(name+'.pdf'),metadata={'Creator':'Paper I deterministic Matplotlib generator','CreationDate':None,'ModDate':None});plt.close(fig)
    print('Redrawn two figures from frozen data; CSVs unchanged.')

if args.redraw_targeted:
    redraw_targeted();raise SystemExit(0)

# Enumerate exact sectors once; repeated Gibbs evaluations only use log weights.
rs=[6,9,12,14,16]; C={r:sectors(r) for r in rs}; V={r:arrays(C[r]) for r in rs}
counts=[(r,sum(C[r].values()),len(C[r])) for r in rs]
assert [q[1] for q in counts[:4]]==[30,476,8045,51033]
with (DATA/'enumeration_counts.csv').open('w',newline='') as f:
    w=csv.writer(f);w.writerow(['r','survivor_words','distinct_K_D_pairs']);w.writerows(counts)
# 2. Composition entropy.
fig,ax=start(); rr=16; by=Counter()
for (k,d),v in C[rr].items():by[k]+=v
ks=sorted(by); kval=np.array(ks)/rr; un=np.array([log(comb(k-1,rr-1))/rr for k in ks]);sur=np.array([log(by[k])/rr for k in ks]);x=np.linspace(1,kap,300)
assert np.all(sur<=un+1e-12) and np.all(sur>=un-log(rr)/rr-1e-12)
ax.plot(x,[entropy(k) for k in x],label='$s(k)$');ax.plot(kval,un,'s--',label='all compositions');ax.plot(kval,sur,'o-',label='survivors');ax.set(xlabel='$K/r$',ylabel='Log count / $r$');ax.legend(frameon=False)
save(fig,'composition_entropy',['r','K','survivors','all_compositions','s_of_K_over_r'],[(rr,k,by[k],comb(k-1,rr-1),entropy(k/rr)) for k in ks],'exact enumeration and analytical rate')
with (DATA/'composition_entropy_curve.csv').open('w',newline='') as f:
    writer=csv.writer(f);writer.writerow(['k','s_k']);writer.writerows((k,entropy(k)) for k in x)
# 3. Third law at fixed f=0 and f=-0.25; S=log Z+beta U.
fig,ax=start();rows=[];temps=np.geomspace(.08,2.5,100)
for r,f in [(9,0.),(16,0.),(16,-.25)]:
    k,ld,lm=V[r];H=h*k-f*ld; vals=[]
    for T in temps:
        b=1/T;z=lm-b*H;L=lse(z);p=np.exp(z-L);S=max(0.,(L+b*np.dot(p,H))/r);vals.append(S);rows.append((r,f,T,S))
    ax.plot(temps,vals,label=f'r={r}, f={f:g}')
ax.set(xlabel=r'Temperature $\Theta$',ylabel=r'Entropy density $S_r/r$',xscale='log');ax.legend(frameon=False)
save(fig,'third_law',['r','f','temperature','entropy_density'],rows,'exact enumeration, floating-point Gibbs sums')
# 4. Centered deletion example, repeated (1,1,2) word.
w=(1,1,2)*5;r=len(w);K=sum(w);k=K/r;_,_,_,G,d,D=aff(w);S=np.r_[0,np.cumsum(w)]-k*np.arange(r+1);e=int(np.argmax(S[:-1]));L=[];lc=[];js=[];X=log(d/(r+1));
for m in range(r+1):
    u=tuple(w[i%r] for i in range(e-m,e));J=sum(u);js.append(J);L.append(m*g+h*(J-k*m));lc.append(log(aff(u)[2]) if u else np.nan)
cut=max(i for i,l in enumerate(L) if l<X); assert 0<cut<r and aff(tuple(w[i%r] for i in range(e-cut,e)))[2]<d
fig,ax=start(2.45);ax.plot(range(r+1),L,'o-',label=r'$\mathcal{L}_m$');ax.plot(range(r+1),lc,'s--',label=r'$\log C_{u_m}$');ax.axhline(X,linestyle=':',label='stopping threshold $X$');ax.axvline(cut,linestyle='--',label=f'delete {cut} letters');ax.set(xlabel='Backward block length $m$',ylabel='Logarithmic budget');ax.legend(frameon=False,ncol=2)
save(fig,'centered_deletion',['m','J_m','budget','log_numerator','threshold','cut','r','K','d','D','centered_max_index'],[(m,js[m],L[m],lc[m],X,cut,r,K,d,D,e) for m in range(r+1)],'exact arithmetic example with log budgets')
# 5. Actual denominator buckets and finite bound at fixed K.
fig,ax=start(2.45);r=16;K=20;k=K/r;c=entropy(k)/g;G=3**r-2**K;bucket=sorted((D,n) for (j,D),n in C[r].items() if j==K);assert bucket
X=np.array([log(D)/r for D,n in bucket]);Y=np.array([log(n)/r for D,n in bucket]);xx=np.linspace(0,g,300);pref=2*log(r)+log(K)+c*log(r+1);Lgap=r*g-log(G);bound=(pref+c*Lgap)/r+c*xx
assert np.all(Y<=(pref+c*Lgap)/r+c*X+1e-12)
ax.scatter(X,Y,s=12,label='exact survivor buckets');ax.plot(xx,bound,'--',label='finite deletion bound');ax.axhline(log(comb(K-1,r-1))/r,linestyle=':',label='total composition bound');ax.set(xlabel=r'$\log D/r$',ylabel=r'$\log N_{r,K}^{=}(D)/r$');ax.legend(frameon=False)
save(fig,'denominator_buckets',['r','K','D','multiplicity','log_D_per_r','log_count_per_r','finite_deletion_upper'],[(r,K,D,n,log(D)/r,log(n)/r,(pref+c*Lgap+c*log(D))/r) for D,n in bucket],'exact enumeration and proved finite bound')
with (DATA/'denominator_bucket_bounds.csv').open('w',newline='') as f:
    writer=csv.writer(f);writer.writerow(['log_D_per_r','finite_deletion_upper','composition_upper']);writer.writerows((x,y,log(comb(K-1,r-1))/r) for x,y in zip(xx,bound))
# 6. Phase diagram, restrict domain t<beta explicitly.
fig,ax=start(2.45);bs=np.linspace(.05,5,400);ts=np.array([tc(b) for b in bs]);ax.plot(bs,ts,label=r'$t_c(\beta)$');top=np.minimum(bs,.25);ax.fill_between(bs,ts,top,alpha=.15,label='fluid');ax.fill_between(bs,-1.1,ts,alpha=.15,label='frozen');ax.set(xlabel=r'$\beta$',ylabel='$t$',ylim=(-1.1,.25));ax.legend(frameon=False)
save(fig,'phase_diagram',['beta','t_c','shown_domain_upper','k_star'],zip(bs,ts,top,[kstar(b) for b in bs]),'analytical')
# 7. Pressure convergence.
fig,ax=start(2.45);tt=np.linspace(tc(beta)-.65,tc(beta)+.65,201);rows=[];limit=np.maximum(-beta*h,F(beta)+g*tt)
for r in rs:
    k,ld,lm=V[r];y=[lse(lm-beta*h*k+t*ld)/r for t in tt];ax.plot(tt,y,label=f'$r={r}$');rows.extend((r,t,v,l) for t,v,l in zip(tt,y,limit))
ax.plot(tt,limit,'--',label='limiting formula');ax.set(xlabel='$t$',ylabel=r'$P_r(2,t)$');ax.legend(frameon=False,ncol=2)
save(fig,'pressure',['r','t','pressure','limit'],rows,'exact enumeration, floating-point log-sum-exp')
# 8. Finite balanced fields and endpoint mass. Solve log restricted sums by bisection.
eps=g/4;bal={};rows=[];fig,ax=start();edges=np.linspace(0,g,25)
for r in [9,12,14,16]:
    k,ld,lm=V[r];a=ld/r;lo=a<eps;hi=a>g-eps;assert lo.any() and hi.any()
    def diff(t):
        z=lm-beta*h*k+t*ld;return lse(z[hi])-lse(z[lo])
    l,u=-10.,10.;assert diff(l)<0<diff(u)
    for _ in range(70):
        m=(l+u)/2
        if diff(m)>0:u=m
        else:l=m
    t=(l+u)/2;bal[r]=t;p=weights(k,ld,lm,beta,t);assert abs(p[lo].sum()-p[hi].sum())<1e-10
    hist,_=np.histogram(a,bins=edges,weights=p);assert abs(hist.sum()-1)<1e-10
    ax.stairs(hist,edges,label=f'$r={r}$');rows.extend((r,t,eps,edges[i],edges[i+1],v,p[lo].sum(),p[~(lo|hi)].sum(),p[hi].sum()) for i,v in enumerate(hist))
ax.axvline(eps,linestyle=':');ax.axvline(g-eps,linestyle=':');ax.set(xlabel=r'$A_r=\log D/r$',ylabel='Probability per bin');ax.legend(frameon=False)
save(fig,'balanced_histogram',['r','balanced_t','epsilon','bin_left','bin_right','probability','low_mass','middle_mass','high_mass'],rows,'exact finite ensemble; no sampling')
# 9, 10. Finite-size crossover and susceptibility, compared to limits.
x=np.linspace(-6,6,161);p=1/(1+np.exp(-g*x));
for name,ylabel,lim,which in [('crossover',r'$\mathbb{E} A_r$',g*p,0),('susceptibility',r'$\chi_r/r$',g*g*p*(1-p),1)]:
    fig,ax=start(2.45);rows=[]
    for r,t0 in bal.items():
        k,ld,lm=V[r];a=ld/r;vals=[]
        for z in x:
            q=weights(k,ld,lm,beta,t0+z/r);mean=np.dot(q,a);var=max(0,np.dot(q,a*a)-mean*mean);vals.append((mean,var)[which])
        ax.plot(x,vals,label=f'$r={r}$');rows.extend((r,t0,z,v,l) for z,v,l in zip(x,vals,lim))
    ax.plot(x,lim,'--',label='two-phase limit');ax.set(xlabel=r'$r(t-t_r)$',ylabel=ylabel);ax.legend(frameon=False,ncol=2)
    save(fig,name,['r','balanced_t','x','finite_value','limiting_value'],rows,'exact finite ensemble and analytical two-point limit')
# 11. Joint distribution: weighted grid of K/r and log D/r at balance.
r=16;k,ld,lm=V[r];q=weights(k,ld,lm,beta,bal[r]);xb=np.arange(r, max(k)+2)/r-.5/r;yb=np.linspace(0,g,26);hist,_,_=np.histogram2d(k/r,ld/r,bins=(xb,yb),weights=q);assert abs(hist.sum()-1)<1e-10
fig=joint_plot(xb,yb,hist)
save(fig,'joint_coexistence',['r','balanced_t','K_over_r_left','K_over_r_right','A_left','A_right','mass'],[(r,bal[r],xb[i],xb[i+1],yb[j],yb[j+1],hist[i,j]) for i in range(len(xb)-1) for j in range(len(yb)-1)],'exact finite joint ensemble')
# 16. Guarded composition, exact finite supports. Reference suffix all words <= cap.
r=s=4;U=list(words(r));cap=(3**(r+s)).bit_length()-1-r;VV=list(words(s,cap,False));xx=[]
for u in U:
    for v in VV:
        w=u+v;compatible=all(2**sum(w[:i])<=3**i for i in range(1,len(w)+1));xx.append((sum(w),log(aff(u)[-1])+log(aff(v)[-1]),log(aff(w)[-1]),compatible))
K,ld0,ld1,ok=map(np.array,zip(*xx));ok=ok.astype(bool);assert ok.sum()==sum(sectors(r+s).values());fig,ax=start();rows=[];fields=np.linspace(-1,1,121)
for t in fields:
    z0=-beta*h*K+t*ld0;z1=-beta*h*K[ok]+t*ld1[ok];L0=lse(z0);L1=lse(z1);pc=float(np.exp(lse(z0[ok])-L0));iwork=-t*(ld1[ok]-ld0[ok]);p1=np.exp(z1-L1);p0c=np.exp(z0[ok]-lse(z0[ok]));df=L0-L1;rev=np.dot(p1,iwork);fw=np.dot(p0c,iwork)-log(pc);assert rev<=df+1e-10 and df<=fw+1e-10;rows.append((t,pc,df,rev,fw))
a=np.array(rows);ax.plot(a[:,0],a[:,2],label=r'$\beta\Delta\mathcal{F}$');ax.plot(a[:,0],a[:,3],'--',label='reverse mean interaction');ax.plot(a[:,0],a[:,4],':',label='conditional upper bound');ax.set(xlabel='$t$',ylabel='Dimensionless free energy / work');ax.legend(frameon=False)
save(fig,'guarded_work',['t','compatible_probability','beta_delta_F','beta_reverse_mean_interaction','beta_forward_conditional_upper'],rows,'exact finite guarded ensemble, floating-point weights')
# 17. Critical work; compare full log-cosh and FDT quadratic.
fig,ax=start();x=np.linspace(-6,6,241);full=np.log(np.cosh(g*x/2));quad=g*g*x*x/8;ax.plot(x,full,label='two-phase work limit');ax.plot(x,quad,'--',label='quadratic FDT');ax.set(xlabel='Rescaled field quench $x$',ylabel='Dimensionless dissipated work');ax.legend(frameon=False)
save(fig,'critical_work',['x','dissipated_work_limit','quadratic_FDT'],zip(x,full,quad),'analytical')
# 19. Modular return counterexample, recurrence matrix for prefix states.
w=(1,2)+(1,)*18;m=5;states=[(1,0)]
for a in w:
    lam,mu=states[-1];inv=pow(2**a,-1,m);states.append((3*inv*lam%m,(3*inv*mu+inv)%m))
assert states[:4]==[(1,0),(4,3),(3,0),(2,3)] and all(s!=(1,0) for s in states[1:]);R=np.array([[int(a==b) for b in states] for a in states]);
for i in range(len(states)):
    for j in range(i+1,len(states)):assert bool(R[i,j])==(aff(w[i:j])[4]%m==0)
fig=modular_plot(R)
save(fig,'modular_returns',['i','j','lambda_i','mu_i','lambda_j','mu_j','return_indicator'],[(i,j,*a,*b,R[i,j]) for i,a in enumerate(states) for j,b in enumerate(states)],'exact modular arithmetic example')
(P/'manifest.json').write_text(json.dumps({'python':platform.python_version(),'numpy':np.__version__,'matplotlib':matplotlib.__version__,'enumeration_counts':counts,'figures':records},indent=2)+'\n')
print(json.dumps({'figures':len(records),'enumeration_counts':counts,'balanced_fields':bal,'deletion_cut':cut,'guarded_pairs':len(ok),'compatible_pairs':int(ok.sum())},indent=2))
