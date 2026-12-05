#!/usr/bin/env python3
"""Render the pressure theorem and exact finite-word comparison for the README."""
from pathlib import Path
import csv, math
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator
ROOT=Path(__file__).resolve().parent
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'svg.fonttype':'none','axes.spines.top':False,'axes.spines.right':False,'axes.labelcolor':'#24364b','xtick.color':'#24364b','ytick.color':'#24364b','svg.hashsalt':'paper1-pressure'})
h,g=math.log(2),math.log(3); beta=2.; k=min(g/h,1/(1-2**(-beta))); F=k*math.log(k)-(k-1)*math.log(k-1)-beta*h*k; tc=(-beta*h-F)/g
with (ROOT/'figures/data/pressure.csv').open() as f:
    rows=[row for row in csv.DictReader(f) if int(row['r'])==16]
x=[float(row['t']) for row in rows]; y=[float(row['pressure'])+beta*h for row in rows]
fig,ax=plt.subplots(figsize=(6.4,3.25));fig.subplots_adjust(left=.13,right=.96,bottom=.19,top=.80)
ax.plot(x,y,'--',color='#b87432',lw=1.6,label='Finite ensemble, r = 16')
ax.plot([min(x),tc,max(x)],[0,0,g*(max(x)-tc)],color='#174c75',lw=2.7,label='Exact limiting pressure')
ax.axvline(tc,color='#758497',lw=1,ls=':');ax.scatter([tc],[0],color='#174c75',s=18,zorder=5)
ax.set_xlim(min(x),max(x));ax.set_ylim(-.045,max(y)*1.10)
ax.set_xlabel('Denominator field t');ax.set_ylabel('Pressure + β log 2')
ax.xaxis.set_major_locator(FixedLocator([-.8,-.4,0,.4]));ax.yaxis.set_major_locator(FixedLocator([0,.3,.6]))
ax.text(min(x)+.04,.085,'Frozen',color='#174c75',fontsize=10,weight='bold');ax.text(max(x)-.13,.22,'Fluid',color='#174c75',fontsize=10,weight='bold')
ax.legend(loc='upper left',frameon=False,fontsize=9)
fig.text(.13,.94,'Two branches, one arithmetic phase transition',fontsize=14,weight='bold',color='#172b40')
fig.text(.13,.855,'β = 2  •  exact theorem and finite-volume enumeration',fontsize=9,color='#52647a')
out=ROOT/'pressure-overview.svg';fig.savefig(out,metadata={'Date':None,'Creator':'Matplotlib / Paper I'});plt.close(fig)
