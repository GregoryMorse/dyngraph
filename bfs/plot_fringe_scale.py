"""Export the untimed fringe counter audit as a standalone scientific plot."""
from pathlib import Path
import argparse,json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from analyze_fringe_scale import read_counts

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('directory',type=Path);args=ap.parse_args()
    folder=args.directory;_,rows=read_counts(folder)
    summary=json.loads((folder/'SUMMARY.json').read_text());assert summary['status']=='complete'
    fig,axes=plt.subplots(1,2,figsize=(11,4.8),layout='constrained')
    colors=plt.get_cmap('tab20').colors
    for j,item in enumerate(summary['configs']):
        data=[r for r in rows if r['config']==item['config']]
        x=[int(r['s'])+int(r['e']) for r in data]
        axes[0].scatter(x,[int(r['visits']) for r in data],s=7,alpha=.32,color=colors[j],rasterized=True,label=item['config'])
        axes[1].scatter(x,[float(r['ratio']) for r in data],s=7,alpha=.32,color=colors[j],rasterized=True)
    maximum=max(int(r['s'])+int(r['e']) for r in rows)
    axes[0].plot([1,maximum],[2,2*maximum],color='black',ls='--',lw=1,label=r'$2(s+e)$ envelope')
    axes[0].set(xscale='log',yscale='log',xlabel=r'$s+e$',ylabel='Observed parent-walk visits',title=f'All {len(rows):,} observed fringe calls')
    axes[1].axhline(12,color='black',ls='--',lw=1)
    axes[1].set(xscale='log',xlabel=r'$s+e$',ylabel=r'Selected primitive count / $(s+e)$',ylim=(0,13),title='Selected operations per unit of suffix work')
    for ax in axes:ax.grid(alpha=.18)
    handles,labels=axes[0].get_legend_handles_labels()
    fig.legend(handles,labels,loc='outside lower center',ncol=4,fontsize=7,frameon=False)
    fig.suptitle('Fringe reconstruction across benchmark workloads',fontsize=12)
    fig.savefig(folder/'fringe_scale.png',dpi=200)
    svg = folder / 'fringe_scale.svg'
    fig.savefig(svg)
    lines = svg.read_text(encoding='utf-8').splitlines()
    svg.write_bytes(('\n'.join(line.rstrip() for line in lines) + '\n').encode('utf-8'))
    print(json.dumps(dict(rows=len(rows),max_visit_ratio=max(float(r['visits'])/(int(r['s'])+int(r['e'])) for r in rows),
        max_primitive_ratio=max(float(r['ratio']) for r in rows)),indent=2))

if __name__=='__main__':main()
