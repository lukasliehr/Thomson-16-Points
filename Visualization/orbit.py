"""Orthographic projection of the 16 points and all 42 contact chords.

Generate the README animation in plain SVG with self-contained SMIL.
The geometry is recomputed in three dimensions at every keyframe.
"""
from itertools import combinations
from math import hypot, sin, cos, pi, sqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'scripts'))
from competitor import reference

pts=[[float(x)for x in row]for row in reference()]
axis={i for i,(x,y,z)in enumerate(pts)if abs(abs(x)-abs(y))<1e-10}
edges=[(i,j)for i,j in combinations(range(16),2)if sum(v*w for v,w in zip(pts[i],pts[j]))>=.3]
assert len(edges)==42 and len(axis)==4
assert all(sum(i in e for e in edges)==(6 if i in axis else 5) for i in range(16))
r=187
cx,cy=243,217
n=96

def view(x,y,z,a):
    # Rotate about a fixed axis through the origin, with a modest tilt.
    u,v=x*cos(a)-y*sin(a),x*sin(a)+y*cos(a)
    h=z*cos(.37)+v*sin(.37)
    d=v*cos(.37)-z*sin(.37)
    w=u*cos(.12)-h*sin(.12)
    return (cx+r*w,cy-r*(h*cos(.12)+u*sin(.12)),d)

frames=[[view(*p,2*pi*k/n+.173)for p in pts]for k in range(n+1)]
def attr(name,s,precision=2):
    vals=[f'{v:.{precision}f}'for v in s]
    return (f'{name}="{vals[0]}"',f'<animate attributeName="{name}" values="{";".join(vals)}" dur="24s" repeatCount="indefinite"/>')
def item(element,params,attrs):
    first,children=zip(*[attr(*a)for a in attrs])
    return f'<{element} {params} {" ".join(first)}>\n'+'\n'.join(children)+f'\n</{element}>'
def circle(i,front):
    x,y,z=zip(*(f[i] for f in frames))
    color='ember'if i in axis else 'sea'
    alpha=[(.99 if front else .47)*max(0,min(1,.5+(1 if front else -1)*zj*8))for zj in z]
    radius=[(10.3 if i in axis else 8.3)*(1+.12*zj)for zj in z]
    return item('circle',f'fill="url(#{color})" stroke="#fcfffe" stroke-width="1.25"',
      [('cx',x,1),('cy',y,1),('r',radius),('opacity',alpha)])
def edge(i,j):
    x,y,z=zip(*(f[i]for f in frames))
    u,v,w=zip(*(f[j]for f in frames))
    a=[.12+.6*max(0,min(1,.51+(zz+ww)*.63))for zz,ww in zip(z,w)]
    return item('line','stroke="#195965" stroke-width="1.65" stroke-linecap="round"',
                [('x1',x,1),('y1',y,1),('x2',u,1),('y2',v,1),('opacity',a)])
head='''<svg xmlns="http://www.w3.org/2000/svg" width="824" height="452" viewBox="0 0 824 452" role="img" aria-labelledby="title desc">
<title id="title">The tetrahedral configuration of sixteen points</title>
<desc id="desc">The four orange vertices form a regular tetrahedron. The twelve blue points are an orbit of its rotation group. Chords indicate contacts at inner product at least 0.3.</desc>
<defs>
<radialGradient id="sphere" cx=".35" cy=".26" r=".75">
<stop stop-color="#fff"/><stop offset=".64" stop-color="#ecf6f5"/><stop offset=".92" stop-color="#d5e9e9"/><stop offset="1" stop-color="#bbd8db"/>
</radialGradient>
<radialGradient id="glow"><stop stop-color="#406b70" stop-opacity=".14"/><stop offset="1" stop-color="#41666d" stop-opacity="0"/></radialGradient>
<radialGradient id="sea" cx=".31" cy=".25" r=".76">
<stop stop-color="#80dee0"/><stop offset=".42" stop-color="#118991"/><stop offset="1" stop-color="#05515d"/></radialGradient>
<radialGradient id="ember" cx=".3" cy=".23" r=".79">
<stop stop-color="#ffd8a4"/><stop offset=".38" stop-color="#ed8447"/><stop offset="1" stop-color="#b54223"/></radialGradient>
</defs>
<rect width="824" height="452" rx="14" fill="#f7faf9"/>
<ellipse cx="243" cy="414" rx="175" ry="15" fill="url(#glow)"/>
<circle cx="243" cy="217" r="187" fill="url(#sphere)" stroke="#aac9c9"/>
'''
legend='''<g font-family="system-ui, sans-serif" fill="#113c46">
<text x="488" y="106" font-size="12" font-weight="600" letter-spacing="2.2" fill="#46747b">THOMSON PROBLEM</text>
<text x="486" y="157" font-family="Georgia, serif" font-size="40">16 points on S²</text>
<path d="M488 184 H772" stroke="#c5dad9"/>
<circle cx="499" cy="219" r="9" fill="url(#ember)"/>
<text x="524" y="225" font-size="17">4 tetrahedral vertices</text>
<circle cx="499" cy="261" r="8" fill="url(#sea)"/>
<text x="524" y="267" font-size="17">12 points in one orbit</text>
<path d="M489 304 H509" stroke="#195965" stroke-width="2"/>
<text x="524" y="310" font-size="17">42 contact edges</text>
<text x="524" y="341" font-size="14" fill="#46747b">Inner product ≥ 0.3</text>
</g>
</svg>'''
def build():
    return '\n'.join([head]+[circle(i,False)for i in range(16)]+
                     [edge(i,j)for i,j in edges]+[circle(i,True)for i in range(16)]+[legend])
if __name__=='__main__':
    Path(__file__).with_name('tetrahedral-orbit.svg').write_text(build(),encoding='utf-8')
