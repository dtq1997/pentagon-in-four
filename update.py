"""Refresh this dissection from a new prototype in the format of verify.py.

    python3 update.py path/to/prototype.txt

Keep the four isometries fixed. Stage the drawings, offline demo and Lean proof
together. A failed check leaves the installed dissection untouched.
"""
import argparse
from functools import cmp_to_key, lru_cache
from math import pi, sin, sqrt
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
import verify as v

ROOT = Path(__file__).resolve().parent
TAU = (sqrt(5) - 1) / 2
SVG = ('pentagon.svg', 'pentagon.en.svg', 'pentagon.zh-CN.svg', 'trace.svg')


@lru_cache(None)
def position(point):
    a, b, c, d = point
    t = (c + d * TAU) / 8
    return -500 * t * sin(2*pi/5), -500 * ((a + b*TAU) / 8 + t*TAU/2)


def coord(p):
    return ' '.join(f'{x:.7f}'.rstrip('0').rstrip('.') if abs(x) > 5e-8 else '0'
                    for x in position(p))


def outline(polys, vertices):
    """Split collinear edges at all vertices before cancelling same-color seams."""
    edges = {}
    for poly in polys:
        for a, b in v.edges(poly):
            axis = slice(0, 2) if a[:2] != b[:2] else slice(2, 4)
            def compare(x, y):
                return v.sign(v.subtract(x[axis], y[axis]))
            pts = sorted((p for p in vertices if not v.side(a, b, p)),
                         key=cmp_to_key(compare), reverse=compare(a,b)>0)
            segment = pts[pts.index(a):pts.index(b)+1]
            for u, w in zip(segment, segment[1:]):
                if (w,u) in edges:
                    del edges[w,u]
                else:
                    edges[u,w] = None
    return edges


def seams(edges):
    """Join consecutive collinear segments. Omit the outer pentagon."""
    pentagon = [(8, 0, 0, 0)]
    for _ in range(4):
        pentagon.append(v.rotate(pentagon[-1]))
    neighbors = {}
    for a,b in sorted(edges):
        if any(not v.side(u,w,a) and not v.side(u,w,b) for u,w in v.edges(pentagon)):
            continue
        neighbors.setdefault(a, set()).add(b)
        neighbors.setdefault(b, set()).add(a)
    for p, adjacent in neighbors.items():
        for a in sorted(adjacent):
            if a not in adjacent:
                continue
            b = next((q for q in adjacent if q != a and not v.side(a,p,q)), None)
            if b is not None:
                adjacent.difference_update((a,b))
                neighbors[a].remove(p)
                neighbors[b].remove(p)
                neighbors[a].add(b)
                neighbors[b].add(a)
    return ''.join(f'M{coord(a)}L{coord(b)}' for a in sorted(neighbors)
                   for b in sorted(neighbors[a]) if a < b)


def drawing(atoms):
    groups = []
    for action in (lambda p:p, v.turn, v.reflect, lambda p:v.reflect(v.turn(p))):
        group = []
        for atom in atoms:
            poly = list(map(action, atom))
            if v.sign(v.doubled_area(poly)) < 0:
                poly.reverse()
            group.append(poly)
        groups.append(group)
    vertices = {p for group in groups for poly in group for p in poly}
    fills, edges = [], set()
    for polys in groups:
        fills.append(''.join('M'+'L'.join(map(coord, q))+'Z' for q in polys))
        edges.update(tuple(sorted(e)) for e in outline(polys, vertices))
    rim = ''.join(f'M{coord(a)}L{coord(b)}' for a,b in outline(groups[0], set().union(*groups[0])))
    return fills, seams(edges), rim


def redraw(name, shapes):
    """The shipped SVGs are also the templates. Replace only geometry, retaining the artwork."""
    fills, lines, rim = shapes
    src = (ROOT / name).read_text()
    svg = ET.fromstring(src)
    paths = [p for p in svg.iter() if p.tag.endswith('}path')]
    if name == 'trace.svg':
        targets = [p for p in paths if p.get('fill', 'none') != 'none']
        targets += [p for p in paths if p.get('stroke') == '#15151B']
        replacements = fills + [fills[0], rim]
    else:
        targets = [svg.find(f".//*[@id='p{i}']") for i in range(4)]
        targets.append(svg.find(".//*[@id='seams']"))
        replacements = fills + [lines]
    if len(targets) != len(replacements) or None in targets:
        raise ValueError(f'Unexpected SVG template: {name}')
    # Every duplicated path, including a clipping mask, gets the same replacement.
    values = {p.get('d'): d for p,d in zip(targets, replacements)}
    return re.sub(r' d="([^"]+)"', lambda m: ' d="'+values.get(m[1],m[1])+'"', src)



def render(work, atoms):
    from playwright.sync_api import sync_playwright
    shapes = drawing(atoms)
    for name in SVG:
        (work / name).write_text(redraw(name, shapes))
    rows = ''.join(' '.join(str(n) for pt in poly for n in pt)+'\n' for poly in atoms)
    (work / 'prototype.txt').write_text(rows)
    demo, count = re.subn(r'(<script id="prototype"[^>]*>).*?(</script>)',
                          lambda m: m[1]+'\n'+rows+m[2], (ROOT / 'demo.html').read_text(), flags=re.S)
    if count != 1:
        raise ValueError('Expected one prototype in the demo')
    (work / 'demo.html').write_text(demo)
    with sync_playwright() as pw:
        browser = pw.chromium.launch(channel='chrome')
        page = browser.new_page(viewport={'width':4096, 'height':3896}, reduced_motion='reduce')
        errors = []
        page.on('pageerror', lambda e: errors.append(str(e)))
        page.goto((work / 'pentagon.svg').as_uri())
        page.screenshot(path=work / 'pentagon.png', omit_background=True)
        page.set_viewport_size({'width':390, 'height':844})
        page.goto((work / 'demo.html').as_uri())
        if errors or page.locator('#prototype').text_content().strip() != rows.strip():
            raise ValueError(f'Offline demo failed: {errors}')
        check_drawing(page, work, atoms, shapes)
        animate(page, work)
        browser.close()


def install(work, files):
    previous = {}
    try:
        for name in files:
            dst = ROOT / name
            src = work / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            old = dst.read_bytes() if dst.exists() else None
            if old != src.read_bytes():
                previous[dst] = old
                src.replace(dst)
    except BaseException:
        for dst, old in previous.items():
            if old is None:
                dst.unlink(missing_ok=True)
            else:
                dst.write_bytes(old)
        raise


def animate(page, work):
    """Sample a complete playback on the page's own clock, without browser chrome."""
    from base64 import b64decode
    page.evaluate("""() => {
        window.out = document.createElement("canvas")
        out.width = out.height = 780
        window.capture = sec => {
            pentagonDemo.setClock(sec)
            const c = out.getContext('2d')
            c.fillStyle = '#ffffff'
            c.fillRect(0, 0, out.width, out.height)
            c.imageSmoothingQuality = 'high'
            c.drawImage(canvas,0,0,out.width,out.height)
            return out.toDataURL('image/png').split(',')[1]
        }
        canvas.width = canvas.height = out.width*2
    }""")
    total = page.evaluate('pentagonDemo.duration')
    frames = []
    last = None
    fps = 30
    count = round(total*fps)
    for i in range(count+1):
        png = page.evaluate('t=>capture(t)', i/fps if i < count else total)
        duration = round((i+1)*1000/fps) - round(i*1000/fps)
        if png == last:
            frames[-1][0] += duration
        else:
            path = work / f'frame{i}.png'
            path.write_bytes(b64decode(png))
            frames.append([duration,path])
            last = png
    cmd = ['img2webp','-loop','0','-lossless','-q','75','-m','3']
    for ms, path in frames:
        cmd.extend(['-d',str(ms),str(path)])
    movie = work / 'pentagon.webp'
    subprocess.run([*cmd,'-o',str(movie)], check=True)
    # Compare decoded pixels, including both pauses on red and the loop seam.
    from PIL import Image, ImageColor
    colors = [ImageColor.getrgb(c) for c in page.evaluate('COLORS')]
    with Image.open(movie) as im:
        holds = []
        for i in range(im.n_frames):
            im.seek(i)
            im.load()
            if im.info['duration'] >= 450 or i in (0, im.n_frames - 1):
                holds.append(im.convert('RGB'))
        if (im.info.get('loop') != 0 or len(holds) != 7 or
                holds[0].tobytes() != holds[-1].tobytes() or
                holds[1].tobytes() != holds[-2].tobytes()):
            raise ValueError('Animation must return to red before restoring the whole pentagon')
        for i,frame in enumerate(holds[1:-1]):
            solid = {c for n,c in frame.getcolors(780**2) if c in colors and n>100}
            if solid != {colors[i%4]}:
                raise ValueError('Unexpected color at animation stop')


# The SVG paths use the order I, R, F, F R. Playback starts with F.
ACTIONS = (v.reflect, lambda p: p, v.turn, lambda p: v.reflect(v.turn(p)))
PATHS = (2, 0, 1, 3)


def check_drawing(page, work, atoms, shapes):
    """Check the geometry actually read by the browser, including the final turn."""
    from math import dist
    from PIL import Image, ImageColor
    cells, poses, colors = page.evaluate(
        '[cells, [0,1,2,3,4].map(posePoints), COLORS.map(c=>c.toLowerCase())]')
    keys = dict.fromkeys(p for poly in atoms for p in poly)
    idx = {p: i for i,p in enumerate(keys)}
    if cells != [[idx[p] for p in poly] for poly in atoms]:
        raise ValueError('Wrong polygon data in demo')
    # Compare the directed boundaries, including inner loops, in exact coordinates.
    vertices = list(keys)
    loops = [[vertices[i] for i in loop] for loop in page.evaluate('contours')]
    if outline(atoms, keys) != outline(loops, keys):
        raise ValueError('The rendered contours do not trace the prototype')
    for j, pts in enumerate(poses):
        action = ACTIONS[j % 4]
        if len(pts) != len(keys) or any(
                dist(pt, [x/500 for x in position(action(p))]) > 1e-12
                for p,pt in zip(keys,pts)):
            raise ValueError(f'Wrong demo pose at stop {j}')
    # Independently sample the rotations between stops in camera coordinates.
    from cmath import exp
    from math import cos
    center = complex(*position((0, 0, 0, 2))) / 500
    for j in range(1, 32):
        if j % 8 == 0:
            continue
        t = j/8
        angle = min(max(0, t-1), 1, 4-t) * 4*pi/5
        flip = pi * (max(0, 1-t) - min(1, max(0, t-2)))
        pts = page.evaluate('t=>posePoints(t)', t)
        for key,pt in zip(keys,pts,strict=True):
            w = complex(*position(key))/500
            w = center + (w-center)*exp(-1j*angle)
            scale = 1/(1+w.real*sin(flip)/5)
            if dist(pt, (w.real*cos(flip)*scale, w.imag*scale)) > 1e-12:
                raise ValueError(f'Wrong rigid motion at t={t}')
    for name in SVG[:3]:
        svg = ET.parse(work / name)
        for color,i in zip(colors,PATHS):
            path = svg.find(f".//*[@id='p{i}']")
            if path.get('d') != shapes[0][i] or path.get('fill').lower() != color:
                raise ValueError(f'Wrong geometry or fill in {name} at p{i}')
    # Sample each polygon, leaving a few pixels for the white separators.
    with Image.open(work / 'pentagon.png') as im:
        scale = im.width / (1000*sin(2*pi/5))
        for action,color in zip(ACTIONS,colors):
            for poly in atoms:
                pts = [position(action(p)) for p in poly]
                x,y = [sum(vs)/len(poly) for vs in zip(*pts)]
                if min(abs((u-x)*(b-y)-(v-y)*(a-x))/dist((a,b),(u,v))
                       for (a,b),(u,v) in v.edges(pts))*scale < 6:
                    continue
                pixel = im.getpixel((int(im.width/2+x*scale), int((500+y)*scale)))
                if pixel[:3] != ImageColor.getrgb(color):
                    raise ValueError('PNG color mismatch')


def proof(work, atoms):
    """Rebuild with the pinned Mathlib dependencies and inspect the checked module."""
    for name in ('gen_data.py', 'verify.py', 'lean-toolchain', 'lake-manifest.json',
                 'lakefile.toml', 'Pentagon.lean'):
        shutil.copy(ROOT / name, work)
    (work / 'Pentagon').mkdir()
    for f in (ROOT / 'Pentagon').glob('*.lean'):
        if f.name != 'Data.lean':
            shutil.copy(f, work / 'Pentagon')
    subprocess.run([sys.executable, '-B', 'gen_data.py'], cwd=work, check=True)
    packages = ROOT / '.lake/packages'
    if not (packages / 'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
        subprocess.run(['lake','exe','cache','get'], cwd=ROOT, check=True)
    (work / '.lake').mkdir()
    (work / '.lake/packages').symlink_to(packages, target_is_directory=True)
    subprocess.run(['lake','build','Pentagon'], cwd=work, check=True,
                   env={**os.environ, 'LEAN_NUM_THREADS':'2'})
    check = (ROOT / 'tools/Check.lean').read_text()
    out = subprocess.check_output(['lake','env','lean','--stdin'], input=check, cwd=work, text=True)
    found = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    if len(found) != check.count('#print axioms') or any(
            set(row.split(', ')) - {'propext','Quot.sound','Classical.choice'} for row in found):
        raise ValueError('Check the Lean dependencies:\n' + out[-1000:])
    for line in out.splitlines():
        if "depends on axioms:" in line:
            print(line)
    expect = [[n for p in poly for n in action(p)] for action in ACTIONS for poly in atoms]
    rows = [list(map(int,s.split())) for s in out.splitlines() if re.fullmatch(r'[-0-9 ]+', s)]
    if rows != expect:
        raise ValueError('Lean and demo coordinates differ')
    print('Lean checked. All four lists of transformed vertices match.')


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('source', nargs='?', type=Path, default=ROOT / 'prototype.txt')
    path = args.parse_args().source
    atoms = v.read_atoms(path)
    ncells, pairs, branches = v.verify(atoms)
    print(f'{ncells} convex cells, {pairs} pairs, {branches} components per part.', flush=True)
    with tempfile.TemporaryDirectory(dir=ROOT, prefix='.update-') as tmp:
        work = Path(tmp)
        render(work, atoms)
        proof(work, atoms)
        # Keep Lean imports in sync even on the second and later updates.
        built = [f.relative_to(work) for f in (work / '.lake/build').rglob('*') if f.is_file()]
        install(work, (*SVG, 'pentagon.png', 'pentagon.webp', 'demo.html',
                       'Pentagon/Data.lean', 'prototype.txt', *built))
    print('Local drawings, demo and proof updated.')


if __name__ == '__main__':
    main()
