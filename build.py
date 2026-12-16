"""Package the page, its photos and a cloneable public Git bundle for offline use."""
import base64
import subprocess as sp
from pathlib import Path

sp.run(['python3', 'budget.py'], check=True)
if sp.check_output(['git', 'status', '--porcelain']):
    raise SystemExit('Commit all changes first')
out = Path('dist')
out.mkdir(exist_ok=True)
bundle = out / 'mesh.bundle'
sp.run(['git', 'bundle', 'create', str(bundle), 'HEAD', 'main'], check=True)
data = base64.b64encode(bundle.read_bytes()).decode('ascii')
page = Path('docs/index.html').read_text().replace('href="how.html"','href="https://akniles.github.io/mesh/how.html"')
for photo in Path('docs').glob('*.webp'):
    image = base64.b64encode(photo.read_bytes()).decode('ascii')
    page = page.replace(f'src="{photo.name}"', f'src="data:image/webp;base64,{image}"')
page = page.replace('href="https://github.com/akniles/mesh"', f'href="data:application/octet-stream;base64,{data}" download="mesh.bundle"').replace('GitHub ↗', 'Download repo ↓')
assert page.count('download="mesh.bundle"') == 1
(out / 'index.html').write_text(page)
