"""Build a portable offline alternative to the Pages site."""
import base64
import subprocess as sp
from pathlib import Path

if sp.check_output(['git', 'status', '--porcelain']):
    raise SystemExit('Commit all changes first')
out = Path('dist')
out.mkdir(exist_ok=True)
bundle = out / 'mesh.bundle'
sp.run(['git', 'bundle', 'create', str(bundle), 'HEAD', 'main'], check=True)
data = base64.b64encode(bundle.read_bytes()).decode('ascii')
source = Path('docs/index.html').read_text()
page = source.replace('href="https://github.com/akniles/mesh"', f'href="data:application/octet-stream;base64,{data}" download="mesh.bundle"').replace('GitHub ↗', 'Git ↓')
assert page.count('download="mesh.bundle"') == 2
(out / 'index.html').write_text(page)
