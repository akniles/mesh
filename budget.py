"""Limit test code relative to the code of the SDK and the messenger, without the website."""
import re
from pathlib import Path


def check():
    app = tests = 0
    for path in [p for part in ('sdk', 'messenger') for p in Path(part).rglob('*')]:
        if set(path.parts) & {'.git', 'vendor', 'dist', 'node_modules', '.venv', 'coverage'}:
            continue
        if path.suffix not in {'.java','.js', '.ts', '.mjs', '.tsx', '.jsx', '.html', '.css', '.py', '.swift', '.kt'}:
            continue
        is_test = re.search(r'(?:tests?|specs?|__tests__)(?:[./_-]|$)', path.as_posix(), re.I)
        lines = sum(1 for line in path.read_text().splitlines()
                    if line.strip() and not line.lstrip().startswith(('//', '/*', '* ', '<!--', '# ')))
        if is_test:
            tests += lines
        else:
            app += lines
    total = app + tests
    print(f'Test budget: {tests}/{total} ({tests / max(1, total):.2%})')
    if not app or tests * 10 > total:
        raise SystemExit('Test budget exceeded (10%) or app missing')


if __name__ == '__main__':
    check()
