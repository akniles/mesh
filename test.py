from pathlib import Path
import sys
from playwright.sync_api import sync_playwright
url=sys.argv[1] if len(sys.argv)>1 else Path('docs/index.html').resolve().as_uri()
with sync_playwright() as w:
 b=w.chromium.connect_over_cdp('http://127.0.0.1:9222');p=b.contexts[0].new_page();p.set_default_timeout(3000)
 try:
  for width in [375,1280]:
   p.set_viewport_size({'width':width,'height':860});p.goto(url);assert 'Mesh' in p.title();assert p.locator('a[download], a[href="https://github.com/akniles/mesh"]').count()==2;p.screenshot(path=f'/tmp/mesh{width}.png')
   for lang in ['en','ru']:
    if lang=='ru':p.click('#lang')
    assert p.locator('html').get_attribute('lang')==lang
    assert p.evaluate('document.documentElement.scrollWidth<=innerWidth')
    for i in [1,2,0]:
     p.click('#step');assert p.locator('#demo').get_attribute('data-state')==str(i)
    print(width,lang,'ok')
 finally:p.close()
