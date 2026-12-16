from pathlib import Path
import sys, re
from playwright.sync_api import sync_playwright
url=sys.argv[1] if len(sys.argv)>1 else Path('docs/index.html').resolve().as_uri()
with sync_playwright() as w:
    page=w.chromium.connect_over_cdp('http://127.0.0.1:9222').contexts[0].new_page()
    try:
        page.goto(url)
        for width,height in [(320,640),(390,844),(768,1024),(1280,800),(1600,900)]:
            page.set_viewport_size(dict(width=width,height=height))
            page.evaluate('document.fonts.ready')
            text=page.locator('body').inner_text()
            assert len(text.split())<=55 and not re.search('[а-яА-Я]',text)
            assert 'profit' in text.lower() and 'messenger' in text.lower()
            assert page.locator('a[download], a[href="https://github.com/akniles/mesh"]').count()>=1
            assert page.evaluate('document.documentElement.scrollWidth <= innerWidth && [...document.images].every(x=>x.naturalWidth)')
            assert page.evaluate('[...document.querySelectorAll("figcaption")].every(c => c.getBoundingClientRect().left >= 0 && c.getBoundingClientRect().right <= innerWidth)')
            page.screenshot(path=f'/tmp/mesh{width}.png',full_page=True)
            print(width, len(text.split()), 'ok')
        if not page.locator('a[download]').count():
            page.click('a[href="how.html"]',timeout=4000)
            for i in [1,2,0]:
                page.click('#step',timeout=4000)
                assert page.locator('#demo').get_attribute('data-state') == str(i)
            page.click('a[href="./index.html"]',timeout=4000)
            assert 'Keep' in page.locator('h1').inner_text()
    finally: page.close()
