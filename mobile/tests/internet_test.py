import secrets
from playwright.sync_api import sync_playwright

with sync_playwright() as pw:
    browser = pw.chromium.connect_over_cdp('http://127.0.0.1:9222')
    peers = [browser.new_context() for _ in range(3)]
    try:
        a, b, outsider = [p.new_page() for p in peers]
        key = secrets.token_hex(16)
        for page, token in [(a,key),(outsider,secrets.token_hex(16)),(b,key)]:
            page.goto('http://127.0.0.1:18468/')
            page.evaluate('key => {window.link = mesh(key,location.origin.replace("http","ws")+"/meet",[],x=>window.got=x,n=>window.count=n)}',token)
        for page in [a,b]:
            page.wait_for_function('window.count===1',timeout=12000)
            page.evaluate('link.detach()')
        a.evaluate('link.send({id:"1",text:"Геш"})')
        b.wait_for_function('window.got?.text==="Геш"',timeout=4000)
        assert not outsider.evaluate('window.count || window.got')
        print('Two WebRTC peers exchanged data without signaling; other room isolated')
    finally:
        for ctx in peers: ctx.close()
