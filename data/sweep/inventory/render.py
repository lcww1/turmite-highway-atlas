"""Optional browser smoke tests and PNG rendering. Requires Playwright Chromium."""
from playwright.sync_api import sync_playwright
from pathlib import Path
import sys,json
out,work=[Path(k).resolve()for k in sys.argv[1:]]
with sync_playwright()as p:
    browser=p.chromium.launch(headless=True)
    page=browser.new_page()
    errors=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    for name,height in [('giant-margins',1210),('third-giant',1050)]:
        page.set_viewport_size(dict(width=1460,height=height))
        page.goto((out/(name+'.svg')).as_uri())
        page.evaluate('document.fonts.ready')
        page.screenshot(path=out/(name+'.png'))
        overlap=page.evaluate('''[...document.querySelectorAll('text')].filter(e=>e.getBoundingClientRect().right>1460).map(e=>e.textContent)''')
        assert not overlap,overlap
    for width in (1240,390):
        page.set_viewport_size(dict(width=width,height=1120))
        page.goto((out/'explorer.html').as_uri())
        assert page.locator('#case').is_hidden()
        assert page.evaluate('document.body.scrollWidth')<=width
        page.screenshot(path=work/f'overview{width}.png',full_page=True)
        page.locator('#number').fill('79546')
        page.locator('#go').click()
        page.locator('#restart').click()
        assert page.locator('#clock').inner_text().startswith('0 /')
        page.locator('#next').click()
        assert page.locator('#clock').inner_text().startswith('1 /')
        page.locator('#play').click()
        page.wait_for_function('Number(document.getElementById("time").value)>2')
        page.locator('#play').click()
        with page.expect_download()as d:
            page.locator('#download').click()
        data=json.loads(d.value.path().read_text())
        assert data['word']=='LLRLRRL' and data['source']=='Construction 79546'
        page.locator('#known').click()
        for n,count in [(7,81),(8,82),(9,83),(10,83),(11,83)]:
            page.locator('#word').select_option(index=n-7)
            assert page.locator('#case option').count()==count
            page.locator('#case').select_option(index=count-1)
            assert page.evaluate('document.body.scrollWidth')<=width
        assert not page.locator('#error').inner_text()
        print('Desktop or mobile width',width,'passed.')
    assert not errors,errors
    browser.close()
