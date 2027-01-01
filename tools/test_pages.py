"""Browser regression tests. Requires Playwright and Chrome. No server or network needed."""
import csv
from pathlib import Path
import unittest

from playwright.sync_api import expect, sync_playwright

ROOT = Path(__file__).resolve().parents[1]


class AtlasPages(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pw = sync_playwright().start()
        cls.browser = cls.pw.chromium.launch(channel="chrome", headless=True)

    @classmethod
    def tearDownClass(cls):
        cls.browser.close()
        cls.pw.stop()

    def setUp(self):
        self.page = self.browser.new_page(reduced_motion="reduce")
        self.errors = []
        self.page.on("pageerror", lambda e: self.errors.append(str(e)))
        self.page.set_default_timeout(10000)

    def tearDown(self):
        self.page.close()
        self.assertFalse(self.errors)

    def load(self, view):
        self.page.goto(ROOT.as_uri() + "/" + view)
        self.forms = self.page.locator("[data-page-jump]")
        expect(self.forms).to_have_count(2)
        expect(self.forms.first).to_be_visible()

    def jump(self, number, bottom=False):
        form = self.forms.last if bottom else self.forms.first
        field = form.locator("input")
        field.fill(str(number))
        if bottom:
            form.locator("button[type=submit]").click()
        else:
            field.press("Enter")

    def check_page(self, n, last):
        for form in (self.forms.first, self.forms.last):
            expect(form.locator("input")).to_have_value(str(n))
            expect(form.locator("input")).to_have_attribute("max", str(last))
            expect(form.locator("[role=status]")).to_have_text(f"Page {n} of {last}")
            self.assertEqual(form.locator("[data-step='-1']").is_disabled(), n == 1)
            self.assertEqual(form.locator("[data-step='1']").is_disabled(), n == last)

    def test_covers(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='covers.html']").first.click()
        expect(self.page.locator('#answer')).to_have_class('gone')
        self.page.locator('[value="15"]').click()
        expect(self.page.locator('#answer strong')).to_contain_text('1 of 3')
        self.page.locator('#examples button').nth(1).click()
        expect(self.page.locator('#answer')).to_have_class('gone')
        self.page.locator("a[href='paths437.html']").first.click()
        expect(self.page.locator('#body tr')).to_have_count(437)
        self.page.locator('#word').select_option('LLRRLRRRLRLLL')
        expect(self.page.locator('#facts a').first).to_contain_text('NextLength/')
        for name in ('covers', 'paths437'):
            self.page.goto((ROOT / (name+'.html')).as_uri())
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))

    def test_loss(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='loss260.html']").first.click()
        self.page.locator('#two button').nth(1).click()
        expect(self.page.locator('#twooutput')).to_contain_text('western')
        self.page.locator('#two button').nth(2).click()
        expect(self.page.locator('#twooutput')).to_contain_text('No shared')
        self.page.locator("a[href='minima.html']").first.click()
        expect(self.page.locator('#walk option')).to_have_count(18)
        self.page.locator('#tests button').first.click()
        expect(self.page.locator('#verdict')).to_contain_text('Still possible')
        self.page.locator("a[href='paths427.html']").first.click()
        expect(self.page.locator('#body tr')).to_have_count(427)
        self.page.locator('#word').select_option('LLLRRRLLRRRLRLRR')
        expect(self.page.locator('#facts a').first).to_contain_text('ByLength/')
        for name in ('minima', 'loss260', 'paths427'):
            self.page.goto((ROOT / (name+'.html')).as_uri())
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))

    def test_waits(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='residues.html']").first.click()
        expect(self.page.locator('#label')).to_contain_text('4 readings')
        self.page.locator('#period').click()
        expect(self.page.locator('#reason')).to_contain_text('Confirmed')
        self.page.locator("a[href='waits.html']").first.click()
        self.page.locator('#examples button').nth(2).click()
        expect(self.page.locator('#before')).to_have_text('1')
        expect(self.page.locator('#after')).to_have_text('0')
        self.page.locator("a[href='paths418.html']").first.click()
        expect(self.page.locator('#body tr')).to_have_count(418)
        self.page.locator('#word').select_option('LLLLRLLLRRLRRLLL')
        expect(self.page.locator('#facts a').first).to_contain_text('Grouped/')
        for name in ('residues', 'waits', 'paths418'):
            self.page.goto((ROOT / (name+'.html')).as_uri())
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))

    def test_ten(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='peak10.html']").first.click()
        self.page.locator('#cases [value="2674"]').click()
        expect(self.page.locator("#lags")).to_have_text("10")
        self.page.locator('#cases [value="94"]').click()
        expect(self.page.locator("#waiting")).to_contain_text("516")
        self.page.locator("a[href='peak5.html']").first.click()
        expect(self.page.locator("#lags button")).to_have_count(5)
        self.page.locator("a[href='paths403.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(403)
        self.page.locator("#word").select_option("LLRRRLLRLRLLLRR")
        expect(self.page.locator("#facts a").first).to_contain_text("Ten/")
        for name in ("peak10", "peak5", "paths403"):
            self.page.goto((ROOT / (name+".html")).as_uri())
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))

    def test_switch56(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='switch56.html']").first.click()
        expect(self.page.locator("#clock")).to_have_text("62,357,465")
        self.page.locator('#jumps button[data-step="8"]').click()
        expect(self.page.locator("#sum")).to_contain_text("Northeast")
        self.page.locator('#rowjumps button[data-step="77"]').click()
        expect(self.page.locator("#localmessage")).to_contain_text("Two losses")
        for name in ("switch56", "paths368"):
            if name == "paths368":
                self.page.locator("a[href='paths368.html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
        expect(self.page.locator("#body tr")).to_have_count(368)
        self.page.locator("#word").select_option("LLRLRLRRLLLRRL")
        self.assertTrue(self.page.locator("#facts a").first.get_attribute("href").endswith("/Short1600/LLRLRLRRLLLRRL.lean"))

    def test_switch48(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='switch48.html']").first.click()
        expect(self.page.locator("#pick option")).to_have_count(10)
        expect(self.page.locator("#clock")).to_have_text("51,667,423")
        self.page.locator("#next").click()
        expect(self.page.locator("#clock")).to_have_text("52,330,092")
        expect(self.page.locator("#choices button")).to_have_count(31)
        self.page.locator("#choices button").last.click()
        expect(self.page.locator("#compare")).to_contain_text("52,332,729")
        for name in ("switch48", "paths348"):
            if name == "paths348":
                self.page.locator("a[href='paths348.html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
        expect(self.page.locator("#body tr")).to_have_count(348)
        self.page.locator("#word").select_option("LLLLLRRRRRRRLL")
        self.assertTrue(self.page.locator("#facts a").first.get_attribute("href").endswith("/Short1300/LLLLLRRRRRRRLL.lean"))

    def test_ray_losses(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='ray-losses.html']").first.click()
        expect(self.page.locator("#records button")).to_have_count(31)
        expect(self.page.locator("#tile span")).to_have_count(81)
        self.page.locator('[data-jump="-3"]').click()
        expect(self.page.locator("#clock")).to_have_text("Move 459,604")
        expect(self.page.locator("#kind")).to_contain_text("both")
        self.page.locator('[data-jump="-2"]').click()
        expect(self.page.locator("#why")).to_contain_text("54 cells")
        expect(self.page.locator("#kind")).to_contain_text("Only")
        self.page.locator("#records button").last.click()
        expect(self.page.locator("#clock")).to_contain_text("44,072,756")
        for name in ("ray-losses", "paths331"):
            if name == "paths331":
                self.page.locator("a[href='paths331.html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
        expect(self.page.locator("#body tr")).to_have_count(331)
        self.page.locator("#word").select_option("LLLLLLRRLRRRRRLL")
        self.assertTrue(self.page.locator("#facts a").first.get_attribute("href").endswith("/ShortMillion/LLLLLLRRLRRRRRLL.lean"))

    def test_joint_losses(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='joint-losses.html']").first.click()
        expect(self.page.locator("#changes")).to_contain_text("lost together")
        self.page.locator("#sequence button").first.click()
        expect(self.page.locator("#time")).to_contain_text("34,465,559")
        self.page.locator("#sequence button").last.click()
        expect(self.page.locator("#time")).to_contain_text("34,465,562")
        expect(self.page.locator("#body tr")).to_have_count(32)
        for name in ("joint-losses", "paths311"):
            if name == "paths311":
                self.page.locator("a[href='paths311.html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
        expect(self.page.locator("#body tr")).to_have_count(311)
        self.page.locator("#word").select_option("LRLRLRLRRRRRRLLR")
        self.assertTrue(self.page.locator("#facts a").first.get_attribute("href").endswith("/Short700/LRLRLRLRRRRRRLLR.lean"))

    def test_losses(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='corner-losses.html']").first.click()
        expect(self.page.locator("#return")).to_contain_text("1,900,796")
        self.page.locator("#filter").select_option("remote")
        expect(self.page.locator("#events tr")).to_have_count(3)
        self.page.locator("#picks button").last.click()
        expect(self.page.locator("#loss")).to_have_text("29,136,120")
        for name in ("corner-losses", "paths289"):
            if name == "paths289":
                self.page.locator("a[href='paths289.html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
        expect(self.page.locator("#body tr")).to_have_count(289)
        self.page.locator("#word").select_option("LLLLLRLLLLRLLLLL")
        self.assertTrue(self.page.locator("#facts a").first.get_attribute("href").endswith("/Short508/LLLLLRLLLLRLLLLL.lean"))
        self.page.locator("#word").select_option("LLRRRLLLLRRLL")
        self.page.locator("#clear").click()
        expect(self.page.locator("#decision")).to_contain_text("509,045")

    def test_twice_around(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='extreme-visits.html']").first.click()
        expect(self.page.locator("#focus")).to_contain_text("17,276,019")
        self.page.locator("#nextLoss").click()
        self.page.locator("#nextLoss").click()
        expect(self.page.locator("#focus")).to_contain_text("17,276,158")
        self.page.locator("button[data-t='3']").first.click()
        expect(self.page.locator("#time0")).to_have_text("16,329,027")
        for name in ("extreme-visits", "paths264"):
            if name == "paths264":
                self.page.locator("a[href='paths264.html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
        expect(self.page.locator("#body tr")).to_have_count(264)
        self.page.locator("#word").select_option("LLRRRLLLLRRLL")
        self.page.locator("#loss").click()
        expect(self.page.locator("#decision")).to_contain_text("508,773")
        self.page.locator("#clear").click()
        expect(self.page.locator("#decision")).to_contain_text("509,045")
        self.assertTrue(self.page.locator("#facts a").first.get_attribute("href").endswith("/Gap328.lean"))

    def test_corner_history(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='corner-history.html']").first.click()
        expect(self.page.locator("#name")).to_contain_text("Last 72")
        self.page.locator("#walks button").nth(1).click()
        expect(self.page.locator("#readout")).to_contain_text("phase 15")
        self.page.locator("#time").select_option("4")
        expect(self.page.locator("#readout")).to_contain_text("16 departures · phase 0")
        for name in ("corner-history", "drift-lines", "paths237"):
            if name != "corner-history":
                self.page.locator("a[href='" + name + ".html']").first.click()
            for width in (320, 390, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
            if name == "drift-lines":
                expect(self.page.locator(".stripe")).to_have_count(2)
                self.page.locator("#examples button").nth(1).click()
                expect(self.page.locator(".stripe")).to_have_count(3)
                self.page.locator("#copy").uncheck()
                expect(self.page.locator(".stripe")).to_have_count(2)
        expect(self.page.locator("#body tr")).to_have_count(237)
        self.page.locator("#filter").select_option(label="New 19 · 19")
        expect(self.page.locator("#body tr")).to_have_count(19)

    def test_opposite_corners(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='opposite.html']").first.click()
        expect(self.page.locator("#clock")).to_contain_text("143,517")
        self.page.locator("#lags button").last.click()
        expect(self.page.locator("#clock")).to_contain_text("143,653")
        self.page.locator("#words button").nth(1).click()
        expect(self.page.locator("#clock")).to_contain_text("165,804")
        self.page.locator("#words button").nth(2).click()
        expect(self.page.locator("#proof")).to_contain_text("Conditional")
        for name in ("opposite", "site-runs", "paths218"):
            if name != "opposite":
                self.page.locator("a[href='" + name + ".html']").first.click()
            for width in (320, 768, 1200):
                self.page.set_viewport_size({"width": width, "height": 900})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (name, width))
            if name == "site-runs":
                self.page.locator("#examples button").nth(2).click()
                expect(self.page.locator("#windows tr")).to_have_count(7)
                self.page.locator("a[href='opposite.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(218)
        expect(self.page.locator("#facts a").first).to_have_text("Short18/LLLLLRRRLLL.lean")
        self.page.locator("#filter").select_option(label="New 18 · 18")
        expect(self.page.locator("#body tr")).to_have_count(18)

    def test_three_interruptions(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='gap726.html']").first.click()
        expect(self.page.locator("#coords")).to_have_text("(-36, -25)")
        expect(self.page.locator("#result")).to_contain_text("102,012 · Interrupted")
        for i, length in enumerate((5, 2, 3), 1):
            self.page.locator("#choices button").nth(i).click()
            expect(self.page.locator("#verdict")).to_contain_text(f"{length} blocking cells")
        self.page.locator("#choices button").last.click()
        expect(self.page.locator("#result")).to_contain_text("103,465 · Pass")
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)
        self.page.locator("a[href='paths200.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(200)
        expect(self.page.locator("#facts a").first).to_have_text("Short16/LLRRRLRLRRLLLR.lean")
        self.page.locator("#filter").select_option(label="New 16 · 16")
        expect(self.page.locator("#body tr")).to_have_count(16)
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)

    def test_common_recovery(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='marked196.html']").first.click()
        expect(self.page.locator("#coords")).to_have_text("(-8, 28)")
        expect(self.page.locator("#result")).to_contain_text("86,540 · gap")
        self.page.locator("#back").click()
        expect(self.page.locator("#result")).to_contain_text("86,539 · pass")
        for i in (1, 2):
            self.page.locator("#choices button").nth(i).click()
            expect(self.page.locator("#coords")).to_have_text("(-7, 30)")
            expect(self.page.locator("#verdict")).to_contain_text("Phase 4")
        self.page.locator("#choices button").nth(3).click()
        expect(self.page.locator("#result")).to_contain_text("86,874 · pass")
        self.page.locator("#choices button").last.click()
        expect(self.page.locator("#verdict")).to_contain_text("phase 0")
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)
        self.page.locator("a[href='paths184.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(184)
        expect(self.page.locator("#facts a").first).to_have_text("Short30/LLLLLRLLLRLRLLR.lean")
        self.page.locator("#filter").select_option(label="New 30 · 30")
        expect(self.page.locator("#body tr")).to_have_count(30)
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)

    def test_marked_corner(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='return60.html']").first.click()
        expect(self.page.locator("#coords")).to_have_text("(65, 28)")
        expect(self.page.locator("#result")).to_contain_text("560,965 · gap")
        self.page.locator("#choices button").first.click()
        expect(self.page.locator("#result")).to_contain_text("560,965 · pass")
        self.page.locator("#marks button").last.click()
        expect(self.page.locator("#result")).to_contain_text("561,063 · gap")
        self.page.locator("#back").click()
        expect(self.page.locator("#result")).to_contain_text("561,062 · pass")
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)
        self.page.locator("a[href='paths154.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(154)
        expect(self.page.locator("#facts a").first).to_have_text("GapReturn60/LLLLLLRRLRRR.lean")
        self.page.locator("#examples button").nth(1).click()
        expect(self.page.locator("#offset")).to_have_value("4")
        self.page.locator("#filter").select_option(label="New 25 · 25")
        expect(self.page.locator("#body tr")).to_have_count(25)
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)

    def test_return_schedules(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='returns.html']").first.click()
        status = self.page.locator("#bandVerdict")
        expect(status).to_contain_text("257,891")
        expect(status).to_contain_text("Gap")
        self.page.locator("#bandRows button[value='3']").click()
        expect(status).to_contain_text("Pass")
        self.page.locator("#bandRows button[value='11']").click()
        expect(status).to_contain_text("Initial wait")
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)
        self.page.locator("a[href='paths128.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(128)
        expect(self.page.locator("#facts a").first).to_have_text("WrapCases/LLRRLLLRLRR.lean")
        self.page.locator("#examples button").nth(1).click()
        expect(self.page.locator("#facts a").first).to_have_text("WrapCases/LRRRRLRRRLLRRR.lean")
        self.page.locator("#filter").select_option(label="Joint wraps · 2")
        expect(self.page.locator("#body tr")).to_have_count(2)
        for width in (320, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)

    def test_hundred(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='hundred.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(100)
        expect(self.page.locator("#offset")).to_have_value("4")
        self.page.get_by_role("button", name="Pair 362", exact=True).click()
        expect(self.page.locator("#offset")).to_have_value("362")
        self.page.locator("#examples button").last.click()
        expect(self.page.locator("#facts a").first).to_have_text("Short38/LLRRLRLRRLL.lean")
        expect(self.page.locator("#facts a").last).to_have_attribute("href", "index.html#LLRRLRLRRLL")
        expect(self.page.locator("#offset")).to_have_value("32")
        self.page.get_by_role("button", name="Wrap 45", exact=True).click()
        expect(self.page.locator("#balance")).to_contain_text("3 runs")
        self.page.locator("#filter").select_option(label="First 62")
        expect(self.page.locator("#body tr")).to_have_count(62)
        for width in (320, 375, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)

    def test_short62(self):
        self.page.goto((ROOT / "studies.html").as_uri())
        self.page.locator("a[href='short62.html']").first.click()
        expect(self.page.locator("#body tr")).to_have_count(62)
        expect(self.page.locator("#facts a")).to_have_attribute("href", "index.html#LLRRRLRLRLRLLLRL")
        expect(self.page.locator("#decision")).to_have_text("Move 2,508 · fails")
        self.page.locator("#pass").click()
        expect(self.page.locator("#decision")).to_have_text("Move 2,509 · passes")
        self.page.locator("#filter").select_option(label="Immediate · 16")
        expect(self.page.locator("#body tr")).to_have_count(16)
        expect(self.page.locator("#last")).to_be_disabled()
        for width in (320, 375, 768, 1024):
            self.page.set_viewport_size({"width": width, "height": 840})
            self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), width)

    def test_single_right_proof_status(self):
        self.page.goto((ROOT / "exceptions.html").as_uri())
        length = self.page.locator("#length-input")
        status = self.page.locator("#proof-result")
        period = self.page.locator("#period-result")
        for n in (20, 24, 26, 31, 39, 43, 51, 52, 65, 143, 283):
            with self.subTest(n=n):
                length.fill(str(n))
                moves = 80*n - 68 if n in (65, 143, 283) else 56*n - 52
                expect(period).to_contain_text(f"{moves:,} moves")
                expect(status).to_contain_text("Lean")
                if n == 39:
                    expect(status).to_contain_text("least period 2,132 from blank")
                    expect(status).to_contain_text("6,222,103,544")
        for n in (7, 23, 40, 59):
            length.fill(str(n))
            expect(status).to_contain_text("558 still awaiting")

    def test_catalogue(self):
        self.load("index.html#catalogue")
        self.check_page(1, 221)
        self.jump(221)
        self.check_page(221, 221)
        expect(self.page.locator("#list tr")).to_have_count(6)
        self.jump(54, bottom=True)
        self.check_page(54, 221)
        self.page.locator("#previous").click()
        self.check_page(53, 221)
        self.page.locator("#top-next").click()
        self.check_page(54, 221)
        self.page.locator("#order").select_option("word")
        self.check_page(1, 221)
        self.page.locator("#search").fill("X")
        expect(self.forms.first).to_be_hidden()
        self.page.locator("#search").fill("LLRLLR")
        self.assertEqual(self.forms.first.locator("input").input_value(), "1")
        self.page.locator("#search").press("Enter")
        expect(self.page.locator("#rule-name")).to_have_text("LLRLLR")

    def test_seven_late_starts(self):
        import csv
        with (ROOT / "data/late-twelve/records.csv").open() as stream:
            for row in csv.DictReader(stream):
                word = row["rule"]
                with self.subTest(word=word):
                    self.load("index.html#" + word)
                    expect(self.page.locator("#rule-name")).to_have_text(word)
                    expect(self.page.locator("#prior-title")).to_have_text("Previously reported")
                    expect(self.page.locator("#prior-links")).to_contain_text(row["external_word"])
                    expect(self.page.locator("#metrics")).to_contain_text(f"{int(row['full_onset']):,}")
                    expect(self.page.locator("#proof-note")).to_contain_text("numerically")
                    expect(self.page.locator("#shape-page")).to_have_attribute(
                        "href", "shapes/" + row["shape_id"][:20] + ".html")

    def check_radeon(self, view, count):
        import csv
        self.load(f"index.html?view={view}#catalogue")
        expect(self.page.locator("#list tr")).to_have_count(count)
        with (ROOT / f"data/{view}/records.csv").open() as stream:
            for row in csv.DictReader(stream):
                word = row["rule"]
                with self.subTest(word=word):
                    self.load("index.html#" + word)
                    expect(self.page.locator("#rule-name")).to_have_text(word)
                    expect(self.page.locator("#prior-title")).to_have_text("Priority unassessed")
                    expect(self.page.locator("#metrics")).to_contain_text(f"{int(row['full_onset']):,}")
                    links = self.page.locator("#proof-note a")
                    expect(links).to_have_count(2)
                    expect(links.first).to_have_attribute("href", f"data/{view}/records.csv")
                    expect(links.last).to_have_attribute(
                        "href", f"https://github.com/lcww1/turmite-highway-atlas/blob/main/rules/12/{word}.md#check-the-evidence")
                    expect(self.page.locator("#shape-page")).to_have_attribute(
                        "href", "shapes/" + row["shape_id"][:20] + ".html")

    def test_radeon_twelve(self):
        self.check_radeon("radeon-twelve", 20)

    def test_radeon_ten(self):
        self.check_radeon("radeon-ten", 21)

    def test_hundred_billion(self):
        self.load("index.html?view=hundred-billion#catalogue")
        self.check_page(1, 17)
        expect(self.page.locator("#count")).to_contain_text("406")
        self.jump(17)
        expect(self.page.locator("#list tr")).to_have_count(22)
        self.page.goto(ROOT.as_uri() + "/shapes.html?set=hundred-billion#browse")
        expect(self.page.locator("#shape-count")).to_have_text("118 drawings")
        self.page.goto(ROOT.as_uri() + "/frontier.html")
        expect(self.page.locator('tr[data-cohort="Hundred billion"]')).to_have_count(406)
        self.page.locator("#returns summary").click()
        expect(self.page.locator("#returns")).to_contain_text("39 drawings")
        self.load("index.html#LLRLRLRRLLRLLRLL")
        expect(self.page.locator("#metrics")).to_contain_text("99,197,628,566")
        expect(self.page.locator("#proof-note a").first).to_have_attribute(
            "href", "data/frontier/lean/Cases/LLRLRLRRLLRLLRLL.lean")
        self.load("coverage.html#LLRLRLRRLLRLLRLL")
        expect(self.page.locator("#record")).to_contain_text("100-billion-move search")
        expect(self.page.locator("#record")).to_contain_text("99,197,628,566")

    def test_frontier(self):
        self.load("index.html?view=frontier#catalogue")
        self.check_page(1, 52)
        expect(self.page.locator("#count")).to_contain_text("1,244")
        self.load("index.html#LLRRLRLRRLRLLLLL")
        expect(self.page.locator("#proof-note")).to_contain_text("entrance")
        expect(self.page.locator("#trace")).to_have_attribute("href", "data/traces/LLRRLRLRRLRLLLLL.csv")
        self.page.goto(ROOT.as_uri() + "/shapes.html?set=frontier#browse")
        expect(self.page.locator("#shape-count")).to_have_text("375 drawings")
        self.load("coverage.html#LLRRLRLRRLRLLLLL")
        expect(self.page.locator("#record")).to_contain_text("1,000,000,000")
        self.page.goto(ROOT.as_uri() + "/frontier.html")
        expect(self.page.locator("tbody tr")).to_have_count(1244)
        expect(self.page.locator('tr[data-cohort="Ten billion"]')).to_have_count(384)
        self.load("index.html?view=ten-billion#catalogue")
        self.check_page(1, 16)
        expect(self.page.locator("#count")).to_contain_text("384")
        self.page.locator("#campaign").select_option("")
        self.check_page(1, 221)
        self.page.goto(ROOT.as_uri() + "/shapes.html?set=ten-billion#browse")
        expect(self.page.locator("#shape-count")).to_have_text("124 drawings")
        self.load("index.html#LLLLRLLLRRLRRRRL")
        expect(self.page.locator("#metrics")).to_contain_text("9,897,470,641")
        expect(self.page.locator("#proof-note a").first).to_have_attribute(
            "href", "data/frontier/lean/Cases/LLLLRLLLRRLRRRRL.lean")
        self.load("coverage.html#LLLLRLLLRRLRRRRL")
        expect(self.page.locator("#record")).to_contain_text("9,897,637,710")
        expect(self.page.locator("#record")).to_contain_text("1,000,000,000")

    def test_limits(self):
        self.load("coverage.html#browse-rules")
        self.check_page(1, 6)
        self.page.locator("#length").select_option("16")
        self.check_page(1, 1366)
        self.jump(1366, bottom=True)
        self.check_page(1366, 1366)
        expect(self.page.locator("#results-count")).to_contain_text("32,761–32,768")
        for bad in ("", "0", "-1", "1.5", "1367"):
            self.jump(bad)
            expect(self.forms.first.locator("[role=alert]")).to_contain_text("1366")
            expect(self.page.locator("#results-count")).to_contain_text("32,761–32,768")
        self.jump(28)
        self.check_page(28, 1366)
        self.page.locator("#status").select_option("finite")
        with (ROOT / "data/coverage/by-length.csv").open(newline="") as stream:
            finite = int(next(r for r in csv.DictReader(stream) if r["length"] == "16")["finite"])
        last, offset = divmod(finite - 1, 24)
        self.check_page(1, last + 1)
        self.jump(last + 1)
        expect(self.page.locator("#results li")).to_have_count(offset + 1)
        self.page.locator("#status").select_option("report")
        expect(self.forms.first).to_be_hidden()
        self.page.locator("#status").select_option("")
        self.page.locator("#length").select_option("1")
        self.check_page(1, 1)
        expect(self.forms.first.locator("input")).to_be_disabled()

    def test_register(self):
        self.load("open-problems.html")
        self.check_page(1, 7)
        self.jump(7, bottom=True)
        self.check_page(7, 7)
        expect(self.page.locator("tbody tr:visible")).to_have_count(13)
        self.page.locator("[data-length='8']").click()
        self.check_page(1, 4)
        self.jump(4)
        expect(self.page.locator("tbody tr:visible")).to_have_count(10)
        self.page.locator("#clear").click()
        self.page.locator("#state").select_option("settled")
        expect(self.page.locator("tbody tr:visible")).to_have_count(9)
        expect(self.page.locator("#LLLRR")).to_contain_text("Excluded")
        expect(self.page.locator("#LRLRRR")).to_contain_text("Excluded")
        self.page.locator("#state").select_option("open")
        self.jump(7)
        expect(self.page.locator("tbody tr:visible")).to_have_count(4)
        self.page.locator("#clear").click()
        self.page.locator("#spelling").select_option("repeat")
        self.check_page(1, 1)
        expect(self.page.locator("tbody tr:visible")).to_have_count(4)
        self.page.locator("#LRLLRL a[href='#LRL']").click()
        expect(self.page.locator("#LRL")).to_be_visible()
        self.check_page(1, 7)
        self.page.locator("#query").fill("lrllrlrlxxxx")
        expect(self.forms.first).to_be_hidden()
        self.page.locator("#clear").click()
        self.page.locator("#label").select_option("square")
        expect(self.page.locator("tbody tr:visible")).to_have_count(16)
        self.load("open-problems.html#OP-05")
        expect(self.page.locator("#OP-05")).to_have_attribute("open", "")
        self.load("coverage.html#LRLRLRRL")
        self.page.locator("a[href='open-problems.html#LRLRLRRL']").click()
        expect(self.page.locator("#LRLRLRRL")).to_be_visible()
        self.page.locator("#LRLRLRRL th a").click()
        expect(self.page.locator("#record h3")).to_have_text("LRLRLRRL")

    def test_homing(self):
        for word, theta in (("LLLLLLLRLR", "9/10"), ("LLLLLRRLRR", "44/45")):
            self.load("coverage.html#" + word)
            record = self.page.locator("#record")
            expect(record).to_contain_text("Proved non-highway")
            expect(record).to_contain_text("θ = " + theta)
            expect(record).to_contain_text("100,000,000,000")
            expect(record.locator('a[href*="/josh150/homing-ants/"]')).to_have_count(1)
            expect(record.locator('a[href$="/studies/face-parity/atlas"]')).to_have_count(1)
            expect(record.locator('a[href="coverage-notes.html#homing"]')).to_have_count(1)
            expect(record).not_to_contain_text("Proof roster")

    def test_homing_equality(self):
        for word in ("LLLLLLRLR", "LLLLLLRLRL"):
            self.load("coverage.html#" + word)
            record = self.page.locator("#record")
            expect(record).to_contain_text("Proved non-highway")
            expect(record).to_contain_text("θ = 1")
            expect(record).to_contain_text("square-root bound")
            expect(record).to_contain_text("100,000,000,000")
            expect(record.locator('a[href*="/josh150/homing-ants/"]')).to_have_count(1)
            expect(record.locator('a[href$="/studies/face-parity/equality"]')).to_have_count(1)
            expect(record.locator('a[href="coverage-notes.html#homing-equality"]')).to_have_count(1)
        self.load("coverage.html#LLLLLLRRRR")
        expect(self.page.locator("#record")).to_contain_text("Even cyclic runs")
        expect(self.page.locator("#record")).not_to_contain_text("square-root bound")

    def test_face_parity(self):
        for word, rate in (("L" * 9 + "RLR", 12), ("L" * 12 + "RLLR", 16)):
            self.load("coverage.html#" + word)
            record = self.page.locator("#record")
            expect(record).to_contain_text("Proved non-highway")
            expect(record).to_contain_text(f"at least 1/{rate} of every nonempty prefix")
            expect(record.locator('a[href$="/studies/face-parity"]')).to_have_count(1)
            expect(record.locator('a[href="coverage-notes.html#face-parity"]')).to_have_count(1)
            expect(record).not_to_contain_text("Proof roster")
        self.load("coverage.html#LLRLL" + "R" * 10)
        expect(self.page.locator("#record")).to_contain_text("Period 18 moves")
        expect(self.page.locator("#record")).not_to_contain_text("starting room")

    def test_logarithmic(self):
        for w in ("LLLLLRR", "LLLLRRL", "LLLRRLL", "LLLRRL"):
            self.load("coverage.html#" + w)
            record = self.page.locator("#record")
            expect(record).to_contain_text("Proved non-highway")
            expect(record).to_contain_text("Θ(log T)")
            expect(record).to_contain_text("first returns")
            expect(record.locator('a[href$="/studies/delayed"]')).to_have_text(
                "Every valid finite seed and starting pose")
            if w == "LLLRRL":
                expect(record).to_contain_text("Even cyclic runs")
            else:
                expect(record.locator(f'a[href="open-problems.html#{w}"]')).to_have_count(1)
        self.load("coverage.html#LLRRL")
        expect(self.page.locator("#record")).not_to_contain_text("167 blank starts")
        expect(self.page.locator('#record a[href$="/studies/delayed"]')).to_have_count(0)

    def test_four_edges(self):
        self.load("coverage.html#LRRRRRRLLLLLRRLR")
        record = self.page.locator("#record")
        expect(record).to_contain_text("Proved non-highway")
        expect(record).to_contain_text("Compiled Lean checked 99,999,040,109 moves")
        expect(record).to_contain_text("assuming that result")
        expect(record.locator('a[href$="/studies/four-edges"]')).to_have_count(1)

    def test_mirror(self):
        for k in (1, 2, 3):
            self.load("coverage.html#" + "LLLRR" * k)
            record = self.page.locator("#record")
            expect(record).to_contain_text("Proved non-highway")
            expect(record).to_contain_text("Josh Miller")
            expect(record).to_contain_text("Θ(log T)")
            if k > 1:
                expect(record).to_contain_text("Exact repetition")
        self.load("coverage.html#LLRRL")
        expect(self.page.locator("#record")).to_contain_text("Finite evidence only")

    def test_bounds(self):
        self.load("open-problems.html?bound=LRR#short-bounds")
        answer = self.page.locator("#bound-answer")
        expect(answer).to_contain_text("10,017,189,068,801")
        word = self.page.locator("#bound-word")
        period = self.page.locator("#bound-period")
        word.select_option("LRRLRR")
        expect(answer).to_contain_text("10,017,189,068,801")
        period.fill("17179869184")
        expect(answer).to_contain_text("10,000,009,265,153")
        period.fill("23")
        expect(answer).to_contain_text("odd period")
        period.fill("17179869186")
        expect(answer).to_contain_text("outside")
        period.fill("0")
        expect(answer).to_contain_text("positive")
        period.fill("2")
        word.select_option("LLLRR")
        expect(self.page.locator("#cap-seven")).to_be_hidden()
        speed = self.page.locator("#speed-limit")
        for length in ("2", "106", "108", "17179869186"):
            period.fill(length)
            expect(answer).to_contain_text("No onset can work for LLLRR at any positive period")
            expect(speed).to_contain_text("Θ(log T)")
        expect(self.page.locator("#return-limit")).to_contain_text("any chosen age and radius")
        expect(self.page.locator("#trip-link")).to_have_attribute("href", "coverage-notes.html#lllrr-proof")
        word.select_option("LLRRL")
        period.fill("2")
        expect(answer).to_contain_text("No onset")
        expect(speed).to_contain_text("at least 106")
        expect(self.page.locator("#return-limit")).to_contain_text("36 moves old")
        period.fill("106")
        expect(answer).to_contain_text("No onset")
        expect(speed).to_contain_text("diagonal span bound")
        period.fill("108")
        expect(answer).to_contain_text("No onset")
        expect(speed).to_contain_text("Both components")
        period.fill("110")
        expect(answer).to_contain_text("17,179,869,075")
        expect(speed).to_contain_text("exceed 1 in magnitude")
        period.fill("106")
        word.select_option("LRLLRL")
        expect(self.page.locator("#trip-link")).to_have_attribute("href",
            "https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/returns/#LRL")
        expect(self.page.locator("#return-limit")).to_contain_text("48 moves old")
        expect(self.page.locator("#return-limit")).to_contain_text("105,850")
        expect(self.page.locator("#return-limit")).to_contain_text("3,636,021")
        expect(self.page.locator("#return-limit")).to_contain_text("16 columns")
        period.fill("130")
        expect(answer).to_contain_text("No onset")
        expect(speed).to_contain_text("diagonal displacement is impossible")
        period.fill("132")
        expect(speed).to_contain_text("exceed 2 in magnitude")
        cap = self.page.locator("#cap-seven-result")
        expect(cap).to_contain_text("radius at least eight")
        expect(cap).to_contain_text("82 moves")
        expect(cap).to_contain_text("16 active sites")
        expect(cap).to_contain_text("14 per 13 columns")
        expect(cap).to_contain_text("Every 366 gaps")
        expect(cap).to_contain_text("at most 2 crossings")
        expect(cap).to_contain_text("If stock stays at 16, at least 59 per 13")
        expect(cap).to_contain_text("31 per 13 must last exactly two")
        for period_text in ("156", "160", "234", "242"):
            period.fill(period_text)
            expect(cap).to_contain_text("radius at least eight")
        period.fill("164")
        expect(cap).to_contain_text("at most 2")
        period.fill("246")
        expect(cap).to_contain_text("at most 3")
        period.fill("198")
        expect(cap).to_contain_text("radius at least eight")
        expect(speed).to_contain_text("exceed 3 in magnitude")
        word.select_option("LRLL")
        period.fill("114")
        expect(speed).to_contain_text("diagonal displacement is impossible")
        period.fill("116")
        expect(speed).to_contain_text("exceed 2 in magnitude")
        word.select_option("LRR")
        period.fill("58")
        expect(answer).to_contain_text("earlier than")
        period.fill("17179869186")
        expect(answer).to_contain_text("outside")
        expect(speed).to_contain_text("in magnitude")
        self.page.locator('a[data-bound="LRL"]').click()
        expect(word).to_have_value("LRL")

    def test_mobile(self):
        for view in ("index.html#catalogue", "coverage.html#browse-rules", "open-problems.html"):
            self.load(view)
            for width in (320, 375, 480, 768, 960):
                self.page.set_viewport_size({"width": width, "height": 840})
                self.assertTrue(self.page.evaluate("document.body.scrollWidth <= innerWidth"), (view, width))
            self.page.set_viewport_size({"width": 375, "height": 840})
            self.jump(3, bottom=True)
            expect(self.forms.first.locator("input")).to_have_value("3")
            expect(self.forms.first).to_be_in_viewport()

    def test_static(self):
        page = self.browser.new_page(java_script_enabled=False)
        try:
            page.goto((ROOT / "open-problems.html").as_uri())
            expect(page.locator("tbody tr:visible")).to_have_count(157)
            expect(page.locator("[data-page-jump]").first).to_be_hidden()
        finally:
            page.close()


if __name__ == "__main__":
    unittest.main()
