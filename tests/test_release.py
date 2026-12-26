"""Validate the distributed papers and the links readers use to reach proofs."""
import hashlib
import json
from pathlib import Path
import re
import tomllib
import unittest
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
PAPERS = ROOT / "papers"
PDFS = {
    "dp/Efficiency_under_DP.pdf",
    "van-trees/FedVanTrees_main.pdf",
    "zcdp/CDP_Cons.pdf",
    "zcdp/Supp_CDP_Cons.pdf",
}


class ReleaseTests(unittest.TestCase):
    def test_dependency_examples_match_the_package(self):
        config = tomllib.loads((ROOT / "lakefile.toml").read_text())
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        self.assertEqual(config["name"], "FormalDP")
        self.assertEqual(config["name"], manifest["name"])
        self.assertIn(config["name"], {lib["name"] for lib in config["lean_lib"]})
        self.assertTrue((ROOT / (config["name"] + ".lean")).is_file())
        snippets = []
        for guide in ("README.md", "README.zh-CN.md"):
            text = (ROOT / guide).read_text()
            toml, = re.findall(r"```toml\n(.*?)```", text, re.S)
            dep, = tomllib.loads(toml)["require"]
            self.assertEqual(dep["name"], config["name"])
            self.assertEqual(dep["git"], "https://github.com/Ezrnest/FormalDP.git")
            self.assertRegex(dep["rev"], r"^[0-9a-f]{40}$")
            snippet, = [s for s in re.findall(r"```lean\n(.*?)```", text, re.S)
                        if s.startswith("import FormalDP.Privacy.ApproximateDP\n")]
            snippets.append((dep, snippet))
        self.assertEqual(*snippets)

    def test_paper_inventory_and_hashes(self):
        actual = {p.relative_to(PAPERS).as_posix() for p in PAPERS.rglob("*")
                  if p.is_file() and p.suffix.lower() == ".pdf"}
        self.assertEqual(actual, PDFS)
        entries = (PAPERS / "SHA256SUMS").read_text().splitlines()
        self.assertEqual(len(entries), len(PDFS))
        hashes = {name: h for h, name in (entry.split("  ", 1) for entry in entries)}
        self.assertEqual(set(hashes), PDFS)
        for name in PDFS:
            path = PAPERS / name
            self.assertFalse(path.is_symlink())
            data = path.read_bytes()
            self.assertTrue(data.startswith(b"%PDF-"))
            self.assertEqual(hashlib.sha256(data).hexdigest(), hashes[name])

    def test_documentation_links(self):
        for doc in ("README.md", "README.zh-CN.md", "papers/README.md",
                    "tools/proof-graph/README.md"):
            path = ROOT / doc
            for href in re.findall(r"\]\(([^)]+)\)", path.read_text()):
                link = urlsplit(href)
                if link.scheme == "https" or link.hostname == "127.0.0.1":
                    continue
                with self.subTest(document=doc, href=href):
                    self.assertFalse(link.scheme or link.netloc or link.path.startswith("/"))
                    target = (path.parent / unquote(link.path)).resolve() if link.path else path
                    target.relative_to(ROOT)
                    self.assertTrue(target.is_file())
                    if target.suffix == ".lean" and link.fragment:
                        self.assertRegex(link.fragment, r"^L[1-9]\d*$")
                        line = target.read_text().splitlines()[int(link.fragment[1:]) - 1]
                        self.assertRegex(line, r"^theorem ")
                    if target.suffix == ".md" and link.fragment:
                        headings = re.findall(r"^#+ (.*)$", target.read_text(), re.M)
                        self.assertIn(unquote(link.fragment), [h.lower().replace(" ", "-") for h in headings])


if __name__ == "__main__":
    unittest.main()
