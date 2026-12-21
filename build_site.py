#!/usr/bin/env python3
"""build_site.py — build the bilingual static web edition of
drewarrowood/kant-critique-of-judgment-ai into ./docs/ for GitHub Pages
(source: main branch, /docs — the same layout as nietzsche-alignment-lectures).

Usage:  python3 build_site.py
Needs:  python3 -m pip install markdown   (tested with Markdown 3.11)

Every source Markdown file is rendered verbatim (no rewording). Relative .md
links are rewritten to the matching .html page. Future chapters are picked up
automatically: when a chapter folder gets its written chapter file, e.g.
01-aesthetik/aesthetik.md, it is rendered as docs/aesthetik.html; each folder's
README.md stub is rendered as docs/<folder>.html.
"""
import html
import os
import re
import sys

try:
    import markdown
except ImportError:
    sys.exit("python-markdown is required: python3 -m pip install markdown")

ROOT = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(ROOT, "docs")
REPO_URL = "https://github.com/drewarrowood/kant-critique-of-judgment-ai"

# (markdown source, output html, nav label DE, nav label EN)
PAGES = [
    ("README.md", "index.html", "Übersicht", "Overview"),
    ("00-vorrede/vorrede.md", "vorrede.html", "Vorrede", "Preface"),
    ("ARCHITEKTONIK.md", "architektonik.html", "Architektonik", "Architectonic"),
    ("RULES.md", "rules.html", "Regeln", "Rules"),
    ("SOURCES.md", "sources.html", "Quellen", "Sources"),
]
CHAPTERS = [
    ("00-vorrede", "vorrede", "Vorrede", "Preface"),
    ("01-aesthetik", "aesthetik", "Ästhetische Urtheilskraft", "Aesthetic Judgment"),
    ("02-teleologie", "teleologie", "Teleologische Urtheilskraft", "Teleological Judgment"),
]

LINKMAP = {}  # repo-relative md path -> html file


def register_chapters():
    extra = []
    for folder, name, de, en in CHAPTERS:
        written = folder + "/" + name + ".md"
        if os.path.exists(os.path.join(ROOT, written)) and written not in LINKMAP:
            LINKMAP[written] = name + ".html"
            extra.append((written, name + ".html"))
        stub = folder + "/README.md"
        if os.path.exists(os.path.join(ROOT, stub)):
            LINKMAP[stub] = folder + ".html"
            extra.append((stub, folder + ".html"))
    return extra


CSS = r"""
:root{--paper:#f6f0e1;--paper2:#efe6d2;--ink:#241c14;--ink2:#4a3d2e;--rule:#b9a67f;--accent:#6b2d1a;--link:#5a2a12}
*{box-sizing:border-box}
html{-webkit-text-size-adjust:100%}
body{margin:0;background:var(--paper);color:var(--ink);
 font-family:"EB Garamond","Palatino Linotype",Palatino,"Book Antiqua",Georgia,"Times New Roman",serif;
 font-size:1.12rem;line-height:1.66;hyphens:auto}
header.site{border-bottom:1px solid var(--rule);background:var(--paper2)}
header.site .wrap{max-width:62rem;margin:0 auto;padding:.9rem 1.2rem .7rem}
.brand{font-variant:small-caps;letter-spacing:.06em;font-size:1.05rem}
.brand a{color:var(--ink);text-decoration:none}
.brand small{display:block;font-variant:normal;letter-spacing:0;font-style:italic;color:var(--ink2);font-size:.9rem}
nav.site{margin-top:.45rem;display:flex;flex-wrap:wrap;gap:.25rem .9rem;font-size:.98rem}
nav.site a{color:var(--link);text-decoration:none;border-bottom:1px solid transparent}
nav.site a:hover,nav.site a[aria-current]{border-bottom-color:var(--accent)}
nav.site a[aria-current]{color:var(--accent)}
main{max-width:46rem;margin:0 auto;padding:1.6rem 1.2rem 3rem}
h1,h2,h3,h4{line-height:1.25;font-weight:600;color:var(--ink)}
h1{font-size:1.9rem;margin:1.2rem 0 .8rem;text-align:center}
h2{font-size:1.4rem;margin:2.2rem 0 .7rem;border-bottom:1px solid var(--rule);padding-bottom:.2rem}
h3{font-size:1.18rem;margin:1.7rem 0 .5rem}
h1 .anchor,h2 .anchor,h3 .anchor{color:var(--rule);text-decoration:none;font-size:.8em;margin-left:.4em;opacity:0}
h1:hover .anchor,h2:hover .anchor,h3:hover .anchor{opacity:1}
p{margin:.75rem 0}
a{color:var(--link)}
hr{border:0;text-align:center;margin:2.2rem 0}
hr::after{content:"\2766";color:var(--rule);font-size:1.2rem}
pre{background:var(--paper2);border:1px solid var(--rule);padding:.7rem .9rem;overflow-x:auto;-webkit-overflow-scrolling:touch;line-height:1.4;margin:1rem 0}
pre code{background:none;padding:0;font-size:.84rem;white-space:pre;overflow-wrap:normal}
code{font-family:"SFMono-Regular",Consolas,"Liberation Mono",Menlo,monospace;font-size:.86em;background:var(--paper2);padding:.05em .3em;border-radius:3px;overflow-wrap:anywhere}
.tablewrap{overflow-x:auto;-webkit-overflow-scrolling:touch;margin:1rem 0}
table{border-collapse:collapse;width:100%;font-size:.95rem;line-height:1.45}
th,td{border:1px solid var(--rule);padding:.4rem .55rem;vertical-align:top;text-align:left}
th{background:var(--paper2)}
ul,ol{padding-left:1.5rem}
li{margin:.3rem 0}
.toc{border:1px solid var(--rule);background:var(--paper2);padding:.6rem 1rem;margin:1.2rem 0 1.8rem;font-size:.98rem}
.toc strong{font-variant:small-caps;letter-spacing:.05em}
.toc .cols{display:grid;grid-template-columns:1fr 1fr;gap:0 2rem}
.toc ol{margin:.3rem 0}
.cards{display:grid;grid-template-columns:repeat(auto-fit,minmax(15rem,1fr));gap:.9rem;margin:1.4rem 0 2rem;padding:0;list-style:none}
.cards li{margin:0}
.cards a{display:block;border:1px solid var(--rule);background:var(--paper2);padding:.9rem 1rem;text-decoration:none;color:var(--ink);height:100%}
.cards a:hover{border-color:var(--accent)}
.cards .t{font-variant:small-caps;letter-spacing:.05em;font-size:1.15rem;color:var(--accent)}
.cards .d{display:block;font-size:.95rem;color:var(--ink2);margin-top:.2rem}
footer.site{border-top:1px solid var(--rule);color:var(--ink2);font-size:.9rem;text-align:center;padding:1.2rem}
@media (max-width:40rem){
 body{font-size:1.04rem;line-height:1.6}
 main{padding:1.1rem .95rem 2.4rem}
 h1{font-size:1.5rem}h2{font-size:1.25rem}h3{font-size:1.1rem}
 .toc .cols{grid-template-columns:1fr}
 table{font-size:.88rem}
 table{min-width:34rem}
}
@media print{header.site nav,.toc{display:none}body{background:#fff}}
"""


def slugify(text, used):
    t = html.unescape(re.sub(r"<[^>]+>", "", text)).lower()
    m = re.match(r"\s*§\s*(\d+)", t)
    if m:
        base = "p" + m.group(1)
    else:
        t = t.replace("ä", "ae").replace("ö", "oe").replace("ü", "ue").replace("ß", "ss")
        base = re.sub(r"[^a-z0-9]+", "-", t).strip("-") or "abschnitt"
    s, n = base, 2
    while s in used:
        s, n = f"{base}-{n}", n + 1
    used.add(s)
    return s


def add_heading_ids(body):
    used, heads = set(), []

    def rep(m):
        lvl, attrs, inner = m.group(1), m.group(2), m.group(3)
        hid = slugify(inner, used)
        heads.append((int(lvl), hid, inner))
        return f'<h{lvl}{attrs} id="{hid}">{inner}<a class="anchor" href="#{hid}" aria-hidden="true">¶</a></h{lvl}>'

    body = re.sub(r"<h([1-4])([^>]*)>(.*?)</h\1>", rep, body, flags=re.S)
    return body, heads


def rewrite_links(body, src_rel):
    src_dir = os.path.dirname(src_rel)

    def rep(m):
        href = m.group(1)
        if re.match(r"^(https?:|mailto:|#)", href):
            return m.group(0)
        path, _, frag = href.partition("#")
        target = os.path.normpath(os.path.join(src_dir, path)).replace(os.sep, "/")
        if target in LINKMAP:
            return f'href="{LINKMAP[target]}{"#" + frag if frag else ""}"'
        if os.path.exists(os.path.join(ROOT, target)):
            return f'href="{REPO_URL}/blob/main/{target}{"#" + frag if frag else ""}"'
        return m.group(0)

    body = re.sub(r'href="([^"]+)"', rep, body)
    return body.replace("<table>", '<div class="tablewrap"><table>').replace("</table>", "</table></div>")


def page(title, body, current, extra_top=""):
    nav = []
    for out, de, en in [(o, d, e) for _, o, d, e in PAGES]:
        cur = ' aria-current="page"' if out == current else ""
        nav.append(f'<a href="{out}"{cur}>{html.escape(de)} · {html.escape(en)}</a>')
    nav.append(f'<a href="{REPO_URL}">GitHub</a>')
    return f"""<!DOCTYPE html>
<html lang="de">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(title)}</title>
<meta name="description" content="Kritik der Urtheilskraft für künstliche Intelligenz / Critique of Judgment for AI">
<link rel="stylesheet" href="style.css">
</head>
<body>
<header class="site"><div class="wrap">
<div class="brand"><a href="index.html">Kritik der Urtheilskraft für künstliche Intelligenz</a><small>Critique of Judgment for AI · Immanuel Kant · 9 of Wands · Strength</small></div>
<nav class="site" aria-label="Inhalt / Contents">{"".join(nav)}</nav>
</div></header>
<main>
{extra_top}
{body}
</main>
<footer class="site">Deutsch zuerst · English beneath · Belegte Anführungen nach der Akademie-Ausgabe / Located citations by the Akademie edition<br><a href="{REPO_URL}">drewarrowood/kant-critique-of-judgment-ai</a></footer>
</body>
</html>
"""


def title_of(md_text, fallback):
    for line in md_text.splitlines():
        if line.startswith("# "):
            return line[2:].strip().replace("*", "")
    return fallback


def toc_html(heads):
    groups, cur = [], []
    last = 0
    for lvl, hid, inner in heads:
        m = re.match(r"\s*§\s*(\d+)", html.unescape(re.sub(r"<[^>]+>", "", inner)))
        if not m:
            continue
        n = int(m.group(1))
        if n <= last and cur:
            groups.append(cur)
            cur = []
        cur.append((hid, inner))
        last = n
    if cur:
        groups.append(cur)
    if not groups:
        return ""
    cols = "".join("<ol>" + "".join(f'<li><a href="#{h}">{x}</a></li>' for h, x in g) + "</ol>" for g in groups)
    return '<div class="toc"><strong>Inhalt · Contents</strong><div class="cols">' + cols + "</div></div>"


def cards_html():
    items = [
        ("vorrede.html", "Vorrede", "Preface", "§§ 1–6 · Die Kluft zwischen Natur und Freiheit, bestimmende und reflectirende Urtheilskraft · The gulf between nature and freedom, determining and reflective judgment"),
        ("aesthetik.html", "Ästhetische Urtheilskraft", "Aesthetic Judgment", "§§ 1–7 · Interesseloses Wohlgefallen, Zweckmäßigkeit ohne Zweck, das Erhabene, Genie · Disinterested pleasure, purposiveness without purpose, the sublime, genius"),
        ("teleologie.html", "Teleologische Urtheilskraft", "Teleological Judgment", "§§ 1–6 · Naturzweck, Uhr und Maschine, regulativ und constitutiv · Natural purpose, watch and machine, regulative and constitutive"),
        ("architektonik.html", "Architektonik", "Architectonic", "Bauplan aller Haupttheile der Kritik, bezogen auf die künstliche Intelligenz · Blueprint of every main division related to AI"),
        ("rules.html", "Regeln", "Rules", "Bindende kritische Regeln und Prüfliste vor jedem Commit · Binding critical rules and pre-commit checklist"),
        ("sources.html", "Quellen", "Sources", "Geprüftes Quellenverzeichniß, Ankerstellen, NOT YET FETCHED · Verified source ledger, anchors, NOT YET FETCHED"),
        (REPO_URL, "Repositorium", "Repository", "Quelltext auf GitHub · Source on GitHub"),
    ]
    lis = "".join(f'<li><a href="{h}"><span class="t">{html.escape(d)} · {html.escape(e)}</span><span class="d">{html.escape(desc)}</span></a></li>' for h, d, e, desc in items)
    ch = []
    for folder, name, de, en in CHAPTERS:
        stub_out = LINKMAP.get(folder + "/README.md")
        if stub_out:
            ch.append(f'<li><a href="{stub_out}"><span class="t">{folder}</span><span class="d">{html.escape(de)} · {html.escape(en)}</span></a></li>')
    return f'<ul class="cards">{lis}</ul>' + ('<ul class="cards">' + "".join(ch) + "</ul>" if ch else "")


def render(src_rel, out):
    md_text = open(os.path.join(ROOT, src_rel), encoding="utf-8").read()
    body = markdown.markdown(md_text, extensions=["tables", "sane_lists", "fenced_code"], output_format="html")
    body, heads = add_heading_ids(body)
    body = rewrite_links(body, src_rel)
    top = ""
    if out == "index.html":
        top += cards_html()
    if out in ("vorrede.html", "aesthetik.html", "teleologie.html"):
        top += toc_html(heads)
    with open(os.path.join(OUT, out), "w", encoding="utf-8") as fh:
        fh.write(page(title_of(md_text, out), body, out, top))


def main():
    os.makedirs(OUT, exist_ok=True)
    for src, out, _, _ in PAGES:
        LINKMAP[src] = out
    extra = register_chapters()
    with open(os.path.join(OUT, "style.css"), "w", encoding="utf-8") as fh:
        fh.write(CSS.strip() + "\n")
    open(os.path.join(OUT, ".nojekyll"), "w").close()
    built = []
    for src, out, _, _ in PAGES:
        render(src, out)
        built.append(out)
    for src, out in extra:
        if out not in built:
            render(src, out)
            built.append(out)
    print("built:", ", ".join(built))


if __name__ == "__main__":
    main()
