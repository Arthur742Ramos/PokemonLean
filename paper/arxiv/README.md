# arXiv submission package

This folder contains the **de-anonymized preprint version** of the paper for
posting to [arXiv](https://arxiv.org). It is derived from the IEEE Transactions
on Games (ToG) submission source in `../main.tex`.

## What differs from the ToG submission (`../main.tex`)

1. **Real author names.** The anonymized `\author{Author names withheld for
   review}` is replaced with the real author block (names, affiliations, emails).
2. **No revision highlighting.** `\highlightchangesfalse` is set (line 21), so the
   `\revised{}` macro renders changed passages as normal black text instead of blue.
3. **IEEE preprint copyright notice.** A `\thanks{}` first-page footnote states:
   *"This work has been submitted to the IEEE for possible publication. Copyright
   may be transferred without notice, after which this version may no longer be
   accessible."* (Required by IEEE preprint policy while the paper is under review.)

Everything else — content, figures (all inline TikZ/pgfplots, no external image
files), and bibliography — is identical to the submission.

## Files to upload to arXiv

- `main.tex`  — the paper source
- `main.bbl`  — pre-built bibliography (arXiv uses this; you do not need to upload
  `references.bib`, though it is kept here for reference)

There are **no external figure files** — all figures are generated in-document
with TikZ/pgfplots, so the two files above are the complete package. You may zip
`main.tex` + `main.bbl` and upload that, or upload the files directly.

## Build locally

```bash
pdflatex main
bibtex   main
pdflatex main
pdflatex main
```

Produces `main.pdf` (13 pages, letter). Requires the `IEEEtran` class + `IEEEtran`
BibTeX style (both ship with a full TeX Live install; arXiv has them too).

## Recommended arXiv metadata

- **Primary category:** `cs.GT` (Computer Science and Game Theory)
- **Cross-list (suggested):** `cs.LO` (Logic in CS) and/or `cs.AI`
- **License:** arXiv non-exclusive license (do **not** choose CC-BY if you intend
  to transfer copyright to IEEE later; the default arXiv license is compatible).
- **Comments field:** e.g. "Submitted to IEEE Transactions on Games. Verified Lean 4
  artifact available at IEEE DataPort, DOI: 10.21227/vty8-p429."

## Reminders (IEEE + ToG policy)

- Keep the **anonymized** `../main.tex` as the version you upload to the ToG
  (ScholarOne) system — arXiv gets real names, ToG stays double-anonymous.
- **Disclose** the arXiv preprint to the editor if the journal's system asks about
  prior postings (arXiv is the only third-party preprint server ToG approves).
- **After acceptance**, update this arXiv version: replace the "submitted" notice
  with the final IEEE copyright line (`© 20XX IEEE ...`) and add the DOI once known.
