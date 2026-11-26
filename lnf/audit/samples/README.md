# Frozen experiment samples

## irred_realcfg_sample.tsv

The exact sample universe of the irreducible manuscript's real-CFG
experiment (`lnf/audit/bench_irr_realcfg.py`): one line per selected
procedure CFG, `sha256<TAB>corpus-relative path`, in replay order. The
driver replays exactly these files, verifies each hash, and refuses to run
if any file is missing -- the experiment has no silent dependence on which
corpus files happen to be present. `--resample` regenerates the manifest
(seeded sampler, seed 0, 20--300 edges, 80 files) over the full corpus;
doing so changes the paper's numbers and requires updating the manuscript.

Provenance of the corpus files:

- Exported by IDA v7.0 Freeware (`gengraphs.idc`) as GDL flowcharts, one
  file per procedure, from six binaries: `kernel32.dll`, `user32.dll`,
  `explorer.exe` (Windows system builds of the analysis machine; exact
  binary versions were not recorded at export time -- the topology files
  themselves are the frozen ground truth), `sendmail`, `smbd`, `vsftpd`
  (open-source builds).
- Windows-binary CFGs are referenced through their `*_sanitized`
  directories (topology-only copies: node labels/disassembly and
  virtual-address titles stripped; edge structure untouched), which are
  tracked in the public repository. The sanitizer is
  `graph.sanitize_real_cfgs`. The driver accepts the raw flavor of the
  same export as a fallback (identical topology; the hash check applies
  only to the canonical sanitized file).
- The review artifacts bundle only the redistributable `smbd`/`vsftpd`
  subset; reproducing the frozen sample end-to-end requires a checkout of
  the public repository (all six tracked corpus directories).
