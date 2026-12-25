# segments/ — computer-assisted part of Section 8 (explicit late phase and certified tubes)

- `check_cert.py CERT.npz` replays one certificate of Theorem 8.9 (ball arithmetic, python-flint/Arb, 200 bits).
  Rigorous part: `check_cert.py`, `segcert.py`, `gate.py`, `tetra.py`, `certio.py`, `late_strict.py`, `ia.py`.
  Design only (floating point, not part of the proof): `build.py`, `driver.py`, `mc_check.py`.
- `late_strict.py` checks the conditions (C0)–(C6) of Theorem 8.4 (outward-rounded interval arithmetic). Since
  18 Dec 2026 it rejects p outside {±1}^N and w with a non-positive entry (finding 2 of `referee-late/RAPPORT.md`).
- Certificates `cert_A1.npz` … `cert_A4.npz` (76 MB in all) are not in this folder. They are kept bit for bit in
  `~/recherche/pistes/B-segments/certificats/` (A4 split in `cert_A4.npz.part00`, `.part01`: `cat` them to rejoin).
  Hashes: `sha256.json` (keys `certs/...`). Replay: put them in `certs/` next to these files and run
  `python check_cert.py certs/cert_A1.npz` (python 3, numpy, scipy, mpmath, python-flint 0.9).
- `summary_replay2.json`: replay of the four certificates after the change of `late_strict.py` (all accepted,
  40 to 90 s each). `summary_table.json`: the data of Table 1.
- `referee-late/`, `referee-tubes/`: the two AI review reports and their test scripts.
