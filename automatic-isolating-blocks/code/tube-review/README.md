# Moving tubes on pinned data

These files support Remark 6.3 of the paper (status of the family certificate for r in [17.5, 19.5]).

- `pinned/tube_rc18.0_h1_2.npz`, `pinned/tube_rc19.0_h1_2.npz`: the integer data of the two moving tubes
  (mesh vertices at scale 2^-30, slice offsets d_k at 2^-24, face coefficients at 2^-34). Their SHA-256 digests are
  recorded in `../continuation-conley/pinned.py`, which refuses any other file.
- `../continuation-conley/pinned.py`: replaces the floating-point rebuild of the mesh by a loader of these files and
  disables every floating-point integration in the checkers. The checkers `injectivite_tube.py`,
  `verif_tube_geom.py` and `verif_tube_faces.py` call it. `verif_tube_geom.py tranches` also checks (H6), the
  coplanarity of each slice.
- `run.sh 18` and `run.sh 19`: replay all exact checks for one centre (about 25 minutes each).
- `logs/pinned_run/`: the outputs of the archived run on pinned data (`compare.txt` compares them with the earlier run). All checks pass for both centres; the 25 result files
  are identical to those of the earlier run on the rebuilt mesh. `mesh_diff_slice75.txt` records the difference
  of a few units of 2^-30 at 36 vertices of slice 75 that a rebuild on another machine produced, which is why the
  data are now pinned.

Some program messages are in French. Python 3.10 or later with `pip install numpy scipy`.
