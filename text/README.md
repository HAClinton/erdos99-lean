# The written proof

`PROOF_FINAL.md` is a proof of the theorem in ordinary mathematical prose, 3,231 lines, with two computer-assisted certificates: A.1 (the waves) and A.4 (the walls). These aren't the "two finite certificates" of the Lean proof, which are the two halves, Table R and Table A, of its counterpart to A.1. It is a working text of this project, not a paper. A paper is being written.
It is given here unchanged, because this is the file that was time-stamped
(SHA-256 `e4ef966772d58495fdb0a14667cf4c38262b293d0fc99854034eb97786494e91`). Two AI sessions read the same text without one clause, which was then added at the request of one of them (see below).

**The Lean proof doesn't rest on this text.** If the two ever disagree, the Lean proof is the one to trust.

## What is out of date in it

- **The status paragraph at the head of PROOF_FINAL.md is out of date.** Since it was written, two separate AI sessions of this project have each read the whole text. One found no error; the other asked for one missing condition in formula (9.21), which this file already contains.
  Both were models of the same maker as the authors of the text. No mathematician has read it. The text itself is not Lean-checked: Lean checks the theorem, by a proof that differs from this one in places. "Weakest places", at its end, says in the same way that no independent reader has read this version; that too is
  the state before these two readings. The list of risks there is still the best place to start for anyone who wants to test the text.
- **"None of it is checked in Lean"** (Appendix A) was true when it was written. The Lean proof has its own certificates and its own lists of walls: version 1.0.0 for the same two tables of waves (Table R and Table A), versions 1.1.0 and 1.2.0 for two other, smaller tables with the bound .198 in place of .2044. The C++ and Python programs here are not Lean-checked.
- **"The authors"** of the text are AI systems working for this project; see section 8 of the [README](../README.md) at the top.

## Corrections found since

Eight places need more than another wording. They were found while the paper was written. A further AI session, which had no part in the text, has checked corrections 1 to 4 and found them right; no mathematician has. Corrections 7 and 8 were found by another such session, which read the whole paper; nobody else has read them. No statement was found false. One proof leaves out a case (2.), four leave out a reason (1., 3., 7., 8.), one sentence of an introductory paragraph says the
opposite of what is proved (4.), and what the text says about the programs goes too far in two points (5., 6.). The file itself stays as it is.

1. **Line 1796, proof of Lemma 5.6** (a point z of V_l and a point r of type (B)). *Missing:* why the distance is at least 8 also for the points of V_l far below the rim; the reason given holds only at depths ≤ T\* + 3. *Mended:* "Let u be the unit vector perpendicular to the end radius of Q_l nearer to r, pointing away from col(Q_l), and f(x) = ⟨x, u⟩ the signed distance of x from the line through this radius (the centre is 0). The numbers S_l, T\* and N\* are fixed before n, and n is large. No point of col(Q_l) has f > 0, so the slide and the opening δ give f(z) ≤ S_l + δ, at every depth of z. If r is within 90° of the end radius, seen from the centre, the bare cells give f(r) ≥ S_l + 9.5 − o(1), as r has depth < T\* + 2. So |z − r| ≥ 9.5 − δ − o(1) ≥ 9. If r is further away, |z − r| ≥ cR."
2. **Line 1797, same proof** (a point p of type (B) and a point q). *Missing:* the case that q is a site of L₀ that lies in no cell. *Mended:* "Suppose |p − q| < 1 and q lies in no cell; n is large, and f is taken as in 1., with p in the place of r. Then q is less than T\* + 3 from the boundary of P, where every point of P that isn't over a window is in a cell; so q is a site of L₀ in col(Q_l) for some l, inside 𝓦_l or not, and f(q) ≤ 0, while f(p) ≥ S_l + 9.5 − o(1) as before (or |p − q| ≥ cR).
   So |p − q| ≥ 9, a contradiction. A site of 𝓦_l outside col(Q_l) at such a depth lies in a bare cell and has f(q) ≤ S_l + δ; it is ≥ 9 away too."
3. **Line 1922, the cost in Lemma 6.4, the case of one term.** *Missing:* what the short steps of the zigzag cost. *Mended:* "With one term and ν_1′ ≠ e_y, there is one step in each period (if ν_1′ = e_y there is none). The long side is the projection of M₀e_x on its direction and the step is the rest, of length M₀ sin∠(ν_1′, e_y) ≤ M₀ε′. No copy meets it, and only a strip of width ≤ 3 along it isn't covered by deep triangles.
   So the steps cost ≤ C(M₀ε′ + 1) in a period, a share ≤ Cε′ + C/M₀, and for M₀ → ∞ this is contained in the term Cε′." Here C is absolute. For the last inequality of the line, ε′ is taken ≤ η; this is allowed, as ε′ is chosen after η and before n and M₀.
4. **Line 2844, the idea before Proposition C6.2.** Its last sentence has the sense reversed; the proof that follows is right. *Mended:* "These lie on or near the opposite arc, so there aren't many more of them than sides over I + π; by C2 there must be more of them than new points. Both together bound how many more sides I can have than I + π."
5. **Line 2647, the controls of the family file.** It says that damaged copies are refused. There are exceptions: a copy for (4, 3) with one point of A left out passes the test (A3), because the count stays the same, and one of the ten copies with a point pushed down is accepted.
   An accepted copy of this kind doesn't make the undamaged list wrong.
6. **Lines 2529, 2627 and 2628, "exact integers" and "integers".** Three of the checking programs (`check_sk263.py`, `own267.py`, `sk280_exact.py`) use floating-point numbers to choose where to look for lattice sites. In `check_sk263.py` floating point also decides which sites count, with a margin of 10⁻¹⁰ on the safe side:
   it can only take too many, and so refuse a good list, never accept a bad one. Every other decision of these three programs is made in integers or fractions, or with bounds on the safe side.
7. **Line 1886, proof of Proposition 6.3.** *Missing:* what ϑ is. *Mended:* "For ϑ we take the number of (6.1): cleanness is used only for the lattice L_{Q_n}, which exists for large n, as N₀ ≤ N_n ≤ D_n/100 then. The number r is chosen below."
8. **Line 2311, "X is 1-separated".** *Missing:* that the other sides of Z are far from the rectangle of a copy. *Mended:* "By the same two estimates a rectangle is at distance ≥ 2 from every side of Z but its own; so in it 'above Z' and 'below Z' mean above and below the line of its own side."

Four smaller points, which change no claim. *Line 570:* c₂ depends on δ and on what is fixed before it, not on δ only; it doesn't depend on R. *Line 1345:* the triangles of 𝒢 are admissible because each of them meets the region of (2.1); the text doesn't say so. *Line 2424:* the bound 2.2δ² is right, but the reason given yields only 3.3δ². With ω the turn by 60°, a_i = ω⁻¹v_{i−1} + ωv_i, and each of the two vertices is off by at most 1.1δ². *Line 2536:* of the eight changed numbers six are lowered and two raised; all eight are refused.

## What its credits lack

- The draft behind Section 1, "Unit triangles in planar sets of least diameter" by Anonymous (December 2026, CC BY 4.0), has a public home: https://github.com/Bruhder101/erdos-99-partial-results, commit `535ca0edd228`. The text names only the place of our own copy.
- The logs of the Factory (E-49, E-50, E-74, E-77, E-78) stand in the repository https://github.com/factory-ahmet-demirbas/erdos99-reduction, which is under the Apache License 2.0. Appendix B.2 says that no licence is on file.

## Names in it that a reader can ignore

Names like `CHAIN:TEXT` or `GAINR:BOX` are entries of an internal register of results, "sk" with a number is an internal review, and paths such as `gainreview/REVIEW_SK293.md` or `data/erdos-99/...` are files of the project's workspace. Most of these files aren't published. No proof refers to them. The full list: `INTERNAL_NAMES.tsv`.

## Running the certificates

The programs and data that Appendix A names are in `certificates/`, with their folders as in the workspace. Read a path `data/erdos-99/hoop/...` as `certificates/hoop/...`, and `../codexcore/certificate/...` as `certificates/codexcore/certificate/...`.
They need Python 3 with numpy, and for A.1 a C++ compiler (g++ with OpenMP and libquadmath) on Linux.

**A.4 and A.6** (exact arithmetic, a few minutes on an ordinary PC). From the folder `text/certificates/hoop/`:

```
python3 -X utf8 -B e77review/b_ver/verify.py chain/h5/cert_small.json
python3 -X utf8 -B chain/h5/unit_cells.py chain/h5/cert_small.json cert_small_unit.json
python3 -X utf8 -B ownreview/own267.py cert_small_unit.json --procs 5
python3 -X utf8 -B e77review/run_parts.py 20 e77review/check_sk263.py cert_small_unit.json {i} {n}
python3 -X utf8 -B chain/h5/check_families.py wallgap/walls.json
python3 -X utf8 -B chain/h5/final_numbers.py chain/h5/cert_small.json .375 1.0
python3 -X utf8 -B chain/r3/check_walls.py chain/h5/cert_small.json wallgap/walls.json
```

Our outputs lie beside the programs (`..._out.txt`).

**A.1** (interval arithmetic, minutes to hours on several cores). Copy the two tables `R21b.txt`, `A21b.txt` and the program into one folder and use the commands of Appendix A.1. The quickest is `cert2_safe.cpp`, about 7 to 8 minutes a table on 5 cores. A run proves its part if its last line begins with "CLOSED". Our logs lie beside the programs.

**Not contained here:** the finer list of A.4.4 (9 MB, used only for a remark), the programs that searched for the certificates, and the reviews that the text cites.

## The time stamp

`PROOF_FINAL.md.ots` is an [OpenTimestamps](https://opentimestamps.org) receipt for `PROOF_FINAL.md`, made on 23 December 2026. It shows that the file existed by then, not who wrote it. When this folder was made, the receipt was still waiting for its Bitcoin block.
