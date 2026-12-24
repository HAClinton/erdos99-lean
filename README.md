# Erdős Problem 99 for all large n: a Lean proof

Hunter Clinton, Independent researcher (ORCID [0009-0004-5873-7053](https://orcid.org/0009-0004-5873-7053))

Archived copy: https://doi.org/10.5281/zenodo.25584421

**The question.** Take n points in the plane, no two closer than distance 1, spread as little as possible: their diameter (the largest
distance between two of them) is the least that n such points can have. Must three of the points form an equilateral triangle of side 1?
Paul Erdős asked this for all sufficiently large n ([erdosproblems.com/99](https://www.erdosproblems.com/99)).

**The result.** Yes, for all sufficiently large n. This repository holds a proof in the proof assistant Lean 4. Lean's kernel, the small program that
checks every step, has accepted it in one complete build of this project's 1,378 files from source, on top of the compiled Mathlib. So the theorem is *Lean-checked*.

**What is not claimed.**

- No explicit number: the proof says that some N exists, and gives no value for it. It says nothing about any particular n.
- No second checker has accepted the whole proof yet. A second type checker, nanoda, written in Rust and sharing no code with Lean's kernel, accepts the proof that Erdős 99 follows from the two finite certificates (theorem `erdos_99_of_certificates` with everything it rests on, 86,858 declarations, Mathlib's part included). It has not checked the two certificates themselves, so it has not accepted the final theorem. That part was begun on 23 December 2026 and is paused: 402 of its 37,970 heavy checks are done, none of them refused.
- No journal has refereed this work. No mathematician has reviewed it.

## 1. The statement

In words:

> There is a number N such that the following holds for every n ≥ N. Let A be a set of n points of the plane, any two at distance at least 1 and some two at
> distance exactly 1. Suppose that no set of n points with the same two properties has a smaller diameter. Then A contains three points whose
> three mutual distances are all exactly 1.

It speaks of *every* such optimal set A, not only of one of them.

In Lean the statement isn't ours. It is the one written for this problem in Google DeepMind's
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (file `FormalConjectures/ErdosProblems/99.lean`, commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`), where it stands as an open question, without a proof:

```lean
theorem erdos_99 :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → HasMinDist1 A →
      (IsMinOn (fun B: Finset ℝ² => diam (B : Set ℝ²)) {B : Finset ℝ² | B.card = n ∧ HasMinDist1 B} A) →
      ∃ᵉ (p ∈ A) (q ∈ A) (r ∈ A), FormsEquilateralTriangle p q r
```

`∀ᶠ n in Filter.atTop` means "for all n from some number on". `HasMinDist1 A` says that any two points of A are at distance at least 1 and that some two are at
distance exactly 1. The theorem of this repository, in [`E99Hoop/Final.lean`](E99Hoop/Final.lean), takes its statement from there word for word:

```lean
theorem erdos_99_final : type_of% @Erdos99.erdos_99 :=
  erdos_99_of_certificates PairCert.certificate_R PairCert.certificate_A
```

Two remarks. For n = 0 and n = 1 no set has two points at distance 1, so the hypothesis is never met; that has no weight, since only large n count. For each n ≥ 2 an optimal
set exists, by compactness, so the statement isn't empty; this remark is an argument by hand and isn't part of the Lean proof.

What the theorem does and doesn't answer. One can also put the question with "at least 1" in place of "exactly 1" for the least distance, as the first lines of this page do. For n ≥ 2 that changes nothing: a set whose least distance is larger than 1 can be shrunk until it is 1, and then has a smaller diameter,
so both versions have the same optimal sets (an argument by hand, not part of the Lean proof). The words "for all sufficiently large n" are needed: for n = 4 the answer is no. Among any four points some three form an angle of at least 90°, so two of the four are at distance at least √2; the unit square attains this
and has no equilateral triangle of side 1. For n between such small cases and the unknown N this work says nothing. It also proves only that there is one triangle; it doesn't say how much of an optimal set looks like a triangular lattice.

## 2. How to check it

You need [elan](https://github.com/leanprover/elan) (Lean's installer), git, about 15 GB of disk and, for the whole build, a machine with much memory.

```
git clone https://github.com/HAClinton/erdos99-lean
cd erdos99-lean
sha256sum -c SHA256SUMS          # optional: are these the files that were checked?
lake exe cache get               # downloads the compiled Mathlib, a few GB
lake build                       # builds everything E99Hoop/Final.lean needs
```

Then put these lines into a file `Check.lean`:

```lean
import E99Hoop.Final
#check @E99Hoop.erdos_99_final
#print axioms E99Hoop.erdos_99_final
example : type_of% @Erdos99.erdos_99 := E99Hoop.erdos_99_final
```

and run `lake env lean Check.lean`. The first command prints the statement of section 1 with its abbreviations written out. The second must print exactly

```
'E99Hoop.erdos_99_final' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three usual axioms of Lean and Mathlib. An unfinished proof would show `sorryAx` here. (The file of formal-conjectures itself holds a `sorry`, since the question is open there.
Only its statement is used, and the line above shows that the `sorry` isn't.)

**Time and memory.** The whole build is heavy. Of the 1,378 Lean files, 773 (89 MB of 100 MB) are the data of two finite certificates, which the kernel checks by computing.

| part | files | time in our build |
|---|---|---|
| everything except the certificates' data: `lake build E99Hoop.Remaining` | 558 | 4,701 s (about 1 h 20 min) |
| the certificates' data, their checking functions and the final theorem | 820 | 16,995 s (about 4 h 45 min) |

That was one machine with 12 cores and 96 GB of memory; added over the files it is about 40 hours of one core. **The largest data files need up to 32 GB each**, and Lake starts several files at once. On a machine
with less memory, limit how many: with `LEAN_NUM_THREADS=2 lake build` two ran at a time in our test. `E99Hoop.Remaining` needs none of the data files. It proves the theorem *from* the two certificates as hypotheses.
The times are for this repository's own files. The first time, Lake also compiles 282 small files of formal-conjectures, which `cache get` doesn't bring; that took about 42 minutes on two cores in our test.
Our own complete build called Lean directly on the same files, with a script of ours. On 23 and 24 December 2026 the whole package was also built through Lake, on Linux with the compiled Mathlib and formal-conjectures we already had, without an error. It was built in parts, the largest data files two at a time; the plain `lake build` at the end found everything in place and exited 0, and the check above printed the three axioms. In another copy the 282 files of formal-conjectures were built from source, without an error. Not tested: one plain `lake build` from an empty folder, `lake exe cache get`, Windows and macOS.

**What you can check in about an hour:** that the statement is the one of formal-conjectures; the hashes; that no file holds `sorry`, `axiom`, `native_decide` or another way round the kernel
(a text search); and, with the compiled Mathlib, a good part of the first line of the table. The certificates take the long run.

## 3. What has been checked so far, and by what

- **One clean build.** All 1,378 files of this repository were compiled from source by Lean 4.33.1 in a folder of their own, in two stages. The file [`SHA256SUMS`](SHA256SUMS) holds the hashes of these 1,378 files, which are the same here byte for byte, and of the package's other 59 files. Mathlib and formal-conjectures were taken in compiled form, not rebuilt.
- **What hasn't been tested:** one plain `lake build` from an empty folder (we built the whole package through Lake, but in parts), the download with `lake exe cache get`, and any system but Linux. Section 2 says more.
- **A second pass of the same kernel.** From the finished build, 36,118 theorems, all those outside the 566 heavy data files, were given to Lean's kernel once more, together with all 42,330 definitions and other constants. All were accepted. Of the heavy
  files, 15 were given to it again as a whole, chosen so that every kind is represented; the other 551 were checked when they were compiled, in our own build and again in the build through Lake.
- **Damage tests.** Every damaged copy we tried was refused: a number changed, a bound lowered, a group of cases left out.
- **A search for ways round the kernel** in all sources (`axiom`, `sorry`, `native_decide`, `implemented_by`, metaprograms and others) found none.
- **The second checker:** nanoda (v0.4.33, commit `7aa17cf6d5ac`), a type checker for Lean written in Rust, which uses its own number library and not GMP. It has accepted `erdos_99_of_certificates` with everything it rests on: 86,858 declarations, exported by lean4export v4.33.0; 518 of the 1,378 files hold what
  that theorem uses. This theorem says that Erdős 99 follows from the two finite certificates. **It is not the final theorem:** nanoda has not checked the two certificates themselves; that part was begun on 23 December 2026 and is paused.

These checks were made within this project, not by independent people. The build was run by the AI session that coordinated the others and also put the last file together. The second pass, the damage tests and the search were made by a separate AI session
that had written none of the Lean files; it was a model of the same maker as those that wrote them. The second checker was written by other people; another AI session of this project ran it. Nobody outside the project has repeated the build yet. If you do, please open an issue, whatever the outcome.

*Corrected on 24 December 2026: the first version of this page said that nanoda's run over the certificates was still running. It had been stopped shortly before the page was published.*

## 4. What one must trust

1. *That the sentence says what is meant.* It is short, and section 1 says it in words.
2. *Lean 4.33.1's kernel.* Everyone who relies on mathematics in Lean relies on it.
3. *Its fast arithmetic on very large whole numbers.* The certificates are checked with eleven built-in functions (addition, subtraction, multiplication, division, remainder, two comparisons, bitwise and, two shifts, power), which the
   library GMP computes, here on numbers of up to some 10⁸ binary digits. This proof leans on them far harder than usual: about 37,970 separate checks.
4. *Three axioms:* propext, Classical.choice, Quot.sound.
5. *Mathlib and formal-conjectures as compiled at the pinned versions.* We used their compiled files as they stand.
6. *The machine:* one rented computer did the build.

One needn't trust Lean's tactics, the programs that found the certificates, their floating-point numbers, or the written proof in `text/`. The kernel checks what those produce, or doesn't need it.

## 5. The idea of the proof

1. Suppose the claim fails for arbitrarily large n. Then for such n there is an optimal set without a unit triangle; choose one with the fewest pairs at distance 1. For large n its pairs at distance 1 are exactly the sides of its convex hull, a polygon with
   all sides of length 1, and every other point lies strictly inside: a "bare hoop".
2. A set with so small a diameter must look like the triangular lattice almost everywhere inside, in one or several directions. A boundary between two directions costs area, and so does a rim that doesn't fit the lattice. Two finite certificates give a lower bound for
   these costs, .2044 per unit of length.
3. Comparing with sets built by hand and by computer shows that a set with several directions, or with a wrong rim, wouldn't be optimal. So one lattice direction fills nearly the whole disk.
4. A round rim meets one lattice at every angle. Near one of these angles a rim of unit sides costs more than another rim that one can build there, which contradicts the optimality.

The Lean proof goes its own way in places; `text/` holds a written proof of the same theorem. The Lean theorem doesn't rest on that text.

## 6. What is where

| folder or file | content |
|---|---|
| `E99Hoop/Final.lean` | the theorem |
| `E99Hoop/Remaining.lean` | the theorem from the two certificates as hypotheses |
| `E99Hoop/SecOne`, `LargeCell`, `Close` | step 1, the reduction to the bare hoop |
| `E99Hoop/Lattice`, `Delaunay`, `Limit`, `Dens` | lattices in a set, limits, costs as densities |
| `E99Hoop/Wave`, `Cert`, `Sound`, `Poly` | the lower bound for the costs: its two certificates (`Cert/Data`), and why they prove it |
| `E99Hoop/Wall` | flat walls and what they cost, with their own lists of data |
| `E99Hoop/Exchange`, `Block`, `Rim`, `RimThirty`, `Corner`, `Cut`, `ShortRun`, `Zigzag`, `Box`, `Price` | the comparisons of steps 3 and 4 |
| `E99Hoop/Interfaces` | the statements that join the parts |
| `Erdos99Lean/` | the basic definitions, and general facts on convex polygons, plane graphs and packings |
| `Reduction/`, `SkeletonChain/` | fifteen files of another project, unchanged but for the line endings; a few files of ours adapt proofs of the same project ([`NOTICE`](NOTICE) lists them) |
| `text/` | the written proof, its certificates and programs, and what to know before reading it: [`text/README.md`](text/README.md) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | the Lean project: Lean 4.33.1, formal-conjectures and Mathlib at fixed commits |

The comments in the Lean files are working notes. They name internal files, runs and reviews of the project that aren't published here. We left them as they are, because the hashes are those of the files that were checked.
A comment at the head of a file may describe an earlier state of the work; only the Lean code counts.

## 7. Sources and credits

- **The statement:** formal-conjectures, Google DeepMind (Apache-2.0).
- **`Reduction/` and `SkeletonChain/`:** [erdos99-reduction](https://github.com/factory-ahmet-demirbas/erdos99-reduction), prepared by AI agents (Factory Droid), which contains and adapts text of
  [Erdos-99-Partial](https://github.com/Naveen18888/Erdos-99-Partial) by Naveen Stewart (both Apache-2.0). A few files of ours adapt proofs of the same project; [`NOTICE`](NOTICE) lists them.
- **The reduction to the bare hoop** follows the draft "Unit triangles in planar sets of least diameter" by Anonymous, December 2026, CC BY 4.0, in the repository
  [Bruhder101/erdos-99-partial-results](https://github.com/Bruhder101/erdos-99-partial-results) (commit `535ca0edd228`). It has been rewritten and changed.
- The written proof's Appendix B names what else was used, among it notes in the archive of C. Davis and contributors ([1337isnot1337/erdos-99](https://github.com/1337isnot1337/erdos-99), commit `ded68be58d3b`) and logs of the Factory project.
- Lean and [Mathlib](https://github.com/leanprover-community/mathlib4).

Details and licences: [`NOTICE`](NOTICE).

## 8. How AI was used

- The mathematics, the Lean code, the certificates and the texts of this repository were produced by AI systems, mainly Anthropic's Claude models, working under the author's direction between 29 November and 23 December 2026.
- OpenAI's Codex, asked by the author, contributed parts of the mathematics that Appendix B of the written proof names, and read most of an earlier version of that proof.
- Google's Gemini was also asked about partial questions during the work. Some of its results were read while the proof was planned; by our records none of them is used in the proof.
- The author chose the problem, set the goals and the rules of checking, decided at the main points, and is responsible for what is published here.
- The author is not a professional mathematician and has not personally checked the mathematics; the claim rests on Lean's kernel, as sections 3 and 4 say.
- No AI system is an author.

## 9. Licence

Our own files are under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)). Anyone may use, change and share them, also commercially, if they keep the licence and the notices and say what they changed; there is no warranty.
[`NOTICE`](NOTICE) says which parts come from others and under which licences.

To cite this work, see [`CITATION.cff`](CITATION.cff).
