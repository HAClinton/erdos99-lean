# For all large n, an optimal planar set of n points contains a unit triangle

**Status of this text.** A written proof in one piece, in its third version. It is not Lean-checked, it gives no starting size, and it rests on computer-assisted certificates (Appendix A.1 and A.4, with the numbers of A.6). **This text itself has had no independent reader yet.** What has been read: the whole first version, by two readers, each alone; the passages that changed in the second version, by a third; nearly all of Sections 1 to 8 and of Appendices C and D of the second version, piece by piece, by Codex, OpenAI's coding agent, asked by the owner of this project; and a draft of the new end, by one more reader. This version holds the repairs they asked for, and the new end: Section 9 from 9.4 on takes the place of the long Appendix E and of most of the old Section 9. What changed after the second version, above all Section 9 from 9.4 on as it is written out here, only the authors and helpers of theirs have read in its present form. A mark ◇ before a statement says that it, or its proof, is new in this text (list: Appendix B.1a); the last part, "Weakest places", says who has read what and ranks the places to doubt. Names in `this type` that look like `XYZ:ABC`, and file names, are sources and credits, or name certificates (Appendix A); no proof refers to them.

## 0. Statement, notation, plan

### 0.1 The theorem

A set of points in the plane is *1-separated* if all mutual distances are ≥ 1. An *optimum of size n* is a 1-separated set of n points whose diameter is the least among all 1-separated sets of n points.

> **Theorem 0.1.** There is n₂ such that for every n ≥ n₂ every optimum of size n contains three points at mutual distance 1.

(In an optimum the least distance is exactly 1, and it makes no difference whether the competitors are asked to have least distance exactly 1 or at least 1: Section 1.0.) n₂ is not explicit.

### 0.2 Notation used everywhere

- h = √3/2, q₀ = 2/√3, e(t) = (cos t, sin t), v^⊥ = v turned by +90°, ⟨·,·⟩ the scalar product, |·| length, area or number, H¹ length. Angles are in degrees when so marked, otherwise in radians.
- *Unit lattice*: a unit triangular lattice (nearest distance 1) in any position and any direction. Its *direction* is that of a row, an element of Θ = ℝ/(60°)ℤ. d(·,·) = the distance on Θ, in radians. A *coincidence angle* is an angle θ for which a unit lattice and its turn by θ have a common nonzero vector; they are countably many.
- *Unit pair*: a pair at distance exactly 1. *Diametral pair*: at distance diam. *Triangle-free*: no three points at mutual distance 1. *Minimal optimum*: an optimum that is triangle-free and has the fewest unit pairs among the triangle-free optima of its size.
- *Bare hoop*: a finite 1-separated set A whose convex hull F = conv A is a strictly convex polygon with k sides of length 1, whose unit pairs are exactly these k sides, with every vertex of F in a diametral pair. So all other points of A are strictly inside F. D = diam A, R = D/2. The sides of F are the *rim sides*.
- *Admissible triangle*: all sides ≥ 1 and circumradius ≤ 1. Then its sides are ≤ 2, its angles lie in [30°, 120°], its area is ≥ √3/4. **ex(T) = area(T) − √3/4** is its *excess*.
- *Delaunay triangulation* of a finite set Y whose points don't all lie on one line: a triangulation of conv Y with vertex set Y in which no open circumdisk contains a point of Y. There is at least one. (For a locally finite set the definition is the same, with locally finitely many triangles.) For a bare hoop, **Ex(A) = Σ ex(T)** over it. As there are 2|A| − k − 2 triangles,
  Ex(A) = area(F) − (√3/4)(2|A| − k − 2).  (0.1)
- *A unit lattice L fits Y on a set U up to σ with misfit m*: all but at most m points of Y in U are within σ of distinct sites of L (each such point and its site are *partners*), and all but at most m sites of L in U are within σ of a point of Y. For a disk of radius H "with share ε" means m = εH².
- C, c > 0 are absolute constants unless it is said on what they depend. They change from line to line. Decimals are rounded in the safe direction.
- **Constants.** b = .2044; F° = .3540 < √3·b = .35403…; F₁ = .393059; q = .04974. (F alone means a hull, except where a section gives the letter another meaning on the spot: 1.6, 3.2, Section 4, Appendices A, B and D.)

### 0.3 Plan

1. Section 1: if the theorem fails, there are bare hoops A_n that are minimal optima, with D_n → ∞. Appendix C: elementary facts on such hoops: no exchange (C2), admissible triangles (C3), Ex(A) = O(D) (C4), F nearly a disk (C5), evenly spread sides (C6), nearly flat short runs of sides (C7).
2. Section 2: scaled by 1/R_n, a subsequence of the A_n converges to a partition of the unit disk into *classes*, in each of which the lattices that fit A_n have one direction up to O(1/R_n), and the excess, divided by R_n, converges to a measure μ on the closed disk. J is the union of the boundaries between classes, a(α) the density of μ on the circle.
3. Section 3: every boundary between classes, and every piece of the rim, costs at least b per unit of length.
4. Section 4: w(τ), the least cost of a flat wall over a unit lattice that makes the angle τ with the wall; explicit walls bound it from above.
5. Section 5: an exchange. For a class E and a part K of its rim, μ(closed disk) ≤ ∫_K a + ∫ over the rest of the circle of w(tilt of E).
6. Section 6: a ≥ min(w(tilt), F°) almost everywhere on the circle.
7. Sections 7 and 8: so H¹(J) = 0, one class fills the disk.
8. Section 9: one lattice direction meets the round rim at every tilt, so also near 30°. There the rim costs at least c_\* − ε per unit of length (Theorem G), where c_\* is the least cost of a flat unit row over a unit lattice at exactly 30° to it. A flat wall over the same lattice, which needn't carry such a row, costs less than c_\* by a fixed amount at every tilt near, but not equal to, 30° (Lemma X4). So the exchange of Section 5, used once more, gives a contradiction.

**The set the sections speak of.** Wherever the text speaks of the hoops A_n, the excess, the measures, the classes and the densities are those of the points of A_n itself. Points are never added to A_n. (A_n covers its hull in the sense of C3, but need not be saturated; nothing below asks for that.) Other sets occur only as competitors (X in Section 5; also in Section 1, in C2 to C4 and in C6), as flat walls (Sections 4, 6 and 9), and as the general 1-separated sets Y of 2.1 to 2.4, 3.3, 6.4, 6.5, 9.1.0, 9.4 to 9.8, C1 and Appendix D. One such Y is made from A_n: in 9.9 rows of an exact lattice are laid over a stretch of the rim, and Proposition B, a statement on general 1-separated sets, is applied to the union Y of A_n and these rows. What the rows add to the excess is bounded there and taken off again.

---

# 1. The reduction to the bare hoop

Source: the outside draft "Unit triangles in planar sets of least diameter" by Anonymous, December 2026, CC BY 4.0
(`data/erdos-99/hoopreview/outside/erdos99.tex`; licence https://creativecommons.org/licenses/by/4.0/legalcode.en). The proof below is
rewritten and shortened, with changes; the part of the draft on a positive proportion of sizes is not used.

*(Letters of this section only: F is also a density F(s) in 1.6, G a function in Lemma 1.30, w the weight of a cell; q is the number of the vertices of F (Section 1.1), not the constant of 0.2; b is a length in 1.2.5, a density in 1.5.3 and a function of the direction in 1.9. Section 1 uses nothing from the other sections.)*

## 1.0 What is proved, and which reading of the problem it answers

**The problem.** Is it true that, for all large n, every set of n points in the plane that has least distance 1 and, among the sets
of n points with least distance 1, the least diameter, contains three points at mutual distance 1?

**Two readings of "optimum" that agree.** For n ≥ 2 let 𝒮_n be the family of the 1-separated sets of n points and 𝒮′_n ⊂ 𝒮_n the
family of those whose least distance is exactly 1. An *optimum of size n* is a set of least diameter in 𝒮_n. It is the same thing as a
set of least diameter in 𝒮′_n:

- A least diameter D(n) in 𝒮_n exists: fix one point at 0; the labelled 1-separated sets of diameter at most any given bound form a
  compact set, on which the diameter is continuous.
- A set in 𝒮_n with least distance s > 1 and diameter d has the scaled copy of factor 1/s in 𝒮_n, of diameter d/s < d. So a set of
  least diameter in 𝒮_n has least distance exactly 1 and lies in 𝒮′_n.
- Hence the least diameters over 𝒮_n and over 𝒮′_n are equal, and so are the families of sets that attain them.

All optima of size n have the same diameter D(n). It tends to ∞ with n: the open disks of radius 1/2 about the n points are disjoint
and their union has diameter at most D(n) + 1, so its area nπ/4 is at most π(D(n) + 1)²/4 (isodiametric inequality), which gives

  D(n) ≥ √n − 1.  (1.1)

**Theorem 1.1.** There is n₁ such that for every n ≥ n₁ the following holds, with D = D(n).
(a) Every triangle-free optimum X of size n has as convex hull a strictly convex polygon with exactly ⌊πD⌋ sides, all of length 1;
every vertex of it is in a diametral pair of X; its width is at least √(D² − 1) in every direction; and all other points of X lie
strictly inside it.
(b) Every minimal optimum of size n is a bare hoop.

**Corollary 1.2.** Suppose that for some D₀ no bare hoop of diameter ≥ D₀ is a minimal optimum. Then there is n₂ such that for every
n ≥ n₂ every optimum of size n contains three points at mutual distance 1.

*Proof of Corollary 1.2 from Theorem 1.1.* Let n₂ be at least n₁ and at least (D₀ + 1)², and let n ≥ n₂. Suppose some optimum X of
size n contains no three points at mutual distance 1. Then the family of the triangle-free optima of size n is not empty. The number of
unit pairs of a member is a non-negative integer, so some member A has the fewest: A is a minimal optimum, by definition. By Theorem
1.1(b) A is a bare hoop, and by (1.1) its diameter is D(n) ≥ √n − 1 ≥ D₀. This contradicts the hypothesis. ∎

**What the corollary covers, and what it does not.**
- *Every optimum, minimal or not.* The set X in the proof is an arbitrary optimum; minimality was used only for the set A, whose
  existence follows from that of X. So the conclusion is the statement of the problem in full: "for all n ≥ n₂, every set of n points
  with least distance 1 that has the least diameter among such sets contains three points at mutual distance 1". By the agreement of the
  two readings above it does not matter whether the comparison sets are required to have least distance exactly 1 or only at least 1.
- *Nothing is known about the size of n₁ and n₂.* Theorem 1.1 is proved by contradiction along a sequence of sizes tending to ∞, with
  limits of measures. No value of n₁ comes out, nor of n₂, and nothing follows for any given n.

## 1.1 Local letters, the convention on sequences, and the statement that is proved

**Local letters.** Besides the notation of the whole text (h = √3/2, D, R = D/2, e(t), v^⊥, 1-separated, unit pair, diametral pair,
triangle-free), this section uses the following, for a triangle-free optimum A of size n ≥ 3. (Then D > 1, so no pair is both a unit
pair and a diametral pair.)
- An *active pair* is a unit pair or a diametral pair. The *core* 𝒞 is the set of the points of A in an active pair; the other points of
  A are *free*. v = |𝒞|; m₁ = the number of unit pairs; m_D = the number of diametral pairs.
- G = the graph on 𝒞 whose edges are the unit pairs, drawn with straight segments. K = conv A. F = conv 𝒞 (at the end of the section
  F = K, so F is then the polygon F of a bare hoop). q = the number of vertices of F.
- det(a, b) = ⟨a^⊥, b⟩ is the determinant of the vectors a, b. sgn 0 = 0.

**Locally least optima.** View a set of n points with labels as a point of ℝ^{2n}; for two labelled sets let |Y − Z| be the largest distance
between points with the same label. A triangle-free optimum Y of size n is *locally least* if there is r > 0 such that no triangle-free
optimum Z of size n with |Z − Y| < r has fewer active pairs than Y.

**Proposition 1.3.** There is n₀ such that for every n ≥ n₀ every locally least triangle-free optimum of size n is a bare hoop.

Sections 1.2 to 1.9 prove Proposition 1.3, section 1.10 deduces Theorem 1.1 from it. The number r in the definition is allowed to depend on Y
in any way; n₀ does not depend on it.

**The convention on sequences.** Suppose Proposition 1.3 is false. Then there is a sequence of locally least triangle-free optima A_ν, of sizes n_ν
→ ∞, none of which is a bare hoop. *From section 1.3 to section 1.9 A denotes a member of this sequence*, the index is not written, and we pass to
subsequences freely (finitely many times). By (1.1) R → ∞. O(·) and o(·) are meant along the sequence, as R → ∞: a constant in O(·) is
the same for all members of the (sub)sequence at hand, and o(1) tends to 0 uniformly in all the points, sides and angles mentioned. A subscript,
as in O_η, names what else the constant depends on. If a fixed small parameter occurs, R → ∞ is taken first for that fixed value and the
parameter goes to 0 afterwards. A contradiction for infinitely many members proves Proposition 1.3.

**The one use of leastness.** Let Y be a locally least triangle-free optimum of size n ≥ 3.

(1.2) *There is r₀ > 0 such that every 1-separated set Z with |Z − Y| < r₀ and diam Z ≤ D has all active pairs of Y as active pairs.*

*Proof.* If r₀ is small, then in every Z with |Z − Y| < r₀ each pair that is not active in Y has a distance strictly between 1 and D, and each
pair that is a unit pair of Z is a unit pair of Y (its distance in Y is near 1, hence equal to 1). So Z has no three points at mutual distance
1. If Z is 1-separated with diam Z ≤ D, it is an optimum, triangle-free, and its active pairs are among those of Y. With r₀ ≤ r it cannot have
fewer. So all active pairs of Y are active in Z. ∎

**Outline.** Section 1.2: a finite argument (a stress, positive on every active pair) gives m₁ + m_D ≥ 2v − 2, m_D ≤ q, and strict convexity of the
cells of G. Section 1.3: a cell with k sides costs k − 4 (k − 2 if one of them is an added side), and the total cost is at most q. Sections 1.4 and 1.5: chains of unit rhombi have
few directions, the boundary circle has many; so the whole cost sits at the boundary. Section 1.6: a disk filled with rhombi is impossible.
So one cell P is nearly the whole disk. Section 1.7: outside P there are O(R) points. Section 1.8: either P = F, the bare hoop, or P and F are
separated by a layer of rows. Section 1.9: a layer can be laid again with more points and a smaller diameter.

## 1.2 The finite reduction: a stress on every active pair, and the count

In this section A is one locally least triangle-free optimum with D ≥ 13; its points are p_1, …, p_n.

A *mixed flex* of a set 𝒞′ of points is a family of velocities u_i (i ∈ 𝒞′) with ⟨p_i − p_j, u_i − u_j⟩ = 0 for every active pair {i, j} in 𝒞′. It
is *Euclidean* if u_i = c + ω p_i^⊥ with one vector c and one number ω.

**Proposition 1.4.** Let A be a locally least triangle-free optimum with D ≥ 13. Then
(a) G is connected, the vertices of F are exactly the points of A in a diametral pair, they are also vertices of K, and m_D ≤ q;
(b) every core point that is not a vertex of F lies in the interior of the convex hull of its unit neighbours;
(c) every mixed flex of the core is Euclidean;
(d) m₁ + m_D ≥ 2v − 2;
(e) there are weights c_ij > 0 on all unit pairs and β_ij > 0 on all diametral pairs with Σ_j c_ij(p_i − p_j) = Σ_j β_ij(p_i − p_j) at every
i ∈ 𝒞.

The proof fills this section.

**Two facts on unit pairs.** (i) *Unit edges do not cross, and no point of A lies on an open unit edge.* A point on an open unit edge is nearer
than 1 to an end. If two unit edges pp′ and ss′ with four different ends had a common point x, then one end of each would be at distance ≤ 1/2 from
x, say p and s, and |p − s| ≤ 1, with equality only if x is the midpoint of both and lies between p and s; then all four points are on one
line, and p′ = s. So |p − s| < 1, impossible. Hence G is a plane graph with straight edges. (ii) *A point of A has at most five unit
neighbours,* since two unit neighbours of a point are at distance ≥ 1 and not 1, hence > 1, so they are seen from it at an angle > 60°.

**Farkas' lemma** (used in this form): for a real matrix M and a vector b, the system Mz ≥ b has a solution if and only if ⟨λ, b⟩ ≤ 0 for
every λ ≥ 0 with λᵀM = 0.

**The exact constraints.** For a displacement y = (y_i) ∈ ℝ^{2n} and an active pair {i, j} put σ_ij = 1 for a unit pair, −1 for a diametral pair,

  (𝔸y)_ij = 2σ_ij⟨p_i − p_j, y_i − y_j⟩, Q(y)_ij = σ_ij|y_i − y_j|².

Then σ_ij(|p_i + y_i − p_j − y_j|² − |p_i − p_j|²) = (𝔸y)_ij + Q(y)_ij. So for small y the set A + y is 1-separated with diameter ≤ D if and only
if 𝔸y + Q(y) ≥ 0; the inactive pairs stay strictly between 1 and D.

A *stress* is a vector λ ≥ 0, λ ≠ 0, with λᵀ𝔸 = 0. Write c_ij for its entries on unit pairs, β_ij for its entries on diametral pairs. The
condition λᵀ𝔸 = 0 says

  Σ_j c_ij(p_i − p_j) = Σ_j β_ij(p_i − p_j) for every i.  (1.3)

*A stress exists.* Otherwise the only λ ≥ 0 with λᵀ𝔸 = 0 is 0, and by Farkas 𝔸z ≥ (1, …, 1) has a solution z. For small s > 0 the set A + sz
has all distances > 1 on the unit pairs, < D on the diametral pairs, and strictly between 1 and D elsewhere: it is 1-separated and
has a smaller diameter, against the choice of A.
*Every stress has a positive weight on some unit pair and on some diametral pair:* applying λᵀ𝔸 = 0 to y = p gives Σc_ij = D²Σβ_ij, the sums over pairs.

### 1.2.1 The ends of the weighted diameters

Fix any stress. Let m be the number of diametral pairs of positive weight, the *weighted diameters*; call their ends *terminals*. Let G₊ be the graph
of the unit pairs of positive weight, V₊ the set of all points in a pair of positive weight.

(1.4) *If {a, b} is a diametral pair and u = (p_a − p_b)/D, then p_a is the only maximum and p_b the only minimum of ⟨u, ·⟩ on A.* For p_j ∈ A:
⟨u, p_j − p_b⟩ ≤ |p_j − p_b| ≤ D, with equality throughout only for p_j = p_a; the same with a and b exchanged. In particular terminals are vertices of K, and
different diametral pairs have different directions (mod 180°).

*The word.* Choose coordinates in which no weighted diameter is vertical, name the ends of the i-th one so that p_{a_i} − p_{b_i} = d_i(1, t_i) with d_i > 0,
and number them so that t_1 < … < t_m. For each vertex x of K the set of the angles φ for which x maximizes ⟨e(φ), ·⟩ on K is a closed arc; these arcs
follow each other round the circle in the counterclockwise order of the vertices and overlap only at ends. By (1.4), as φ runs once round the circle,
at the directions of the weighted diameters a_i − b_i and then b_i − a_i, the only maxima are, in this order,

  a_1, a_2, …, a_m, b_1, b_2, …, b_m.  (1.5)

So this cyclic word runs once round the hull: each terminal occupies one block of consecutive places (cyclically), and different terminals follow each other
in the counterclockwise order. Two consequences:
- *Any two weighted diameters cross or share an end,* since a_i, a_j, b_i, b_j (i < j) stand in this cyclic order.
- *There are at least m terminals.* This is clear for m = 1. For m ≥ 2, two consecutive ones of the directed diameters (a_1, b_1), …, (a_m, b_m),
  (b_1, a_1) have different directions, so they differ in at least one end. So the cyclic word (1.5) has at least m places where the entry
  changes, and the number of these is the number of terminals.  (1.6)

*Every terminal is an end of an edge of G₊.* Let {a, b} be a weighted diameter and u as in (1.4). In (1.3) at i = a, the right side has a positive product with u,
since ⟨u, p_a − p_j⟩ > 0 for all j ≠ a. So some c_aj > 0. So V₊ is the vertex set of G₊. A point of V₊ that is no terminal is, by (1.3), a weighted average
with positive weights of its neighbours in G₊.

*Every component C of G₊ contains a terminal and lies in the convex hull of its terminals.* Let u be a direction in which no two points of A have the same product. The
maximum of ⟨u, ·⟩ on C is taken at one point x. If x were no terminal, it would be an average of points of C with smaller products, impossible. So
max_C⟨u, ·⟩ is the maximum over the terminals of C. By continuity this holds for all u, which is the claim.

(1.7) *Let S₁, S₂ be disjoint connected subgraphs of the plane graph G₊. There are no terminals x, x′ of S₁ and y, y′ of S₂ that stand in the order x, y, x′, y′ round
K.* For a path in S₁ from x to x′ and a path in S₂ from y to y′ are curves in the convex set K that join alternating points of its boundary; two such curves meet (a
consequence of the Jordan curve theorem; one may first prolong them by outward rays to a larger circle).

**Lemma 1.5.** *G₊ is connected.*

*Proof.* Suppose it has at least two components. Each contains a terminal, and by (1.7) no two components alternate round K. Cut the cyclic order of
the terminals somewhere and let C be a component whose span, from its first to its last terminal, is shortest. If another component C′ had a terminal between two consecutive
terminals of C, then all terminals of C′ would lie between these two, since the components do not alternate, and C′ would have a shorter span. So the terminals of C are a
block of consecutive terminals, and not all of them. Terminals are in convex position, so a line separates the block strictly from the other terminals; let ν be its normal on the side of
the block. If every weighted diameter with an end in the block had both ends there, there would be one with both ends in the block and one with both ends outside it, and
these two would neither cross nor share an end, impossible. So some weighted diameter leaves the block. Add (1.3) over all points i of C. The terms of
unit edges cancel in pairs, since both ends are in C; so do those of weighted diameters with both ends in C. What remains is Σβ_ab(p_a − p_b) = 0 over the weighted diameters with
a in C and b not in C. But each term has a positive product with ν. Contradiction. ∎

### 1.2.2 The order inequality

Let L be the weighted Laplacian of G₊: a symmetric matrix on ℝ^{V₊} with ⟨f, Lf⟩ = Σc_ij(f_i − f_j)² over the edges. By Lemma 1.5 its kernel consists of the constants; it is
positive definite on the space E₀ of the vectors of sum 0. Let L⁺ be its inverse on E₀, extended by 0 on the constants. Let U be the V₊ × m matrix whose i-th column has 1 at
a_i, −1 at b_i and 0 elsewhere, B = diag(β_1, …, β_m) the weights of the weighted diameters, and

  Ω = L − UBUᵀ (on ℝ^{V₊}), κ = (κ_ij) = UᵀL⁺U (an m × m matrix).

(1.3) says that Ω kills the two coordinate vectors x and y of the positions of V₊. It also kills the constants.

**Lemma 1.6.** κ_ik ≤ κ_ij and κ_ik ≤ κ_jk whenever i < j < k.

*Proof.* *An expansion.* Let T run over the spanning forests of G₊ that consist of two trees, and let S_T be the vertex set of one of the two. There are numbers w_T > 0 such that for every w ∈ E₀

  ⟨w, L⁺w⟩ = Σ_T w_T (Σ_{x ∈ S_T} w_x)².  (1.8)

(The square does not depend on which tree is taken, as w has sum 0.) To prove it, fix a vertex o, let L_o be L without the row and the column of o, ŵ the vector w without its entry at o. By the
matrix-tree theorem det L_o = Σ Πc over the spanning trees, a positive number. For s > 0, L_o + sŵŵᵀ = MMᵀ, where M has a column √c_e·(incidence vector of e without the entry at o)
for each edge e, and one column √s·ŵ. By the Cauchy–Binet formula det(L_o + sŵŵᵀ) is the sum of the squares of the maximal minors of M. The minors without the last column give det L_o. A minor with the last
column uses |V₊| − 2 edges. It is 0 if these contain a cycle. Otherwise they form a two-tree forest T; let S be its tree without o. Add in the minor all rows of S to one row of S: that row becomes 0 in all
edge columns and √s·Σ_S w in the last one. The complementary minor is a product of the minors of two trees, each with one vertex removed, and is ±Π√c_e, as one sees by removing leaves. So the square of
the minor is s·Πc_e·(Σ_S w)². Since det(L_o + sŵŵᵀ) = det L_o·(1 + s⟨ŵ, L_o⁻¹ŵ⟩), we get ⟨ŵ, L_o⁻¹ŵ⟩ = Σ_T w_T(Σ_{S_T}w)² with w_T = Π_{e ∈ T}c_e/det L_o. Finally let f be L_o⁻¹ŵ, extended by 0 at o.
Then Lf = w (at o because both sides have sum 0), so f and L⁺w differ by a constant and ⟨w, f⟩ = ⟨w, L⁺w⟩. This proves (1.8).

Take w = Uξ. Then ⟨ξ, κξ⟩ = Σ_T w_T⟨ζ_T, ξ⟩² for all ξ ∈ ℝ^m, that is,

  κ = Σ_T w_T ζ_Tζ_Tᵀ, (ζ_T)_i = [a_i ∈ S_T] − [b_i ∈ S_T] ∈ {−1, 0, 1},  (1.9)

where [·] is 1 if true and 0 if not.

*One forest.* It is enough to show ζ_iζ_k ≤ ζ_iζ_j and ζ_iζ_k ≤ ζ_jζ_k for each ζ = ζ_T and i < j < k. The two trees are disjoint connected subgraphs, so by (1.7) membership in S_T changes at most twice
along the cyclic word (1.5). Let ζ_i = 1: a_i ∈ S_T, b_i ∉ S_T. Then it changes exactly once on the way a_i, a_{i+1}, …, a_m, b_1, …, b_i, from 1 to 0, and exactly once on the
way b_i, b_{i+1}, …, b_m, a_1, …, a_i, from 0 to 1. For i < j < k the first way gives [a_j ∈ S_T] ≥ [a_k ∈ S_T], the second [b_j ∈ S_T] ≤ [b_k ∈ S_T]. So ζ_j ≥ ζ_k, and ζ_iζ_k ≤ ζ_iζ_j.
If ζ_i = −1, exchange the two trees, which changes the sign of ζ. If ζ_i = 0 both products are 0. Likewise let ζ_k = 1: on the way a_k, …, a_m, b_1, …, b_k membership falls once, so
[b_i ∈ S_T] ≥ [b_j ∈ S_T]; on the way b_k, …, b_m, a_1, …, a_k it rises once, so [a_i ∈ S_T] ≤ [a_j ∈ S_T]. So ζ_i ≤ ζ_j and ζ_iζ_k ≤ ζ_jζ_k; the cases ζ_k = −1, 0 as before. ∎

### 1.2.3 Positivity

**Lemma 1.7.** *For every stress Ω is positive semidefinite. Moreover either κ = B⁻¹, or m ≥ 3 and the kernel of Ω is spanned by the constants and the two coordinate vectors x, y.*

*Proof.* *A matrix N.* We have Uᵀx = d := (d_i) and Uᵀy = (d_it_i). From Ωx = 0, Lx = UBd; applying UᵀL⁺ gives d = κBd (L⁺L subtracts from x its mean, which Uᵀ does not see). In the same way
κB(d_it_i)_i = (d_it_i)_i. Let γ_i = β_id_i > 0, Γ = diag(γ_i) and

  N = Γ(B⁻¹ − κ)Γ.

Then N(1, …, 1)ᵀ = 0 and Nt = 0, where t = (t_i). So N is symmetric with row sums 0 and off-diagonal entries −γ_iγ_jκ_ij, and

  ⟨f, Nf⟩ = Σ_{i<j}γ_iγ_jκ_ij(f_i − f_j)²,  (Tf)_i := (Γ⁻¹Nf)_i = Σ_jγ_jκ_ij(f_i − f_j).  (1.10)

*N is positive semidefinite.* For m = 1, N = 0. Let m ≥ 2 and (Δf)_i = f_{i+1} − f_i, i = 1, …, m − 1. Since T kills constants there is an (m − 1) × (m − 1) matrix 𝖧 with ΔT = 𝖧Δ. Its j-th column is ΔTf for the step
f = (0, …, 0, 1, …, 1) with the first 1 at place j + 1. For i < j, both f_i and f_{i+1} are 0, and

  𝖧_ij = −Σ_{ℓ>j}γ_ℓ(κ_{i+1,ℓ} − κ_{i,ℓ}) ≤ 0, as κ_{iℓ} ≤ κ_{i+1,ℓ} for i < i + 1 < ℓ (Lemma 1.6).

For i > j, both are 1, and 𝖧_ij = Σ_{ℓ≤j}γ_ℓ(κ_{i+1,ℓ} − κ_{i,ℓ}) ≤ 0, as κ_{ℓ,i+1} ≤ κ_{ℓ,i} for ℓ < i < i + 1. So the off-diagonal entries of 𝖧 are ≤ 0. Also 𝖧Δt = ΔTt = 0, and Δt has positive entries. Let E = diag(Δt). The matrix E⁻¹𝖧E has
off-diagonal entries ≤ 0 and row sums 0, so by Gershgorin's theorem each eigenvalue lies in a disk with centre c ≥ 0 and radius c: its real part is ≥ 0. The eigenvalues of T are 0 (on the constants) and those of 𝖧 (T on the quotient by
the constants). T is self-adjoint for the scalar product Σγ_if_ig_i, so its eigenvalues are real, and hence ≥ 0. So ⟨f, Nf⟩ = Σγ_if_i(Tf)_i ≥ 0.

*From N to Ω.* On E₀ let Y = L^{−1/2}UB^{1/2} (the columns of U lie in E₀). Then B^{1/2}(B⁻¹ − κ)B^{1/2} = I − YᵀY, and Ω = L^{1/2}(I − YYᵀ)L^{1/2} on E₀. So N is congruent to I − YᵀY, and Ω restricted to E₀ is congruent to I − YYᵀ.
YᵀY and YYᵀ have the same non-zero eigenvalues with the same multiplicities. So Ω on E₀ is positive semidefinite because N is, and dim ker(Ω|E₀) = dim ker N. With the constants, Ω ⪰ 0 and dim ker Ω = 1 + dim ker N.

*The kernel of N.* If N = 0 then κ = B⁻¹. This is so for m ≤ 2: for m = 1 by N1 = 0, for m = 2 because (1, 1) and t are independent. Let m ≥ 3 and N ≠ 0. We show that ker N = ker T is spanned by 1 := (1, …, 1) and t. Then
dim ker Ω = 3, and since x, y and the constants are independent (three weighted diameters have different directions, so the points are not on a line) they span ker Ω.

Suppose dim ker T ≥ 3 and take g ∈ ker T independent of 1 and t. Changing the sign of g we may assume that some difference (Δg)_i is negative. Let s > 0 be the least number for which f := t + sg has a zero difference. Then Δf ≥ 0, some but
not all differences of f are 0 (otherwise g would be in the span of 1 and t), and Tf = 0. Let I = {l, …, r}, l < r, be a maximal set of consecutive indices on which f is constant. It is not all of {1, …, m}. Then

  0 = (Tf)_r − (Tf)_l = Σ_{j∉I}γ_j(κ_rj − κ_lj)(f_l − f_j).

For j < l: κ_jr ≤ κ_jl and f_l > f_j. For j > r: κ_lj ≤ κ_rj and f_l < f_j. So all terms are ≤ 0, hence all are 0, and κ_rj = κ_lj for every j ∉ I. By Lemma 1.6 κ_ij for i ∈ I lies between κ_lj and κ_rj. So κ_ij = c_j for all i ∈ I, j ∉ I. Put α = κ_lr.
Lemma 1.6 gives c_j ≤ α for j ∉ I (for j < l, κ_jr ≤ κ_lr; for j > r, κ_lj ≤ κ_lr) and κ_ii′ ≥ α for i < i′ in I (κ_lr ≤ κ_li′ ≤ κ_ii′). Put S = Σ_{j∉I}γ_jc_j. By (1.10) with the indicator of I, 0 ≤ (Σ_{i∈I}γ_i)S; so S ≥ 0, some c_j ≥ 0, and α ≥ 0.
Let t̄ be the mean of t on I with the weights γ_i. From Tt = 0,

  0 = Σ_{i∈I}γ_i(t_i − t̄)(Tt)_i = Σ_{i<i′ in I}γ_iγ_i′κ_ii′(t_i − t_i′)² + S·Σ_{i∈I}γ_i(t_i − t̄)².

(The terms with j ∉ I are Σ_iγ_i(t_i − t̄)(St_i − const).) Both sums are ≥ 0, and t is strictly increasing. So κ_ii′ = 0 for all i ≠ i′ in I, and S = 0. Hence α = 0, all c_j ≤ 0, and S = 0 gives c_j = 0 for all j ∉ I. For j < l and k > r: κ_jk ≤ κ_jl = 0; by (1.10) with the
indicator of {1, …, l − 1}, Σ_{j<l, k≥l}γ_jγ_kκ_jk ≥ 0, whose terms are 0 or ≤ 0; so all κ_jk = 0 here. For j < j′ < l: κ_jj′ ≥ κ_jl = 0; for r < j < j′: κ_jj′ ≥ κ_rj′ = 0. So all off-diagonal entries of κ are ≥ 0, and 0 = ⟨t, Nt⟩ = Σγ_iγ_jκ_ij(t_i − t_j)² shows that all of
them are 0. Then N is diagonal with row sums 0: N = 0, against the assumption. ∎

### 1.2.4 From first-order motions to true motions; a stress on every active pair

**Lemma 1.8.** *If u ∈ ℝ^{2n} and 𝔸u ≥ 0, then for all small s > 0 there is y(s) = su + O(s²) with 𝔸y(s) + Q(y(s)) ≥ s𝔸u.*

*Proof.* *Solvability.* For every x ∈ ℝ^{2n} the system 𝔸z ≥ −Q(x) has a solution: for a stress λ, with its matrix Ω extended by 0 to all n points, ⟨λ, Q(x)⟩ = Σc_ij|x_i − x_j|² − Σβ_ij|x_i − x_j|² = ⟨x₁, Ωx₁⟩ + ⟨x₂, Ωx₂⟩ ≥ 0
by Lemma 1.7, x₁ and x₂ being the vectors of the first and of the second coordinates. So Farkas' condition holds.

*A Lipschitz choice.* Let 𝔅 be the set of all b for which 𝔸z ≥ b has a solution; it is a convex cone. For b ∈ 𝔅 let P(b) be the solution of least norm: it exists and is unique, as the set of the solutions is closed, convex and not empty. A
solution z is P(b) if and only if z is a combination with coefficients ≥ 0 of rows of 𝔸 that are tight at z. If it is such a combination, z = Σμ_ir_i, then for every solution z′, ⟨z, z′ − z⟩ = Σμ_i(⟨r_i, z′⟩ − b_i) ≥ 0, so z is the shortest. If it is not, Farkas gives w with ⟨r, w⟩ ≥ 0
for the tight rows r and ⟨z, w⟩ < 0, and z + sw is a shorter solution for small s > 0. By Carathéodory's theorem the rows in the combination may be taken independent. So for some set I of independent rows, 𝔸_I the matrix they form,
P(b) = 𝔸_Iᵀ(𝔸_I𝔸_Iᵀ)⁻¹b_I (0 if I is empty). For given I the set 𝔅_I of the b for which this formula has coefficients (𝔸_I𝔸_Iᵀ)⁻¹b_I ≥ 0 and gives a solution is a closed convex cone, on which P is linear. Finitely many cones 𝔅_I cover 𝔅. A segment in 𝔅 is
covered by finitely many closed intervals, on each of which P is linear. So P is Lipschitz on 𝔅, with a constant C₀; and P(0) = 0.

*A fixed point.* For small s > 0 consider Φ(x) = su + P(−Q(x)) on the ball |x − su| ≤ C₁s². There |Q(x)| ≤ C|x|² ≤ 2C|u|²s² + O(s³) and |Q(x) − Q(x′)| ≤ C(|x| + |x′|)|x − x′| = O(s)|x − x′|. So for C₁ large and then s small Φ maps the ball into itself and is a contraction. Its fixed point y = y(s)
satisfies 𝔸y + Q(y) = s𝔸u + 𝔸P(−Q(y)) + Q(y) ≥ s𝔸u. ∎

**Lemma 1.9.** *If 𝔸u ≥ 0 then 𝔸u = 0. There is a stress that is positive on every active pair.*

*Proof.* For small s the set A + y(s) of Lemma 1.8 is 1-separated with diameter ≤ D, since 𝔸y + Q(y) ≥ s𝔸u ≥ 0. By (1.2) every active pair of A stays active, so 𝔸y(s) + Q(y(s)) = 0, and s𝔸u ≤ 0. So 𝔸u = 0. Hence for each active pair ι the system "(𝔸z)_ι ≥ 1,
all other (𝔸z)_ι′ ≥ 0" has no solution. By Farkas there is λ^{(ι)} ≥ 0 with (λ^{(ι)})ᵀ𝔸 = 0 and λ^{(ι)}_ι > 0. The sum of the λ^{(ι)} is the stress wanted. ∎

### 1.2.5 The end of the proof of Proposition 1.4

From now on the stress is one that is positive on every active pair. This is (e). Now all diametral pairs are weighted: m = m_D; G₊ = G and V₊ = 𝒞, since every point of a diametral pair is an end of an edge of G₊. By Lemma 1.5 G is connected. The core lies in the convex hull of the terminals
and these are vertices of K, so the vertices of F are exactly the terminals; by (1.6) q ≥ m_D. This proves (a).

*Flexes.* Let u be a mixed flex of the core, extended by 0 to the free points. Then 𝔸u = 0; let y(s) = su + O(s²) be as in Lemma 1.8. As in the proof of Lemma 1.9, 𝔸y(s) + Q(y(s)) = 0. Apply the stress: ⟨λ, Q(y(s))⟩ = 0. Divide by s² and let s → 0: ⟨λ, Q(u)⟩ = 0, that is
⟨u₁, Ωu₁⟩ + ⟨u₂, Ωu₂⟩ = 0. As Ω ⪰ 0, both coordinate vectors u₁, u₂ of u lie in ker Ω.  (1.11)

**The case κ = B⁻¹ does not occur.** Suppose it does.

*Many diameters.* If f ∈ ker Ω and Uᵀf = 0, then Lf = 0 and f is constant. So the linear map u ↦ (u_{a_i} − u_{b_i})_{i ≤ m_D} on the mixed flexes of the core has as kernel only the translations, of dimension 2. Its i-th component is perpendicular to p_{a_i} − p_{b_i}. So the space of the
flexes has dimension at most m_D + 2. It is the kernel of m₁ + m_D linear equations in 2v unknowns which satisfy a linear relation, the stress; so its dimension is at least 2v − (m₁ + m_D − 1). Hence

  2m_D ≥ 2v − m₁ − 1.  (1.12)

G is a connected simple plane graph without triangles, with v ≥ 3. By Euler's formula it has m₁ − v + 1 bounded faces; the boundary walk of each has length at least 4. Let b be the length of the boundary walk of the outer face. Then 2m₁ ≥ b + 4(m₁ − v + 1), so m₁ ≤ 2v − 2 − b/2. The outer walk is closed, has steps of length 1, and visits
the two ends of a diametral pair, which are extreme points; so b ≥ 2D, and m₁ ≤ 2v − 2 − D. With (1.12), 2m_D ≥ D + 1 ≥ 14, so m_D ≥ 7, and q ≥ m_D ≥ 7.

*Each forest splits off at most one terminal.* All off-diagonal entries of κ are 0. Let 1 ≤ i < m_D and ρ ∉ {i, i + 1}. In the proof of Lemma 1.6 we saw that for every forest T the numbers ζ_ρζ_i and ζ_ρζ_{i+1} (ζ = ζ_T) are ordered, in the same sense for all T: for ρ > i + 1, ζ_iζ_ρ ≤ ζ_{i+1}ζ_ρ; for ρ < i,
ζ_ρζ_{i+1} ≤ ζ_ρζ_i. The sums Σ_Tw_Tζ_ρζ_i = κ_ρi and Σ_Tw_Tζ_ρζ_{i+1} = κ_{ρ,i+1} are both 0. So ζ_ρ(ζ_i − ζ_{i+1}) = 0 for every T: *if ζ_i ≠ ζ_{i+1}, then ζ is 0 outside {i, i + 1}*. Suppose ζ is not constant; then such an i exists. If both ζ_i and ζ_{i+1} were non-zero, then, as m_D ≥ 3, one of
the pairs (i − 1, i), (i + 1, i + 2) consists of indices in {1, …, m_D} and has different entries, one of them 0; by the rule ζ would be 0 outside that pair, against ζ_i, ζ_{i+1} ≠ 0. So a ζ that is not constant has exactly one non-zero entry. A constant ζ ≠ 0 does not occur, since it would give a positive term in κ_{1,m_D} = 0,
to which the others give 0. So for every forest T *at most one diametral pair has its ends in different trees*.

Suppose both trees of T contain terminals. By (1.7) the terminals of each tree form a block of the cyclic order. If each tree contained both ends of some diametral pair, these two pairs would neither cross nor share an end. So one tree contains both ends of no diametral pair; each of its terminals is then the end of a diametral pair with ends in
different trees; there is only one such pair, so this tree contains exactly one terminal.

*A vertex of high degree.* Let T₀ be a spanning tree of G. Take a vertex z of T₀ such that each component of T₀ − z contains at most q/2 terminals (start anywhere, and while some component contains more than q/2 terminals move to the neighbour in it; this never goes back along an edge and ends). Each component of T₀ − z is a tree of the forest
T₀ minus an edge at z. By the last paragraph it contains 0, 1, q − 1 or q terminals, and since q/2 < q − 1 it contains at most one. So z has at least q − 1 ≥ 6 neighbours in G. But a point of A has at most five. Contradiction.

**Rigidity and the count.** So κ ≠ B⁻¹, and by Lemma 1.7 and (1.11) every mixed flex of the core has the form u_i = c + Mp_i with a 2 × 2 matrix M. For each of the m_D ≥ 3 diametral pairs ⟨p_a − p_b, M(p_a − p_b)⟩ = 0. The quadratic form of the symmetric part of M vanishes in three different directions, so it is 0, M is a multiple of the
quarter turn, and u is Euclidean. This is (c). So the space of the flexes has dimension 3, and the m₁ + m_D equations have rank 2v − 3. As they satisfy a linear relation, m₁ + m_D ≥ 2v − 2. This is (d).

**Strictness.** Let p_i be a core point that is not a vertex of F. It is in no diametral pair, so by (1.3) it is an average with positive weights of all its unit neighbours. If these were on one line, p_i would lie on it too, and the velocity that is 0 at all other core points and at p_i a unit vector perpendicular to the line would be a mixed flex, not
Euclidean (a Euclidean one that vanishes at two points is 0; here v ≥ 3). So they are not on one line, and p_i lies in the interior of their convex hull. This is (b). ∎

## 1.3 The cells, their total cost, and the area bound

From here on A runs through the sequence of section 1.1 (locally least, triangle-free, not a bare hoop, R → ∞); so D ≥ 13 and Proposition 1.4 holds.

### 1.3.1 Cells

Call a side of F a *unit side* if it is a unit pair, and an *added side* if not; every side of F has length ≥ 1. Let t be the number of the added sides and let G⁺ be the plane graph G together with the added sides, drawn as straight segments. This is a plane
graph: unit edges do not cross each other; they lie in F; and by Proposition 1.4(b) no core point lies on an open side of F.

*All sectors are convex.* At a core point inside F consecutive edges of G⁺ enclose an angle < 180°, since the point is in the interior of the convex hull of its unit neighbours. At a vertex of F the sectors inside F are < 180° too.

*G⁺ has no cut vertex.* Delete a vertex x. The other vertices of F stay connected along the boundary of F. If there were another component C′ of the rest, it would consist of core points that are not vertices of F, with all their neighbours in C′ ∪ {x}. Choose a vector ν
with ⟨ν, p⟩ > ⟨ν, x⟩ for some p ∈ C′ and let p′ be a point of C′ with the largest ⟨ν, p′⟩. As p′ lies in the interior of the convex hull of its neighbours, some neighbour has a larger product with ν. It is neither in C′ nor x. Contradiction.

So G⁺ is 2-connected, each bounded face is bounded by a simple closed polygon, whose angles are < 180°, and the outer face is the outside of F. Call the closed bounded faces *cells*. **Every cell is a strictly convex polygon,** and its open interior contains no core point.

*An added side belongs to exactly one cell, and no cell has two of them.* The first statement is clear as F has no edges outside. Let s be an added side of a cell Q, and take a simple path in G between the ends of s. With s it forms a simple polygon Π ⊂ F. Q lies in Π, since near s both lie on
the inner side of s and no edge of G⁺ meets the interior of Q. Suppose s′ ≠ s is another added side of Q. Then s′ ⊂ Π ∩ ∂F, and a point of ∂F in Π lies on ∂Π. So s′ would lie on s or on edges of G. Contradiction.

A cell with an added side is a *pocket*; its other sides form a chain of unit edges. A cell with k sides (the added side is counted) has the *weight*

  w(Q) = k − 2 for a pocket, w(Q) = k − 4 for any other cell.

A pocket has k ≥ 3. Another cell has only unit sides, so k ≥ 4, as A is triangle-free. All weights are ≥ 0, and *weight 0 means: a unit rhombus*. Its angles are > 60°, because the ends of two adjacent sides are at distance ≥ 1 and not 1; so they lie strictly between 60° and
120°, and its area is > h and ≤ 1. Let 𝓡 be the set of the unit rhombi among the cells, and 𝓔 the set of all others, the *exceptional cells*. For an exceptional cell w ≥ 1 and

  k ≤ 5w  (1.13)

(k ≤ 5(k − 4) for k ≥ 5, k ≤ 5(k − 2) for k ≥ 3).

**Lemma 1.10 (the budget).** *The total weight is w_tot := Σ_Q w(Q) = 4v − 2m₁ − q − 4 ≤ 2m_D − q ≤ q.*

*Proof.* G⁺ has m₁ + t edges, so by Euler's formula m₁ + t − v + 1 cells; their numbers of sides add up to 2(m₁ + t) − q. There are t pockets. So w_tot = 2(m₁ + t) − q − 4(m₁ + t − v + 1) + 2t = 4v − 2m₁ − q − 4. Now use Proposition 1.4(d) and (a). ∎

Hence |𝓔| ≤ q and Σ_{Q∈𝓔}k_Q ≤ 5q. Moreover

  2R ≤ q ≤ 2πR.  (1.14)

For the upper bound: q ≤ per F ≤ πD, since every side is ≥ 1 and per F is the integral of the width of F over the directions in [0°, 180°) (Cauchy's formula), each width being ≤ D. For the lower bound replace each added side of F by the chain of the other sides of its pocket. This gives a closed walk
of unit steps of length q + Σ_{pockets}(k − 2) ≤ q + w_tot ≤ 2q, which visits both ends of a diametral pair. So 2q ≥ 2D = 4R.

### 1.3.2 Area

**Lemma 1.11.** *Let X be a finite 1-separated set in a convex polygon Π (which may be a segment or a point). Then h|X| ≤ area Π + (per Π)/√3 + π/3, per Π = twice the length for a segment.*

*Proof.* Let ϱ = 1/√3. For x ∈ X let V_x be the set of the y with |y − x| ≤ ϱ and |y − x| ≤ |y − x′| for all x′ ∈ X. The sets V_x have disjoint interiors and lie in the ϱ-neighbourhood of Π, whose area is area Π + ϱ per Π + πϱ² (Steiner's formula). It remains to show area V_x ≥ h. V_x is the disk of radius ϱ about x without the caps {|y − x′| < |y − x|}.
*Two caps are disjoint:* if y lies in the caps of x′ and x″, then |y − x| ≤ ϱ and |y − x′|, |y − x″| < ϱ, and the three points x, x′, x″ are different from y (their mutual distances are ≥ 1 > ϱ). Two of the three rays from y to them make an angle ≤ 120°; for these two, at distances a, b ≤ ϱ, not both equal to ϱ, the square of their distance is at most a² + b² + ab < 3ϱ² = 1. Contradiction.
The line that cuts off a cap is at distance |x − x′|/2 ≥ 1/2 = ϱ cos 30° from x, so its half-angle ψ is at most π/6. Its area is g(ψ) = ϱ²(ψ − sin ψ cos ψ), a convex function on [0, π/6] with g(0) = 0; so g(ψ) ≤ (6ψ/π)g(π/6). As the caps are disjoint, the sum of the half-angles is ≤ π. So together
they have area at most 6g(π/6) = 2(π/6 − √3/4) = π/3 − √3/2, and area V_x ≥ π/3 − (π/3 − √3/2) = h. ∎

**Lemma 1.12.** *πR² ≤ hn, and area K ≥ hn − O(R) ≥ πR² − O(R). After a translation of A (which we make: the centroid of K is at 0) K/R tends to the closed unit disk 𝔻 in the Hausdorff metric. Moreover*

  Σ_{Q∈𝓡}(area Q − h) = O(R).  (1.15)

*Proof.* *A comparison set.* A unit lattice has h as area of a cell. A disk of area hn, of radius ϱ₀ = √(hn/π), contains on the average over the translates of the lattice exactly n lattice points. So some translate has at least n lattice points in it. Any n of them are a 1-separated set of diameter ≤ 2ϱ₀. So D ≤ 2ϱ₀, that is πR² ≤ hn.

*Area of K.* per K ≤ πD = 2πR. Lemma 1.11 for A in K gives area K ≥ hn − 2πR/√3 − π/3 ≥ πR² − O(R).

*Limit.* The sets K/R have diameter 2 and contain 0, so by Blaschke's selection theorem each subsequence has a further one that converges, to a convex set K* with per K* ≤ 2π and area K* ≥ π. By the isoperimetric inequality, area ≤ per²/(4π) with equality only for disks, K* is a disk of radius 1; its centroid is 0. So K/R → 𝔻.

*Rhombi.* From Lemma 1.10, 2m₁ = 4v − q − 4 − w_tot, so m₁ = 2v + O(R) by (1.14). The number of cells is m₁ + t − v + 1 = v + O(R). As |𝓔| = O(R), v = |𝓡| + O(R).
No free point lies in a closed cell of 𝓡: the diagonals cut a unit rhombus into four right triangles with a unit side as hypotenuse, and each point of such a triangle other than the ends of the hypotenuse is at distance < 1 from one of these ends. So each free point lies in a cell of 𝓔 or in one of the closed parts into which the sides of F cut K outside F. These parts
are convex polygons, at most q in number, of total perimeter ≤ per K + per F = O(R). A cell Q of 𝓔 has perimeter ≤ 2k_Q (the added side is not longer than the chain of the others), so together the cells of 𝓔 have perimeter O(R), and their number is O(R). Assign each free point to one such part or cell and add up Lemma 1.11 over them. The number n − v of free points
satisfies h(n − v) ≤ area K − Σ_{𝓡}area Q + O(R). With hv = h|𝓡| + O(R) we get Σ_{𝓡}(area Q − h) ≤ area K − hn + O(R) ≤ πR² − hn + O(R) ≤ O(R), using area K ≤ πR² (isoperimetric inequality). ∎

A consequence that we use often: *for each η > 0 all but O_η(R) rhombi have their angles in (60°, 60° + η) ∪ (120° − η, 120°)*,  (1.16)

since for the others the area sin(angle) exceeds h by at least a number c_η > 0. The number of all rhombi is at most area F/h = O(R²).

### 1.3.3 Round polygons

Let C be a convex polygon (one for each member of the sequence) with C/R → 𝔻. Then C lies between the disks of radii R − o(R) and R + o(R) about 0. If ν is an outer normal of C (a unit vector) at a boundary point x, then ⟨ν, x⟩ = max_C⟨ν, ·⟩ = R + o(R), so

  ν = x/|x| + o(1).  (1.17)

If C is run counterclockwise, the direction of a side at x is therefore (x/|x|)^⊥ + o(1), and along the boundary the polar angle θ and the arc length s satisfy, with one-sided derivatives at the corners,

  dθ/ds = (1 + o(1))/R, |d|x|/ds| = o(1).  (1.18)

In particular: on a part of ∂C of bounded length (any fixed bound) the boundary differs from a straight line, both parametrized by arc length, by o(1); and a part of ∂C whose polar angles fill an interval of length δ has length (δ + o(1))R.

*Caps.* Let x, x′ ∈ ∂C be the ends of a chord with |x − x′| = o(R). For large R the line xx′ misses 0; the *cap* is the closed region between the chord and the shorter arc of ∂C from x to x′ (the chord alone, if it lies in a side of C; the rest of a longer side doesn't belong to the cap). The polar angles of its points lie between those of x and x′, which differ by o(1). So by (1.17) the outer normals of C at the boundary points of the cap differ by o(1) from each other, and the normal of the chord is one of them. So the cap lies in a triangle over the chord with angles o(1) at x and x′. So it has area o(1)|x − x′|², and for large R

  if |x − x′| = 1, every point of the closed cap except x and x′ is at distance < 1 from x or from x′.  (1.19)

## 1.4 Directions: half-planes and strips

**Lemma 1.13 (half-plane count).** *Run the boundary of a cell Q counterclockwise and let u_1, …, u_k be the directions (unit vectors) of its sides, the added side of a pocket included. For a unit vector ξ parallel to no side let s_ξ(u) = sgn det(ξ, u). Then |Σ_i s_ξ(u_i)| ≤ w(Q).*

*Proof.* The sides, with their lengths, add up to 0, so at least one of them points into each of the two open half-planes {det(ξ, ·) > 0}, {det(ξ, ·) < 0}. For a pocket this gives |Σ| ≤ k − 2 = w(Q). Let Q have unit sides only. We show that at least two sides point into each half-plane, which gives |Σ| ≤ k − 4. Suppose only one does into one of them. Then the
other m = k − 1 ≥ 3 sides have directions u_1, …, u_m of angles φ_1 < … < φ_m with φ_m − φ_1 < 180°; they are consecutive sides, because the directions of the sides of a convex polygon turn monotonically; and |u_1 + … + u_m| = 1. Group them as u_j + u_{m+1−j} (j ≤ m/2) and, if m is odd, the middle vector. Each group is a non-zero vector of angle (φ_j + φ_{m+1−j})/2.
The intervals [φ_j, φ_{m+1−j}] are nested and shorter than 180°, so the midpoints of two of them differ by less than 90°. Hence the groups have pairwise positive scalar products, and |Σu_i|² is at least the sum of the squares of their lengths. If m is odd, the middle vector has length 1 and there is at least one more group: |Σu_i| > 1. If m is even, the innermost group is the
sum of the directions of two adjacent sides; the angle of Q between them is > 60°, so the directions differ by less than 120° and their sum is longer than 1: |Σu_i| > 1. Contradiction. ∎

**Strips.** An edge of G that is a side of a rhombus Q ∈ 𝓡 is parallel to the opposite side of Q. Starting from an edge of a rhombus go to the opposite edge, then, if the cell on the other side of that edge is also in 𝓡, through that rhombus to the opposite edge, and so on, in both senses, as long as possible. This gives a *strip*: a sequence of parallel edges E_0, E_1, …, E_N, N ≥ 1, such that E_{i−1}, E_i are
opposite sides of a rhombus Q_i ∈ 𝓡 and Q_i ≠ Q_{i+1}. We think of it as the polygonal line through the midpoints z_0, …, z_N of the edges; its steps z_i − z_{i−1} are unit vectors, parallel to the other two sides of Q_i. Let u be a unit vector parallel to the E_i, with the sign for which det(u, z_1 − z_0) > 0. Q_i and Q_{i+1} lie on different sides of E_i, so det(u, z_i − z_{i−1}) > 0 for all i, and as the
angles of the rhombi lie strictly between 60° and 120°,

  every step of the strip is within an angle < 30° of u^⊥.  (1.20)

So along the strip ⟨u^⊥, z_i⟩ grows by more than h at each step. Therefore the strip never closes up and never returns to an edge or a rhombus, it is a simple curve, and N ≤ 2R/h, the width of F being ≤ 2R. So it has two ends, and an end edge is a unit side of F or a side of an exceptional cell. Reversing the strip changes u into −u. Each rhombus lies in exactly two strips (one for each pair of opposite sides);
these are different, since their edges have different directions. The two ends of all strips are different sides of F or side occurrences of exceptional cells, so by (1.13) and (1.14) the number of strips is at most (q + 5q)/2 = O(R).

The *line direction* of a strip is the direction of its edges modulo 180°; the distance of two line directions is their angle in [0°, 90°].

**Lemma 1.14 (crossings).** *Two different strips have at most one rhombus in common. If they have one, their line directions have distance > 60°, and the two curves cross at its centre; otherwise the curves are disjoint. No three strips cross pairwise.*

*Proof.* The curves of two different strips can meet only at the centre of a common rhombus, since an edge between two rhombi belongs to one strip. The two pairs of sides of a unit rhombus of 𝓡 make an angle in (60°, 90°] modulo 180° and sign. So if the strips have a common rhombus, their line directions have distance ψ ∈ (60°, 90°]. Orient the strips so that the vectors u^⊥ of (1.20) make the angle ψ, and take
the bisector of these vectors as the horizontal axis. By (1.20) the steps of one strip have angles in (ψ/2 − 30°, ψ/2 + 30°) ⊂ (0°, 75°), those of the other in (−75°, 0°). So both are graphs over the horizontal axis, one strictly increasing, the other strictly decreasing. They meet at most once. Finally, three points on a circle of length 180° cannot have pairwise distances > 60°. ∎

So |𝓡| is the number of the pairs of strips that cross, and by (1.16), for each η > 0,

  *all but O_η(R) of the crossing pairs have line directions at distance in (60°, 60° + η).*  (1.21)

## 1.5 Where the cost is

### 1.5.1 Measures

We scale positions by 1/R: 𝕊 is the unit circle, 𝔻 the closed unit disk, and all scaled positions lie in the disk of radius 2. Directions are unit vectors. For each member of the sequence define finite measures as follows.
- σ_R on (position, direction): for each side of F, mass 1/R at (midpoint/R, direction of the side when ∂F is run counterclockwise).
- ε_R on (position, direction): for each exceptional cell Q and each side of Q, mass 1/R at (midpoint/R, direction of the side when ∂Q is run counterclockwise).
- ν_R on positions: for each exceptional cell Q and each of its k_Q sides, mass w(Q)/(k_QR) at midpoint/R.
- λ_R on triples (z, z′, u): for each strip and each of its two orientations, mass 1/(2R) at (z_0/R, z_N/R, u), where z_0 is the first midpoint, z_N the last, and u the direction of the edges with the sign of (1.20) for this orientation. Reversal gives (z_N/R, z_0/R, −u).
- the signed measure M_R on (position, direction): ∫φ dM_R = ∫(φ(z, u) − φ(z′, u)) dλ_R(z, z′, u).

All have mass or total variation O(1). By Lemma 1.10, (1.13) and (1.14)

  ν_R has mass w_tot/R ≤ q/R = the mass of σ_R; and the position marginal of ε_R is ≤ 5ν_R.  (1.22)

For a (signed) measure χ on (position, direction) let 𝖮χ be its odd part in the direction: ∫φ d𝖮χ = ½∫(φ(x, u) − φ(x, −u)) dχ.

**Lemma 1.15.** *M_R = 𝖮(σ_R − ε_R).*

*Proof.* Take the measure which has mass 1/R at (midpoint/R, direction) for each cell and each side of the cell run counterclockwise. An edge inside F belongs to two cells, with opposite directions, and contributes 0 to the odd part. The sides of F contribute σ_R. So 𝖮σ_R = 𝖮ε_R + 𝖮(the part of the rhombi). Let Q_i be a rhombus of a strip with the direction u. By (1.20) Q_i lies to the left of E_{i−1} directed by u, so
in the counterclockwise boundary of Q_i the edge E_{i−1} has direction u and E_i has direction −u. The odd part of these two terms is (1/(2R))(δ_{(z_{i−1},u)} − δ_{(z_{i−1},−u)} − δ_{(z_i,u)} + δ_{(z_i,−u)}) (positions scaled). The sum over i telescopes to (1/(2R))(δ_{(z_0,u)} − δ_{(z_N,u)} + δ_{(z_N,−u)} − δ_{(z_0,−u)}), which is the contribution of the strip, with its two orientations, to M_R. ∎

*Limits.* Pass to a subsequence along which σ_R, ε_R, ν_R, λ_R converge weakly (against continuous functions; the measures live on fixed compact sets and have bounded masses) to σ, ε, ν, λ. Then M_R converges weakly to the signed measure M with ∫φ dM = ∫(φ(z, u) − φ(z′, u)) dλ, and M = 𝖮(σ − ε). We use freely, for positive measures (all of these except M_R and M, and also those of 1.5.2 and 1.6.1): for a closed set the limit mass is at least the limsup of the masses, for an open set at most the liminf;
and integrals converge also for bounded functions that are continuous outside a closed set of limit mass 0.

### 1.5.2 Long strips have countably many directions

**Lemma 1.16.** *There is a countable set 𝒰 of unit vectors, with −𝒰 = 𝒰, such that M is concentrated on {(x, u): u ∈ 𝒰}.*

*Proof.* Let μ_R be the measure on line directions (mod 180°) which gives mass 1/R to the line direction of each strip; pass to a subsequence with μ_R → μ. We show: *if (z, z′, u) is in the support of λ and z ≠ z′, then one of the two line directions u ± 60° is an atom of μ.* As μ has countably many atoms, this gives a countable set 𝒰 such that λ is concentrated on {z = z′} ∪ {u ∈ 𝒰}. The part of λ on {z = z′} contributes nothing to M. So the lemma follows.

Let 0 < c < |z − z′| and η > 0. By (1.21) at most O_η(R) crossings have a distance ≥ 60° + η of the line directions. So at most O_{η,c}(1) strips have cR/2 or more such crossings. Now let 𝒪 be the open set of the triples (ζ, ζ′, u′) with |ζ − ζ′| > c and u′ at an angle < η from u. It has positive λ-measure, so for large R there are at least c′R strips, with c′ > 0 independent of R, which have in one orientation
their triple in 𝒪. For large R one of them has fewer than cR/2 crossings of the kind above. It has at least cR rhombi, since its ends are at distance > cR and its steps have length 1. By Lemma 1.14 these rhombi give at least cR different strips that cross it. At least cR/2 of these have a line direction at distance in (60°, 60° + η) from that of our strip, hence at distance ≤ 2η from u + 60° or from u − 60°. So μ_R gives mass
≥ c/2 to the closed 2η-neighbourhood of {u + 60°, u − 60°}, and so does μ. Let η → 0: μ({u + 60°, u − 60°}) ≥ c/2. ∎

### 1.5.3 Saturation

**Lemma 1.17.** *There is a measure β on 𝕊 without atoms, of mass between 2 and 2π, such that*
(a) *σ is the image of β under x ↦ (x, x^⊥);*
(b) *ν = β;*
(c) *the position marginal of |M| is ≤ 6β; write M(dx, du) = β(dx)M_x(du); then for β-almost every x, ∫ sgn det(x^⊥, u) M_x(du) = 0.*

*Proof.* *(a).* A vertex x of F is an end of a diametral pair. As both ends lie in K, which is in the disk of radius R + o(R), and are 2R apart, |x| = R + o(R), and the other end is −x + o(R). At most per F/√R = O(√R) sides of F are longer than √R; they carry mass o(1). Let xx′ be a side of F of length ≤ √R, x′ following x counterclockwise. Both ends are vertices of K. By (1.17) for K at x and at x′ there are unit vectors ν₁, ν₂, both equal to x/|x| + o(1),
with ⟨ν₁, x′ − x⟩ ≤ 0 ≤ ⟨ν₂, x′ − x⟩. So ⟨x/|x|, x′ − x⟩ = o(1)|x′ − x|: the side has direction ±(x/|x|)^⊥ + o(1). F lies to the left of it and contains the point −x + o(R), which lies to the left of the direction (x/|x|)^⊥ and to the right of the opposite one. So the sign is +. Hence σ is as in (a), with β the position marginal of σ, a measure on 𝕊.
*No atoms.* Let y ∈ 𝕊 and η > 0. The vertices of F in the disk of radius 2ηR about yR are in convex position and at mutual distances ≥ 1; the perimeter of their hull is ≤ 4πηR, so there are at most 4πηR + 2 of them. For large R a side of length ≤ √R whose midpoint is within ηR of yR has its first end among them, and the longer sides carry mass o(1). So β gives mass ≤ 4πη to the open disk of radius η about y. Let η → 0. *The mass* of β is lim q/R ∈ [2, 2π] by (1.14).

*A bound for ε at each cut.* Let ξ be a unit vector that is not parallel to any edge of any G⁺ in the sequence and such that ε has no mass on {u = ±ξ}. This excludes countably many ξ only. We claim that, as measures on positions,

  |∫_u s_ξ(u) ε(dx, du)| ≤ ν(dx).  (1.23)

Let ψ ≥ 0 be a continuous function of the position with modulus of continuity ω, and L > 4 an integer. For an exceptional cell Q with k ≤ L sides, all midpoints of its sides lie within distance k ≤ L of each other. So by Lemma 1.13 the sum of ψs_ξ over its sides is in absolute value at most (the sum of (w(Q)/k)ψ over its sides) + (w(Q) + k)ω(L/R). For a cell with k > L the sum is at most Σψ, which is at most
k/(k − 4) ≤ L/(L − 4) times the sum of (w(Q)/k)ψ. Add up and divide by R; by (1.22) the error terms add up to O(1)ω(L/R). So |∫ψs_ξ dε_R| ≤ (L/(L − 4))∫ψ dν_R + o(1). Let R → ∞, then L → ∞: |∫ψs_ξ dε| ≤ ∫ψ dν for all ψ ≥ 0. This is (1.23).

*Two one-sided cuts.* By (1.22) and M = 𝖮(σ − ε), the position marginal of |M| is ≤ β + 5ν. Let ρ = β + ν, and let b = dβ/dρ, w = dν/dρ be the densities; b + w = 1. By Lemma 1.16, M = Σ_{u∈𝒰}m_u(x)ρ(dx)δ_u with Σ_u|m_u(x)| ≤ b(x) + 5w(x) for ρ-almost every x. As s_ξ is odd, integrating s_ξ against M gives the same as against σ − ε. So (1.23) says, for every allowed ξ,
|b(x)s_ξ(x^⊥) − Σ_um_u(x)s_ξ(u)| ≤ w(x) for ρ-almost every x (where b(x) = 0 the first term is 0). Fix a countable dense set Ξ of allowed ξ. For ρ-almost every x the inequality holds for all ξ ∈ Ξ at once. As β has no atoms and 𝒰 is countable, for β-almost every x neither x^⊥ nor −x^⊥ is in 𝒰. For such an x let ξ ∈ Ξ tend to x^⊥, first from one side, then from the other. Then s_ξ(x^⊥) = sgn det(ξ, x^⊥) is 1 all the way in one case
and −1 in the other, while s_ξ(u) → sgn det(x^⊥, u) for each u ∈ 𝒰 in both cases. By dominated convergence in the absolutely convergent series, with m(x) = Σ_um_u(x) sgn det(x^⊥, u),

  |b(x) − m(x)| ≤ w(x) and |−b(x) − m(x)| ≤ w(x), so w(x) ≥ b(x) + |m(x)|,

for β-almost every x. That is, w ≥ b + |m| almost everywhere where b > 0; and w ≥ b trivially where b = 0. But ∫w dρ, the mass of ν, is at most ∫b dρ, the mass of β, by (1.22). So w = b ρ-almost everywhere, which is (b), and m = 0 β-almost everywhere. Now β + 5ν = 6β, and M_x has the mass m_u(x)/b(x) at u; so m = 0 is (c). ∎

In words: the whole cost sits on the circle, one unit for each side of F, and at almost every place of the circle the long strips that start there cancel in the sense of (c).

### 1.5.4 Two possibilities

**Lemma 1.18.** *F/R → 𝔻; in particular all sides of F have length o(R). Along a subsequence one of the following holds.*
(A) *There is a cell P with P/R → 𝔻; it has p := k_P = 2πR + o(R) sides; all other exceptional cells together have weight o(R).*
(B) *max_{Q∈𝓔}k_Q = o(R). Then the rhombi fill the disk: the area of 𝔻 ∖ ∪_{Q∈𝓡}Q/R tends to 0. And for every r < 1 only o(R) strips have an end at distance ≤ rR from 0.*

*Proof.* *A principle.* Let Γ_R be, for each R, a connected union of sides of one exceptional cell, all of them unit sides, whose diameter is at least cR, c > 0 fixed. Then every limit point y of the scaled sets Γ_R/R is in the support of β. For let 0 < r < c/4. Γ_R/R comes within r/4 of y for infinitely many R, and leaves the disk of radius r about y. So it contains at least rR/4 unit sides, for large R, with scaled midpoints in this disk. Each has mass
w(Q)/(kR) ≥ 1/(5R) under ν_R. So ν gives mass ≥ r/20 to the closed disk of radius r about y, and ν = β.

*F is round.* Pass to a subsequence along which the scaled sets of the vertices of F converge in the Hausdorff metric to a closed set Γ. By the proof of Lemma 1.17, Γ ⊂ 𝕊, Γ = −Γ, and Γ contains the support of β; so Γ is infinite. Suppose Γ ≠ 𝕊, and let I be a component of 𝕊 ∖ Γ, an open arc with ends γ, γ′ ∈ Γ. Then −I is a component too. I is shorter than a half circle: otherwise the symmetric set Γ would lie in the closed arc 𝕊 ∖ I of length ≤ 180°, which contains two opposite points only if they are its two ends; so Γ would be {γ, γ′}, but Γ is infinite.
The vertices of F are vertices of K, in the same cyclic order, which is that of their polar angles, as 0 is inside K for large R. So for large R there are two consecutive vertices of F whose scaled positions tend to γ and γ′. The side between them is longer than 1, so it is an added side, of a pocket whose other sides form a connected chain of unit sides joining its ends. By the principle, all limit points of the scaled chains lie in the support of β, so in Γ. Along a
subsequence the scaled chains converge in the Hausdorff metric to a connected set, which contains γ and γ′ and lies in Γ ⊂ 𝕊 ∖ (I ∪ −I). But γ and γ′ lie in different components of 𝕊 ∖ (I ∪ −I). Contradiction. So Γ = 𝕊, and F/R, the convex hull of the scaled vertices, tends to 𝔻. This holds for a further subsequence of each subsequence, hence for the whole sequence. If a side of F had length ≥ cR for infinitely many R, F would miss a cap of fixed size of 𝔻 in the limit.

*A large cell.* Suppose there are cells P ∈ 𝓔 with k_P ≥ cR for a subsequence, c > 0. The unit sides of P form a connected set (a chain or the whole boundary), and the added side, if there is one, has length o(R). As P is convex with perimeter ≥ k_P − 1, its diameter is at least (cR − 1)/π. By the principle all limit points of ∂P/R lie on 𝕊. Pass to a subsequence with P/R → P*, a convex set of perimeter ≥ c. P* is not a point. It is not a segment, for then the segment itself would be the
limit of the boundaries, and would lie on 𝕊. So P* has interior points, ∂P/R → ∂P*, and ∂P* ⊂ 𝕊: P* = 𝔻. The perimeters converge, so k_P = 2πR + o(R). By Lemma 1.10 and (1.14) the total weight is ≤ q ≤ 2πR, and P has weight ≥ k_P − 4. So the others have weight o(R). This is (A).

*No large cell.* Otherwise max k_Q = o(R). The area of a cell of 𝓔 is at most (2k_Q)²/(4π) ≤ k_Q², and Σk_Q² ≤ o(R)·Σk_Q = o(R²). With F/R → 𝔻 the statement on the area follows. A strip with an end at distance ≤ rR from 0 ends, for large R, on a side of a cell of 𝓔 (F being round) with its midpoint there. By (1.22) their number is at most 5R times the ν_R-mass of the closed disk of radius r, which tends to 0, because ν = β
lives on 𝕊. ∎

## 1.6 A disk filled with rhombi is impossible

**Proposition 1.19.** *Case (B) of Lemma 1.18 does not occur.*

The proof fills this section. Suppose (B) holds, along a subsequence.

### 1.6.1 One orientation

The *phase* of an edge is its direction modulo 60°, a point of the circle ℝ/60°ℤ. Let ζ_R be the measure on (position, phase) that gives, for each rhombus Q ∈ 𝓡 with centre c_Q, the mass area(Q)/(2R²) at (c_Q/R, phase of the one pair of sides) and the same mass at (c_Q/R, phase of the other pair). Let ζ be a weak limit along a subsequence. By (B) the position marginal of ζ is the area on 𝔻.

◇ **Lemma 1.20.** *There is a phase φ₀ such that ζ is the product of the area on 𝔻 and the unit mass at φ₀.*

*Proof.* *Step 1: over each point x of the open disk there is exactly one phase in the support of ζ.* The support is compact and projects onto 𝔻, so there is at least one. Suppose that (x, φ₁), (x, φ₂) are in the support, |x| < 1, and that the phases φ₁, φ₂ have distance δ₀ ∈ (0°, 30°]. Put η = δ₀/8 and choose r > 0 so small that the disk B(x, r) lies in a compact subset of the open unit disk.

*Many strips.* Let 0 < δ < r. For i = 1, 2 the set {(x′, φ): |x′ − x| < δ, φ within η of φ_i} has positive ζ-mass. A rhombus has area ≤ 1. So for large R there are at least c₁R² rhombi with centre in B(x, δ) (scaled) and a pair of sides whose phase is within η of φ_i, with c₁ > 0 depending on δ but not on R. By (1.16) all but O_η(R) of them have both pairs of sides with phases within 2η of φ_i. The line directions of the two pairs are
then within 2η of two different ones of the three directions φ_i, φ_i + 60°, φ_i + 120° (mod 180°). So there are two of these three, for i = 1 and also for i = 2, such that at least c₁R²/4 rhombi of the kind i have sides near both. A strip has at most 2R/h rhombi. So each of these two directions is, up to 2η, the line direction of at least c₂R strips through B(x, δ), c₂ > 0 depending on δ only.

*Two directions at distance > 60°.* Let φ₂ = φ₁ + ϑ, where 0° < ϑ < 60° and δ₀ = min(ϑ, 60° − ϑ). Modulo 180° the direction φ₁ + 60°j has the distances ϑ, 60° + δ₀ and 60° − ϑ from φ₂ + 60°j, φ₂ + 60°(j + 1) and φ₂ + 60°(j + 2) (the middle one: the angle is 60° + ϑ, and 180° − (60° + ϑ) = 120° − ϑ). So j ↦ j + 1 is a bijection between the two triples that joins directions at distance 60° + δ₀. We have chosen two directions in each
triple; two sets of two elements in a set of three meet; so among the chosen ones there are φ₁ + 60°j and φ₂ + 60°(j + 1). This gives two families 𝒮₁, 𝒮₂ of at least c₂R strips through B(x, δ), such that the line directions of a strip of 𝒮₁ and one of 𝒮₂ have distance ≥ 60° + δ₀ − 4η = 60° + δ₀/2 =: 60° + η′.

*They cross.* By (B) all but o(R) of these strips have no end in B(x, r). Let S₁ ∈ 𝒮₁, S₂ ∈ 𝒮₂ be such strips, and use the horizontal axis of the proof of Lemma 1.14, x as origin, scaled positions. The steps of S₁ have angles in [η′/2, 75°), those of S₂ in (−75°, −η′/2], as their line directions have distance in [60° + η′, 90°]. S₁ has a point at distance ≤ δ + 2/R ≤ 2δ from x and runs from there, in both senses, out of B(x, r); so it is a graph over an interval that contains
[−a, a], a := (r − 2δ) cos 75° − 2δ. The same holds for S₂. At the abscissa a the height of S₁ is ≥ −2δ + (a − 2δ) tan(η′/2) and that of S₂ is ≤ 2δ − (a − 2δ) tan(η′/2); at −a the signs are reversed. If δ is small, depending on r and η′ only, S₁ is above S₂ at a and below S₂ at −a. So they cross. Fix such a δ. Then at least (c₂R/2)² pairs of strips cross with line directions at distance ≥ 60° + η′. By (1.21) there are only O_{η′}(R). Contradiction.

*Step 2: the phase is constant.* For |x| < 1 let φ(x) be the phase over x. As the support of ζ is closed and the phase circle compact, φ is continuous on the open disk. Let f be a continuous function on the phase circle and ψ a smooth function with compact support in the open unit disk. We write f(u) for f(phase of u). Consider

  X_R = (1/R) Σ_{Q∈𝓡} Σ_{sides of Q, counterclockwise} ψ(midpoint/R) f(direction) · direction (a vector).

As in Lemma 1.15 the terms telescope along each strip and give X_R = ∫ψ(z)f(u)u dM_R(z, u); the function (z, u) ↦ f(u)u is odd in u. So X_R → ∫ψ(x)f(u)u dM, which is 0, since M lives on 𝕊 by Lemma 1.17(c).
On the other hand take one Q with counterclockwise sides u, w, −u, −w, centre c. Then the midpoints are c − w/2, c + u/2, c + w/2, c − u/2, and by Taylor's formula at c/R its contribution is

  (1/R²)(f(w)w⟨∇ψ, u⟩ − f(u)u⟨∇ψ, w⟩) + O(R⁻³).  (1.24)

For all vectors g: w⟨g, u⟩ − u⟨g, w⟩ = det(u, w)g^⊥. Here det(u, w) = area Q. So (1.24) is (area(Q)/R²)·½(f(u) + f(w))(∇ψ)^⊥(c/R) + O(|f(u) − f(w)|/R²) + O(R⁻³). There are O(R²) rhombi; for all but O_η(R) of them the phases of u and w differ by at most η. So the sum of the errors is at most C ω_f(η) + O_η(1/R) + O(1/R), with ω_f the modulus of continuity of f. Let R → ∞, then η → 0:

  0 = lim X_R = ∫f(φ)(∇ψ(x))^⊥ dζ(x, φ) = ∫_𝔻 f(φ(x))(∇ψ(x))^⊥ dx.

So the continuous function f∘φ has gradient 0 in the sense of distributions on the open disk and is constant. As this holds for every f, φ is constant. ∎

Turn the whole configuration so that φ₀ = 0, and let

  ω_i = 120°·i, u_i = e(ω_i) (i = 0, 1, 2), so that u_0 + u_1 + u_2 = 0.

**Lemma 1.21.** *M is concentrated on the directions ±u_0, ±u_1, ±u_2.*

*Proof.* Suppose not. Then the support of λ contains a triple (z, z′, u) with |z − z′| > c > 0 and the phase of u at a distance > 2η > 0 from 0. As in the proof of Lemma 1.16 there are then at least c′R strips with at least cR rhombi each whose edges have a phase at distance > η from 0. A rhombus lies in two strips. So there are at least c′cR²/2 rhombi with such a pair of sides, each of area ≥ h, and ζ_R gives mass ≥ c′ch/4 to the phases at distance ≥ η from 0. So does ζ, against Lemma 1.20. ∎

### 1.6.2 What the circle prescribes

Parametrize 𝕊 by the direction t of the counterclockwise tangent: x(t) = −e(t)^⊥ = e(t − 90°), x(t)^⊥ = e(t). As M is odd in the direction, there are signed measures η_0, η_1, η_2 on the circle of the t with

  M = Σ_iη_i ⊗ ½(δ_{u_i} − δ_{−u_i}).

By Lemma 1.17(c) they are absolutely continuous with respect to β; so they have no atoms.

**Lemma 1.22.** *η_i = F_i(t)dt, where F_i(ω_i + s) = F(s) and F has period 360°, is even, satisfies F(180° − s) = −F(s), and*

  F(s) = (2/√3) sin s for 0° < s < 60°, F(s) = 2 cos s for 60° < s < 90°.

*Proof.* *First equation:* Σ_iu_iη_i = e(t)dt. To see this take f = 1 and any smooth function ψ on the plane in the computation of Step 2 above; there is then no error from f, and by (B) the rhombi fill 𝔻 up to area o(1). So ∫ψ(x)u dM = ∫_𝔻(∇ψ)^⊥dx, which by the theorem of Gauss and Green is ∫ψ(x(t))e(t)dt (∇ψ integrates to ∫ψ·(outer normal), and the outer normal turned by 90° is the tangent). The left side is Σ_i∫ψ(x(t))u_iη_i(dt).
*Second equation:* Σ_i sgn sin(ω_i − t)·η_i = 0. This is Lemma 1.17(c), as det(e(t), u_i) = sin(ω_i − t) and both u_i and −u_i contribute ½sgn sin(ω_i − t).

*Solution.* Let ε_i(t) = sgn sin(ω_i − t). Leave out the six angles at which one of these is 0; the η_i have no atoms. Since Σ_iu_iu_iᵀ = (3/2)·(unit matrix), the densities (2/3)cos(t − ω_i) solve the first equation, and the difference of two solutions is a triple of equal signed measures, since the only linear relations between the u_i are the multiples of u_0 + u_1 + u_2 = 0. So η_i = (2/3)cos(t − ω_i)dt + χ with one signed measure χ. Of the three signs two are equal and one is opposite, so Σε_i = ±1, and the
second equation gives χ = c(t)dt, c(t) = −(Σ_jε_j(2/3)cos(t − ω_j))/Σ_jε_j. So the solution is unique. For t ∈ (0°, 60°) the signs are (−, +, −); as the three cosines have sum 0, Σ_jε_j cos(t − ω_j) = 2cos(t − 120°), so c = (4/3)cos(t − 120°) and F_0 = (2/3)cos t + (4/3)cos(t − 120°) = (2/√3) sin t. For t ∈ (60°, 90°) they are (−, +, +), Σ_jε_j cos(t − ω_j) = −2cos t, c = (4/3)cos t, F_0 = 2cos t.

*Symmetries.* The system is invariant under t ↦ t + 120° with a cyclic change of the indices; so F_i(ω_i + s) does not depend on i. Reflection t ↦ −t with an exchange of the indices 1 and 2 changes all signs ε_i and preserves (2/3)cos(t − ω_i), so it preserves the solution: F_0 is even. Under t ↦ t + 180° all ε_i and all cosines change sign, so c and F_0 change sign. So F_0(180° − s) = −F_0(−s) = −F_0(s). ∎

So F is positive on (−90°, 90°) except at 0 and at finitely many other angles, and negative on (90°, 270°) likewise. The primitive 𝔉(s) = ∫_0^sF has period 360° (the integral of F over a period is 0), satisfies 𝔉(180° − s) = 𝔉(s), and is strictly increasing on [−90°, 90°]. Therefore

  𝔉(s) = 𝔉(s′) if and only if s′ ≡ s or s′ ≡ 180° − s (mod 360°).  (1.25)

### 1.6.3 Three strips that cross pairwise

*Three families.* For i = 0, 1, 2 let g_i be a continuous function on the circle of directions with values in [0, 1], g_i(u_i) = 1 and g_i(u) = 0 if the angle between u and u_i is ≥ 15°. The *family i* consists of the strips, oriented so that the edge direction u of (1.20) has g_i(u) > 0. Since the lines of u_0, u_1, u_2 make angles of 60°, no strip is in two families, nor in one family with both orientations. The line directions of two strips of one family have distance < 30°; so by Lemma 1.14 *the strips of one family are pairwise disjoint*. Let σ_{i,R} be the signed measure on positions
which gives, for each strip of the family i, mass g_i(u)/R to its first point (scaled) and −g_i(u)/R to its last one. Then ∫ψ dσ_{i,R} = 2∫ψ(x)g_i(u) dM_R → 2∫ψ(x)g_i(u) dM = ∫ψ(x(t))F_i(t)dt.  (1.26)

*A circle.* By (B) there are radii ϱ_R < 1 with ϱ_R → 1 such that only o(R) strips have an end in the disk |x| ≤ ϱ_R (scaled): for each j ≥ 2 the disk of radius 1 − 1/(2j) contains at most R/j such ends if R is large enough; let j tend to ∞ slowly. We may choose ϱ_R so that the circle 𝕊_R of radius ϱ_R passes through no midpoint of an edge and no centre of a rhombus and touches no step of a strip. Cut every strip of the three families at 𝕊_R. The parts inside the disk are
*arcs*. An arc that contains an end of its strip is dropped; these are o(R). Each remaining arc is simple, has its two different ends on 𝕊_R and is otherwise inside, and inherits the orientation and the weight g_i(u)/R of its strip. Let σ′_{i,R} be the signed measure on the circle of the t which gives, for each remaining arc of the family i, its weight to the angle t of its first point ϱ_Rx(t), and minus its weight to that of its last point.

*A bound.* For each interval J of angles t, of length |J| in radians,

  |σ′_{i,R}|(J) ≤ C(|J| + 1/R).  (1.27)

For the points where strips meet the arc of 𝕊_R over J lie in rhombi that meet this arc. The scaled rhombi have diameter < 2/R and area ≥ h/R², and disjoint interiors; so at most C(R|J| + 1) of them meet the arc. Each contains one step of each of its two strips, and a segment meets a circle at most twice.

*The limit:* σ′_{i,R} → F_i(t)dt weakly. Let ψ be a Lipschitz function on the plane. The integral ∫ψ dσ_{i,R} is the sum over the strips of weight·(ψ(first point) − ψ(last point)). Cutting a strip at 𝕊_R writes it as a sum over its parts. The dropped arcs contribute o(R)·O(1/R) = o(1). The parts outside the disk contribute at most the Lipschitz constant times (1/R)·(their total scaled length). They lie in rhombi which meet {|x| ≥ ϱ_R}, so in the ring ϱ_R − 2/R ≤ |x| ≤ 1 + o(1) of area o(1).
There are o(R²) such rhombi, each with two steps of scaled length 1/R; so this contribution is o(1). Hence ∫ψ(ϱ_Rx(t)) dσ′_{i,R} = ∫ψ dσ_{i,R} + o(1), and replacing ϱ_Rx(t) by x(t) costs o(1) by (1.27). With (1.26) the claim follows for the functions ψ(x(t)), ψ Lipschitz; these are dense in the continuous functions on the circle, and (1.27) bounds the total variations.
Moreover, *if J_R are intervals whose ends tend to the ends t₁ ≠ t₂ of an interval J, then σ′_{i,R}(J_R) → ∫_JF_i dt*: approximate the indicator of J by a continuous function that differs from it only near t₁ and t₂, and use (1.27) there.

*Exact cancellation.* Let an arc of the family i have its ends at the angles t₁, t₂, and let J be the open interval from t₁ to t₂ (either one of the two). Then σ′_{i,R}(J) = 0. For another arc of the family is disjoint from the given one: if it belongs to another strip by the above, if to the same strip because a strip is a simple curve. The given arc divides the disk; so both ends of the other arc lie in J or both outside, and in the first case its two weights cancel.

*Where the arcs end.* Let d = 7.5°. By Lemma 1.22, ∫F_i over (ω_i − d, ω_i + d) is 4(1 − cos d)/√3 > 0. So for large R, σ′_{i,R} gives this interval a positive mass, and there is an arc of the family i that starts at an angle in it. We claim: *for large R each such arc ends at an angle within 2d of ω_i + 180°.* Otherwise there are such arcs, for infinitely many R, that start at angles t₁(R) → a, |a − ω_i| ≤ d, and end at angles t₂(R) → b, with b not within d of ω_i + 180°.
- If b ≠ a: by the exact cancellation and the limit, ∫_a^bF_i = 0, so 𝔉(a − ω_i) = 𝔉(b − ω_i), and by (1.25) b − ω_i ≡ 180° − (a − ω_i). So b is within d of ω_i + 180°. Contradiction.
- If b = a: the ends are two different points of 𝕊_R which tend to one point x(a), so the line through them tends to the tangent there, whose direction e(a) is within d = 7.5° of the line of u_i. But the vector from the first to the last point of the arc is a sum of steps and parts of steps, each within 30° of u^⊥ with u within 15° of u_i, so within 45° of u_i^⊥. So it makes an angle ≥ 45° with the line of u_i. Contradiction.

*The contradiction.* For large R choose for each i an arc 𝒜_i of the family i that starts within d of ω_i. The six angles ω_i, ω_i + 180° are the multiples of 60°, and the ends of the arcs are within 2d = 15° of them. In the cyclic order we meet: start of 𝒜_0 (0°), end of 𝒜_2 (60°), start of 𝒜_1 (120°), end of 𝒜_0 (180°), start of 𝒜_2 (240°), end of 𝒜_1 (300°). The ends of each two of the three arcs alternate on 𝕊_R. So each two of them meet inside the disk. They belong to three different strips, which cross pairwise. This contradicts Lemma 1.14, and
proves Proposition 1.19. ∎

So (A) of Lemma 1.18 holds, along a subsequence, to which we pass.

## 1.7 Outside the large cell there are O(R) core points

P is the large cell of case (A), p = k_P. The other exceptional cells are the *small cells*; w_sm denotes their total weight and f their number. So P/R → 𝔻, F/R → 𝔻, w_sm = o(R), and since w(P) ≥ p − 4, Lemma 1.10 gives

  w_sm ≤ q − p + 4,  f ≤ w_sm,  Σ_{small}k_Q ≤ 5w_sm.  (1.28)

All rhombi and small cells lie in F ∖ int P, which lies in a ring R(1 − κ_R) ≤ |x| ≤ R(1 + κ_R), κ_R → 0. By (1.17), applied to F and to P, *every side of F and every side of P has the direction ±(x/|x|)^⊥ + o(1), x any point of it.*

◇ **Lemma 1.23.** *Consider the strips that have an end on a side of F or on a side of P ("boundary strips"). For large R:*
(a) *they have length o(R), uniformly; all along such a strip its edge direction is ±(x/|x|)^⊥ + o(1) at the current point x;*
(b) *none has both ends on F, and none has both ends on P;*
(c) *no two of them cross.*

*Proof.* Let a strip start at x₀ on a side of F. Its edge direction is ±(x₀/|x₀|)^⊥ + o(1), and it goes into F, so by (1.20) all its steps are within 30° + o(1) of −x₀/|x₀|. As long as it has made at most R/10 steps its point x has |x − x₀| ≤ R/10, so the directions of x and x₀ differ by less than 6°, and each step lowers |x| by at least cos 37° > 1/2. But |x| can only change by 2κ_RR. So it ends after at most 4κ_RR = o(R) steps. This is (a), and it also
shows that the last step has a radial component ≤ −1/2. If the strip ended on a side of F, its last step would lead from inside F across that side, so it would have a positive product with the outer normal, which is x/|x| + o(1); and this product would be ≤ −1/2 + o(1). Contradiction. A strip that starts on P goes outwards, and the same argument applies with the signs reversed. For (c): at a common rhombus near x both edge directions would be ±(x/|x|)^⊥ + o(1), against Lemma 1.14. ∎

A boundary strip with one end on a (unit) side of F and one end on P is a *connecting strip*. Every other strip has at least one end on a side of a small cell; so there are at most 5w_sm of them, the *loose strips*. By (c) two connecting strips do not cross. So each rhombus lies on a loose strip, and a strip has at most 2R/h rhombi:

  |𝓡| ≤ 5w_sm·2R/h = O(Rw_sm).  (1.29)

**Lemma 1.24.** *If w_sm → ∞ along a subsequence, then |𝓡| = o(Rw_sm) along it.*

*Proof.* Pairs of loose strips cross at most (5w_sm)² = o(Rw_sm) times, as w_sm = o(R). Let δ > 0. If a loose strip crosses a connecting strip and the distance of the line directions is < 60° + δ, then the line direction of the connecting strip, which is that of the side of F where it starts, lies in one of two intervals of length δ. The sides of F with directions in given four intervals of length δ modulo 360° have, by (1.17) and (1.18), total length ≤ (4δ + o(1))R, uniformly in the intervals; each has length ≥ 1. So each loose strip has at
most (4δ + o(1))R such crossings, and together there are at most 5w_sm(4δ + o(1))R. By (1.21) there are O_δ(R) other crossings. So limsup |𝓡|/(Rw_sm) ≤ 20δ for every δ > 0. ∎

**Proposition 1.25.** *w_sm = O(1), q − p = O(1), |𝓡| = O(R), v = |𝓡| + O(R) = O(R), and t = O(1). The added sides of F have bounded length, except possibly one that belongs to P.*

*Proof.* If P has no added side let P⁺ = P. If P has the added side yy′, let P⁺ be the union of P and the cap that the line yy′ cuts off K on the other side. In this case P⁺ is convex: y and y′ are vertices of K, so the line yy′ meets K only in the segment yy′; hence a segment from a point of P to a point of the cap, which lies in K, passes through the segment yy′. Put ξ = 2πR − per P⁺.

*Perimeter:* ξ ≥ q − p. In the first case per P⁺ = p and 2πR ≥ per F ≥ q. In the second case let ℓ be the length of the part of ∂K beyond yy′. Then per P⁺ = p − 1 + ℓ, and per K ≥ q − 1 + ℓ, since the parts of ∂K over the other q − 1 sides of F have length ≥ 1; and per K ≤ 2πR. With (1.28), ξ ≥ q − p ≥ w_sm − 4.

*Area:* K consists of P⁺, the rhombi (area ≤ 1 each), the small cells, and the caps cut off by the sides of F other than an added side of P. A small cell has area ≤ k_Q², together ≤ (5w_sm)². A cap over a side of length d has area ≤ d² by section 1.3.3 (all sides are o(R)). The unit sides give O(R). An added side which is not on P belongs to a small pocket and is not longer than the chain of its other sides; so these give at most (5w_sm)². Therefore by Lemma 1.12

  πR² − area P⁺ ≤ O(R) + O(w_sm²) + |𝓡|.

*Isoperimetric inequality:* area P⁺ ≤ (2πR − ξ)²/(4π), so πR² − area P⁺ ≥ Rξ − ξ²/(4π) ≥ Rξ/2 if ξ ≥ 0, since ξ ≤ 2πR. So, if w_sm ≥ 4,

  (R/2)(w_sm − 4) ≤ (R/2)ξ ≤ O(R) + O(w_sm²) + |𝓡|.  (1.30)

If w_sm were unbounded, we would have w_sm → ∞ on a subsequence. Divide (1.30) by Rw_sm: the left side tends to 1/2, the right side to 0 by Lemma 1.24 and w_sm = o(R). Contradiction. So w_sm = O(1), and |𝓡| = O(R) by (1.29). If ξ ≥ 0, the second inequality in (1.30), which needs only ξ ≥ 0, gives ξ = O(1); so q − p ≤ ξ ≤ O(1) in any case; and q − p ≥ w_sm − 4 ≥ −4. The equation v = |𝓡| + O(R) is in the proof of Lemma 1.12. Each added side belongs to a small pocket or to P; so t ≤ f + 1, and those on small cells have length ≤ Σ_{small}k_Q. ∎

So there are O(1) small cells and O(1) loose strips, and the small cells have O(1) sides and bounded diameters. Pass to a subsequence along which q − p, w_sm, f, t, the number of the loose strips, and the numbers q − m_D and m₁ + m_D − 2v + 2 are constant. (They are bounded integers: by Lemma 1.10 and p − 4 ≤ w_tot = q − 2((q − m_D) + (m₁ + m_D − 2v + 2)) the last two are at most (q − p + 4)/2, and they are ≥ 0 by Proposition 1.4.)

## 1.8 Either P = F, or a layer of rows

All distances are now in the original units.

(1.31) *A core point that is not a vertex of P has distance ≥ h from P.* It does not lie in P, since int P contains no core point and no core point lies on an open edge. Let x be the nearest point of P. If x is a vertex of P, the distance is ≥ 1. If x is on an open unit side, it is within 1/2 of an end of that side, and the distance is at least √(1 − 1/4) = h. It is not on an open added side, since beyond it lies the outside of F.

(1.32) *If P has only unit sides, then a point y of A in the interior of P has distance ≥ h from every supporting line of P.* The same argument shows that y has distance ≥ h from ∂P. So the disk of radius h about y lies in P, and so on one side of every supporting line.

### 1.8.1 A common vertex

**Lemma 1.26.** *If F and P have a common vertex, for a large member of the sequence, then A is a bare hoop.*

As no member is a bare hoop, F and P have no common vertex for large R.

*Proof.* *Near a common vertex z every core point is a vertex of P.* Let y be a core point with |y − z| ≤ 2 and take coordinates with origin z and vertical axis along z/|z|. By (1.17) for F, y has height ≤ o(1). By (1.18) the part of ∂P over the abscissas in [−3, 3] is the graph of a function that is 0 at 0 and has slopes o(1), and P contains the points below it, down to depth 3, say. If y were not in P it would be above this graph, at distance o(1) from P, against (1.31). So y ∈ P, and y is a vertex of P. The o(1) is uniform in z.

*All vertices of P are vertices of F.* Let z be a common vertex and z′ a vertex of P joined to z by a unit side of P. All unit neighbours of z′ are within 2 of z, so they are vertices of P. A vertex of P is not in the interior of the convex hull of other vertices of P. So by Proposition 1.4(b) z′ is a vertex of F. The unit sides of P form a connected chain or the whole boundary. So step by step all vertices of P are vertices of F.

*P = F.* Let x, x′ be vertices of F at distance 1. By (1.18) the shorter part of ∂F between them has length 1 + o(1) < 2, so it contains no further vertex of F, sides being ≥ 1: *two vertices of F at distance 1 are the ends of a side of F.* So all unit sides of P are sides of F, and so is an added side of P. Hence ∂P ⊂ ∂F and P = F. All core points lie in F = P, so they are vertices of P.

*P is not a pocket.* Otherwise let z be an end of the chain of unit sides of P = F. Its unit neighbours are vertices of F at distance 1, so ends of sides of F at z; one of the two sides at z is the added side. So z has exactly one unit neighbour z₁. By Proposition 1.4(e), c(z − z₁) = Σβ_j(z − z_j) with c, β_j > 0 and diametral partners z_j of z. The left side has a direction ±(z/|z|)^⊥ + o(1). But z_j = −z + o(R), so the right side has the direction z/|z| + o(1). Contradiction.

*The conclusion.* So F has only unit sides, the core is the set of the vertices of F, all of which are in diametral pairs, and the unit pairs are exactly the sides of F. All other points of A are free. None of them lies outside F: it would be in a cap of K over a unit side of F, and by (1.19) at distance < 1 from an end of the side. (K/R → 𝔻, and the ends are vertices of K.) So conv A = F. None lies on a side of F. So A is a bare hoop. ∎

### 1.8.2 Disjoint boundaries: the strip count

From here to the end of section 1.9 F and P have no common vertex. Then P is not a pocket, since the ends of an added side are vertices of F. So P has p unit sides, and its vertices, being core points that are not vertices of F, lie in the interior of F by Proposition 1.4(b). So P lies in the interior of F, and ∂P ∩ ∂F = ∅. Put

  d₁ = q − m_D ≥ 0, d₂ = m₁ + m_D − (2v − 2) ≥ 0.

By Lemma 1.10 w_tot = 4v − 2m₁ − q − 4 = 2m_D − q − 2d₂ = q − 2(d₁ + d₂), so

  w_sm = q − p + 4 − 2(d₁ + d₂).  (1.33)

◇ **Lemma 1.27.** *t + d₁ + d₂ ≥ 3.*

*Proof.* The unit pairs with both ends among the vertices of F are the q − t unit sides (two vertices of F at distance 1 are the ends of a side, as in the proof of Lemma 1.26). Consider the other m₁ − (q − t) unit pairs and their equations ⟨p_i − p_j, u_i − u_j⟩ = 0 for velocities u of the v − q core points inside F, the vertices of F being held at rest. A solution, extended by 0 to the vertices of F, is a mixed flex of the core, since diametral pairs join vertices of F only. By Proposition 1.4(c)
it is Euclidean, and it is 0 at two points; so it is 0. So these equations, in 2(v − q) unknowns, have rank 2(v − q). They satisfy a non-trivial linear relation: the equilibrium (1.3) of the stress of Proposition 1.4(e) at the points inside F involves only these pairs, all with positive weights, and there are such pairs, the sides of P. So m₁ − (q − t) ≥ 2(v − q) + 1. Now m₁ = 2v − 2 + d₂ − m_D = 2v − 2 + d₂ − q + d₁. Insert this. ∎

**Long strips.** A loose strip that is a boundary strip, and a connecting strip, crosses only loose strips that are not boundary strips (Lemma 1.23(c)), each at most once; so it has bounded length, O(1). For the other loose strips (both ends on small cells) pass to a subsequence along which their number is constant and their lengths divided by R converge. Those with a positive limit are the *long strips*; let N be their number.

**Lemma 1.28.** *N ≤ 2(q − p) + 7.*

*Proof.* At most p sides of F are ends of connecting strips. Each of the other, at least q − p, sides of F is either a side of a small cell, or the end of a strip whose other end is on a small cell (Lemma 1.23(b)). In this way we get at least q − p different sides of small cells. The 2N ends of the long strips are further sides of small cells, different from those: different ends of strips are different sides, a long strip has no end on F, and a side of F which belongs to a small cell is not on a rhombus. (A side of a cell means here a pair of cell and side.) So

  2N + (q − p) ≤ Σ_{small}k_Q = w_sm + 4f − 2t ≤ 5w_sm − 2t,

as the t pockets are all small cells. With (1.33): 2N ≤ 4(q − p) + 20 − 10(d₁ + d₂) − 2t, so N ≤ 2(q − p) + 10 − 5(d₁ + d₂) − t ≤ 2(q − p) + 10 − (d₁ + d₂ + t), and Lemma 1.27 ends the proof. ∎

### 1.8.3 The thickness of the layer as a function of the angle

For an angle θ let ρ_F(θ), ρ_P(θ) be the distances from 0 to ∂F and to ∂P in the direction e(θ), and H_R(θ) = ρ_F(θ) − ρ_P(θ) > 0. By (1.17)

  the one-sided derivatives of ρ_F and ρ_P with respect to θ are o(R).  (1.34)

So H_R changes by o(1) when θ changes by O(1/R).

◇ **Lemma 1.29.** *Along a subsequence there are N closed intervals I_1, …, I_N of angles, of positive length, and angles α_1, …, α_N, with I_j ⊂ [α_j − 30°, α_j + 30°], a finite set 𝒵 of angles that contains the ends of all I_j, and a continuous function H on the circle, such that H_R → H uniformly, and, with*

  r(θ) = the number of the j with θ ∈ I_j (θ ∉ 𝒵),

(a) *H(θ) = Σ_{j: θ∈I_j}cos(θ − α_j) and r(θ) ≥ 1 for every θ ∉ 𝒵;*
(b) *q − p ≤ ∫_0^{2π}H(θ)dθ + o(1);*
(c) *the number of the points of A outside P is R∫_0^{2π}r(θ)dθ + o(R).*

*Proof.* Let 𝒮 be the set of the strips with both ends on small cells; their number is constant, ≤ C. By section 1.8.2 all connecting strips have length O(1), so their points have polar angles within O(1/R) of each other. Let θ_S denote the polar angle of the midpoint of the side of F at which the connecting strip S starts.

*How a strip T ∈ 𝒮 runs.* Call a step of T *ordinary* if it is in a rhombus that T shares with a connecting strip. All but at most C steps are ordinary, since T crosses each loose strip at most once. At an ordinary step the edges of the connecting strip have the direction ±(x/|x|)^⊥ + o(1) by Lemma 1.23(a), and the step of T is parallel to them. The edges of T have a fixed line direction. Choose a unit vector e(α) on it, and orient T so that its steps are within 30° of e(α)^⊥. At an ordinary step at the
polar angle θ the step is ±e(θ)^⊥ + o(1), so θ is within 30° + o(1) of α or of α + 180°. These two ranges are 120° − o(1) apart, a step changes θ by O(1/R), and only C steps are not ordinary; so T stays in one of the two ranges up to O(1/R). If T has an ordinary step, replace α by α + 180° if necessary, reversing T, so that the range is the one about α =: α_T. Then every ordinary step is e(θ)^⊥ + o(1), and it raises θ by (1 + o(1))/R. So the polar angle along T
runs from its first value θ⁻_T to its last value θ⁺_T, monotonically up to O(1/R), and

  θ_T^± ∈ [α_T − 30° − o(1), α_T + 30° + o(1)], length(T) = R(θ_T⁺ − θ_T⁻)(1 + o(1)) + O(1).  (1.35)

Number the strips of 𝒮 in each member. Pass to a subsequence along which, for each number, the strip T with this number either always or never has an ordinary step, and in the first case α_T, θ_T^± converge (a T with no ordinary step has length ≤ C and crosses no connecting strip). The limit intervals [θ_T⁻, θ_T⁺] of positive length are those of the long strips: they are I_1, …, I_N, with α_1, …, α_N. Let 𝒵 be the set of all the limits of the θ_T^±, those of the intervals that shrink to a point included.

*Which T cross a connecting strip S.* A connecting strip crosses only strips in 𝒮. If S and T cross, then θ_S is within c₀/R of [θ_T⁻, θ_T⁺], c₀ a constant, as both strips pass through a common point and the angles along S vary by O(1/R). Conversely let θ_T⁻ + c₀/R < θ_S < θ_T⁺ − c₀/R, with c₀ large. The part of the ring F ∖ int P at polar angles within 45° of α_T is a topological disk; S is a curve in it from the outer to the inner boundary curve and separates it into two parts. T stays in this disk and has its first point in one part and its last in the other. So T crosses S.  (1.36)

*The translation along S.* Going along S from F to P each step is a unit vector parallel to the edges of the strip T crossed there, so it is ±e(α_T), and by the proof of Lemma 1.23 it has a negative product with e(θ_S). As |θ_S − α_T| ≤ 30° + o(1), it is −e(α_T). So the total translation is −Σe(α_T), over the strips T that S crosses, at most C of them. Its starting point is on ∂F at the polar angle θ_S, its end point on ∂P at a polar angle θ_S + O(1/R). With (1.34),

  H_R(θ_S) = Σ_{T crosses S}cos(θ_S − α_T) + o(1), uniformly in S.  (1.37)

The sum is not empty: S has at least one rhombus.

*Convergence.* All but O(1) of the sides of F are starting sides of connecting strips, since each other one is a side of a small cell or an end of a loose strip. All sides of F have bounded length. So the angles θ_S follow each other round the circle at distances O(1/R). By (1.36) it can only be uncertain whether S crosses T when θ_S is within c₀/R of θ_T⁻ or θ_T⁺, which holds for O(1) of the S; so the set of the strips T crossed by S changes only O(1) times when S runs once round the ring. Between two changes the sum in (1.37) is a Lipschitz function of θ_S with constant C, and at a change H_R changes by o(1), by (1.34). Hence |H_R(θ) − H_R(θ′)| ≤ C|θ − θ′| + o(1) uniformly for
all θ, θ′, and H_R ≤ C + 1. By the argument of Arzelà and Ascoli a subsequence of H_R converges uniformly to a function H with Lipschitz constant C. If θ ∉ 𝒵, then for large R every S with θ_S near θ crosses exactly the strips T that belong to the I_j ∋ θ, by (1.36). So (1.37) gives (a), and r(θ) ≥ 1. The inclusion I_j ⊂ [α_j − 30°, α_j + 30°] is the limit of (1.35).

*(b).* For a direction θ let x be a point of F with ⟨e(θ), x⟩ maximal, and θ′ its polar angle; θ′ = θ + o(1) by (1.17). The point y = ρ_P(θ′)e(θ′) is in P. So the support functions satisfy max_F⟨e(θ), ·⟩ − max_P⟨e(θ), ·⟩ ≤ ⟨e(θ), x − y⟩ ≤ H_R(θ′) = H(θ) + o(1), uniformly. Integrate over θ; the integral of the support function is the perimeter (Cauchy). So q − p ≤ per F − per P ≤ ∫H + o(1).

*(c).* The core points outside P are v − p in number. By Euler's formula the number of the cells is |𝓡| + f + 1 = m₁ + t − v + 1, and 2m₁ = 4v − q − 4 − w_tot by Lemma 1.10, with w_tot = w_sm + p − 4. So 2|𝓡| = 2v − q − p − w_sm + 2t − 2f, and v − p = |𝓡| + (q − p)/2 + O(1) = |𝓡| + O(1). Each rhombus is a crossing of a connecting strip with a strip of 𝒮, or of two loose strips; the crossings of the second kind are O(1) in number.
The number of the first kind is the number of the ordinary steps of the strips of 𝒮, which by (1.35) is RΣ_T(θ_T⁺ − θ_T⁻) + o(R) = RΣ_j|I_j| + o(R) = R∫r + o(R).
Free points outside P: they are not in rhombi (proof of Lemma 1.12) and not in the caps of K over unit sides of F, by (1.19). They are in small cells or in the caps over the t added sides; these are O(1) sets of bounded diameter and hold O(1) points. ∎

### 1.8.4 Two opposite directions with room

For θ ∉ 𝒵 let s(θ) = H(θ) − h·r(θ) = Σ_{j: θ∈I_j}(cos(θ − α_j) − h). As I_j ⊂ [α_j − 30°, α_j + 30°] and the ends of I_j are in 𝒵, every term is > 0. So

  s(θ) > 0 for every θ ∉ 𝒵.  (1.38)

**Lemma 1.30.** *There is an angle θ with θ, θ + 180° ∉ 𝒵 and s(θ) + s(θ + 180°) > 1 − h.*

*Proof.* Suppose that s(θ) + s(θ + 180°) ≤ 1 − h whenever θ, θ + 180° ∉ 𝒵.

*Constant number of rows.* Then 0 < s ≤ 1 − h outside a finite set, by (1.38) and continuity. So H(θ) lies in the closed interval [hr, hr + 1 − h], r = r(θ). For different integers r these intervals are disjoint, as 1 − h < h. H is continuous on the circle. So r(θ) is a constant r₀ ≥ 1. Integrating the assumption over a half circle,

  ∫_0^{2π}s ≤ π(1 − h), and q − p ≤ 2πhr₀ + π(1 − h) + o(1)  (1.39)

by Lemma 1.29(b).

*Few strips:* N ≤ 18r₀. If r₀ = 1, (1.39) gives q − p ≤ π(1 + h) + o(1) < 5.87 for large R, so q − p ≤ 5 and N ≤ 17 by Lemma 1.28. If r₀ ≥ 2, N ≤ 4πhr₀ + 2π(1 − h) + 7 + o(1) < 10.9r₀ + 7.9 < 18r₀.

*No I_j has α_j in its interior.* Suppose it has. For small x > 0, s(α_j + x) ≥ cos x − h ≥ (1 − h) − x²/2, as the other terms are > 0. So s(α_j + 180° + x) ≤ x²/2. For small x > 0 the set of the i with α_j + 180° + x ∈ I_i does not change and is not empty; for such an i write α_j + 180° + x − α_i = y_i + x (mod 360°), |y_i + x| ≤ 30°. The terms being > 0, 0 < cos(y_i + x) − h ≤ x²/2 for all small x > 0. With x → 0, cos y_i = h, y_i = ±30°; and y_i = −30°, since y_i + x ≤ 30°. But cos(x − 30°) − h = x/2 + O(x²) (x in radians) is larger than x²/2
for small x. Contradiction.

*The integral of s is too large.* So on I_j the difference θ − α_j runs through an interval of length ℓ_j = |I_j| contained in [−30°, 0°] or in [0°, 30°]. Since the cosine decreases in the modulus,

  ∫_{I_j}(cos(θ − α_j) − h)dθ ≥ ∫_{π/6−ℓ_j}^{π/6}(cos y − h)dy = ½(1 − cos ℓ_j) − h(ℓ_j − sin ℓ_j) =: G(ℓ_j), 0 < ℓ_j ≤ π/6.

G(0) = 0 and G″(ℓ) = ½cos ℓ − h sin ℓ = cos(ℓ + 60°) ≥ 0 on [0, π/6]. So G is convex there and G(ℓ)/ℓ does not decrease. By Σℓ_j = ∫r = 2πr₀ and Jensen's inequality, with ℓ̄ = 2πr₀/N, which lies in [π/9, π/6],

  ∫s ≥ N·G(ℓ̄) = 2πr₀G(ℓ̄)/ℓ̄ ≥ 2πr₀G(π/9)/(π/9) = 18r₀G(π/9) ≥ 18G(π/9).

(The last step asks for G(π/9) ≥ 0.) By 1 − cos ℓ ≥ ℓ²/2 − ℓ⁴/24 and ℓ − sin ℓ ≤ ℓ³/6, G(π/9) ≥ (π/9)²/4 − (π/9)⁴/48 − h(π/9)³/6 > 0.0240. So ∫s > 0.432, whereas π(1 − h) < 0.422. This contradicts (1.39). ∎

## 1.9 The layer can be laid again, with more points and a smaller diameter

**Proposition 1.31.** *F and P have a common vertex.* (This is said for all large members of the sequence in case (A) of Lemma 1.18. In other words, the case of sections 1.8.2 to 1.8.4 occurs for at most finitely many members.)

*Proof.* Suppose not, for infinitely many members, and take the angle θ₀ of Lemma 1.30 as θ. We construct, for a large member of the sequence, a 1-separated set of at least n points with diameter < D. Any n of its points contradict the choice of A.

*A shift.* By (1.38) and Lemma 1.30 there is a number z with max(0, 1 − h − s(θ₀)) < z < s(θ₀ + 180°). s is continuous near θ₀ and θ₀ + 180°. So there are a closed interval J ∋ θ₀ of positive length < 90°, with θ₀ in its interior, such that J and J + 180° are disjoint from 𝒵, and a number τ ∈ (0, 1/10) with

  s(θ) + z ≥ 1 − h + 3τ and s(θ + 180°) − z ≥ 3τ for θ ∈ J.  (1.40)

r is constant on J and on J + 180°. Let I₀ be a closed interval of positive length |I₀| in the interior of J, and let b be the continuous function on the circle with b(θ + 180°) = −b(θ), equal to z on I₀, linear on the two parts of J ∖ I₀ and 0 at the ends of J, and 0 outside J ∪ (J + 180°). So 0 ≤ b ≤ z on J and −z ≤ b ≤ 0 on J + 180°. By (1.38) and (1.40) s + b > 0 outside 𝒵, so H + b = hr + s + b > h there, and by continuity

  H + b ≥ h everywhere.  (1.41)

*The choices, in this order.* (i) σ₀ := τ, and δ := (1 − σ₀²)^{−1/2} − 1 > 0. (ii) An open set 𝒪, a finite union of intervals containing 𝒵 and disjoint from I₀, with ∫_𝒪r ≤ δ|I₀|/4. The rest of the circle is I₀ and a set Θ, the closure of the complement of 𝒪 ∪ I₀, a finite union of closed intervals disjoint from 𝒵, on each of which r is constant. By compactness there is τ′ ∈ (0, τ] with s + b ≥ 4τ′ on Θ. (iii) ε ∈ (0, 1) with ε·max r ≤ τ′. (iv) An integer B ≥ 20 with (7∫r + 6·2πδ)/B ≤ δ|I₀|/4. (v) R → ∞. So all o(1) below are smaller
than any given fraction of the numbers chosen in (i) to (iv).

*What is kept, what is removed.* Keep all points of A in the closed cell P. Remove the others; by Lemma 1.29(c) their number is R∫r + o(R).

*Blocks.* For each of the intervals of Θ and for I₀ cut the part of ∂P over it (polar angles) into blocks of B consecutive full sides; at each end fewer than B + 2 sides are left out. By (1.18) the number of the blocks over an interval J′ is R|J′|(1 + o(1))/B − O(1). For a block use coordinates (ξ, y): origin at its first vertex, the ξ-axis along its first side, y outwards from P. P lies in y ≤ 0. By (1.18) the j-th vertex of P counted from the origin is (j, 0) + o(1) for −10 ≤ j ≤ B + 10.

*New points over Θ.* Let r be the value of the number of rows there. For i = 1, …, r put points at height y = i(h + ε), at the ξ in [3, B − 3] that are in ℤ + ½ if i is odd and in ℤ if i is even. Each row has at least B − 7 points.

*New points over I₀.* Let r be the value of the number of rows there. Put the rows i = 1, …, r − 1 as before, and one more row, of points with ξ = 3 + jς, ς := √(1 − σ₀²), j = 0, 1, …, as long as ξ ≤ B − 3, at the heights (r − 1)(h + ε) + 1 + ε for even j and (r − 1)(h + ε) + 1 + ε + σ₀ for odd j. This row has at least (B − 6)/ς = (B − 6)(1 + δ) points.

*Distances ≥ 1.* Within one block: points of a row over Θ, and of the rows i ≤ r − 1 over I₀, are at distances ≥ 1; neighbouring ones of these rows at distance ≥ √(1/4 + (h + ε)²) > 1; rows further apart at height difference > 2h > 1. In the last row over I₀ neighbours are at distance √(ς² + σ₀²) = 1 and others at distance ≥ 2ς > 1; its height over the other rows is ≥ 1 + ε.
A new point and a vertex of P in the range −10 ≤ j ≤ B + 10: for the first row the horizontal distance is ≥ ½ − o(1) and the vertical one ≥ h + ε − o(1), so the distance is > 1 for large R; for all other rows, the last one over I₀ included, also if r = 1, the height is ≥ 1 + ε or ≥ 2h.
A new point and a kept point in the interior of P: by (1.32) the latter is at height ≤ −h, as the line y = 0 supports P; the height difference is > 2h > 1.
For the other pairs we use polar angles. Let c be the point of ∂P at arc length ξ from the origin of the block; it is (ξ, 0) + o(1), and the direction c/|c| is (0, 1) + o(1). So *a new point (ξ, y) has the same polar angle as c up to o(1/R), and its distance from 0 is |c| + y + o(1)*.  (1.42)
Points of two different blocks belong in this way to points of ∂P whose distance along ∂P is at least 6 − o(1) on both sides; by (1.18) their polar angles differ by at least 5/R; as both are at distance (1 + o(1))R from 0, their distance is > 4. In the same way a new point and a vertex of P with j outside [−10, B + 10] have distance > 4.
Two kept points are points of A. So the new set is 1-separated. The new points are outside P.

*The number of points.* Over an interval of Θ with r rows there are at least R|J′|(1 + o(1))/B − O(1) blocks with at least r(B − 7) points each; over I₀, with r rows, at least R|I₀|(1 + o(1))/B − O(1) blocks with at least (r − 1)(B − 7) + (B − 6)(1 + δ) ≥ r(B − 7) + δ(B − 6). The sum is at least

  R(∫_{Θ∪I₀}r + δ|I₀| − (7∫r + 6·2πδ)/B) − o(R) ≥ R(∫r − δ|I₀|/4 + δ|I₀| − δ|I₀|/4) − o(R) = R(∫r + δ|I₀|/2) − o(R).

For large R this is more than the number R∫r + o(R) of the points removed. So the new set has more than n points.

*The diameter.* We claim that there is ε₀ > 0, independent of R, such that for large R every point of the new set, of polar angle θ, is at distance at most

  ρ_F(θ) + b(θ) − ε₀  (1.43)

from 0. For a point of P the distance is ≤ ρ_P(θ) = ρ_F(θ) − H(θ) + o(1) ≤ ρ_F(θ) + b(θ) − h + o(1) by (1.41). For a new point (ξ, y) it is ρ_P(θ) + y + o(1) = ρ_F(θ) − H(θ) + y + o(1) by (1.42), and θ is within o(1) of the interval of Θ, or of I₀, over which the block lies. So it is enough that y ≤ H + b − τ′ on this interval. Over Θ: y ≤ r(h + ε) ≤ hr + τ′ ≤ hr + s + b − 3τ′. Over I₀: y ≤ (r − 1)(h + ε) + 1 + ε + σ₀ ≤ (r − 1)h + 1 + τ′ + τ, and by (1.40)
H + b = hr + s + z ≥ hr + 1 − h + 3τ = (r − 1)h + 1 + 3τ. This proves the claim, with ε₀ = τ′/2.

Suppose that for infinitely many R the new set has two points X, X′ with |X − X′| ≥ 2R. Both are at distance ≤ R + o(R) from 0. So both distances are R + o(R), and the polar angles θ, θ′ satisfy θ′ = θ + 180° + o(1). Let u = (X − X′)/|X − X′|; then ⟨u, e(θ)⟩ = 1 − o(1) and ⟨u, e(θ′)⟩ = −1 + o(1). Let Z = ρ_F(θ)e(θ) and Z′ = ρ_F(θ′)e(θ′), points of ∂F. By (1.43) X = Z + a e(θ) with a ≤ b(θ) − ε₀, so ⟨u, X⟩ ≤ ⟨u, Z⟩ + (b(θ) − ε₀)⟨u, e(θ)⟩ = ⟨u, Z⟩ + b(θ) − ε₀ + o(1), and likewise −⟨u, X′⟩ ≤ −⟨u, Z′⟩ + b(θ′) − ε₀ + o(1).
Add up; ⟨u, Z − Z′⟩ ≤ diam F ≤ D = 2R, and b(θ′) = b(θ + 180°) + o(1) = −b(θ) + o(1):

  |X − X′| ≤ 2R + b(θ) + b(θ′) − 2ε₀ + o(1) = 2R − 2ε₀ + o(1) < 2R.

Contradiction. So for large R the new set has diameter < D. ∎

*Proof of Proposition 1.3.* Suppose it is false and take the sequence of section 1.1. By Proposition 1.19 and Lemma 1.18 case (A) holds along a subsequence. By Proposition 1.31 F and P have a common vertex for large members of a further subsequence. By Lemma 1.26 such members are bare hoops. But no member of the sequence is one. ∎

## 1.10 From locally least optima to every triangle-free optimum

◇ **Lemma 1.32.** *Let X be a finite set of diameter D ≥ 2 whose convex hull is a strictly convex polygon with k sides, all of length 1, each vertex of which is in a diametral pair of X. Then the width of conv X is at least √(D² − 1) in every direction, and k = ⌊πD⌋.*

*Proof.* Property (1.4) and the cyclic word (1.5) hold for the diametral pairs of any finite set. Take the word for all diametral pairs of X. It contains every vertex of conv X, each in one block of consecutive places, in their cyclic order. So consecutive entries of the word are equal or neighbouring vertices, at distance ≤ 1. Hence two consecutive ones of the directed diameters
p_{a_1} − p_{b_1}, …, p_{a_m} − p_{b_m}, p_{b_1} − p_{a_1} differ, as vectors, by a vector of length ≤ 2. If m = 1, the two are opposite and their difference has length 2D > 2; so m ≥ 2, and the angle Δ from one to the next is strictly between 0° and 180°. So 2D sin(Δ/2) ≤ 2 gives Δ/2 ≤ arcsin(1/D). So every direction is within arcsin(1/D) of the line of some diametral pair, and the projection of this pair to the direction has length at least D cos(arcsin(1/D)) = √(D² − 1). This is the bound for the width. The width
is ≤ D. By Cauchy's formula k, the perimeter, is the integral of the width over the directions in [0, π), so π√(D² − 1) ≤ k ≤ πD. Finally πD − π√(D² − 1) = π/(D + √(D² − 1)) ≤ π/(2 + √3) < 1. So πD − 1 < k ≤ πD. ∎

**Proof of Theorem 1.1.** Let n₁ ≥ n₀ (Proposition 1.3) be so large that D(n) ≥ 2 for n ≥ n₁, and let n ≥ n₁, D = D(n).

*(a).* Let X be any triangle-free optimum of size n, with labels, and let r > 0. Among the triangle-free optima Z of size n with |Z − X| < r, a non-empty family since X is one, let Y_r be one with the fewest active pairs; it exists, the number of active pairs being an integer. Y_r is locally least: if r′ = r − |Y_r − X|, every Z with |Z − Y_r| < r′ has |Z − X| < r. (Here it matters that the ball about X is open.) So Y_r is a bare hoop by Proposition 1.3, whatever r is.

Let r run through a sequence tending to 0. There are finitely many possibilities for the labels x_1, …, x_k of the vertices of conv Y_r, listed counterclockwise from a fixed start, and for a choice of a diametral partner for each. So we may assume that these are the same for all r in the sequence. Now Y_r → X. In X:
- |x_i − x_{i+1}| = 1 (indices mod k), and each x_i is in a diametral pair, as D is the same for Y_r and X. So by (1.4) each x_i is an extreme point of conv X. The x_i are different, since X has n points at mutual distance ≥ 1.
- All points of Y_r lie in the convex hull of the x_i; so do those of X, in the limit. So conv X is the convex hull of the x_i, and its vertices are exactly the x_i.
- For Y_r all points lie on the left of the line from x_i to x_{i+1} or on it; the same holds for X. So the segment x_ix_{i+1} lies on the boundary of conv X, and as both ends are vertices, it is a side.
So conv X is a strictly convex polygon with k sides, all of length 1, and each vertex is in a diametral pair. No other point of X is a vertex, nor does one lie on a side, where it would be at distance < 1 from an end. So all other points are strictly inside. Lemma 1.32 gives the width and k = ⌊πD⌋.

*(b).* Let A be a minimal optimum of size n; it is triangle-free by definition. By (a), applied to A, the hull of A has ⌊πD⌋ sides, which are unit pairs. As in (a), with X = A, there is a bare hoop Y of size n that is an optimum; Y is triangle-free, and by (a) for Y, or by Lemma 1.32, it has exactly ⌊πD⌋ unit pairs. A has at most as many unit pairs as Y. So the unit pairs of A are exactly the sides of conv A. With (a), A is a bare hoop. ∎

**Remark.** The statement (a) does not bound the number of unit pairs in the interior of a triangle-free optimum that is not minimal, and nothing in this section shows that a triangle-free optimum of large size exists or does not exist.

**Self-check.** What each object named with "the" rests on, and the cases at the boundaries.
- Exists: *an optimum of size n*: compactness (section 1.0). *A minimal optimum*: whenever there is a triangle-free optimum; the number of unit pairs is an integer. *Y_r*: X itself is in the open ball. *A stress*: Farkas' lemma and the minimality of D; *one positive on all active pairs*: Lemma 1.9, from local leastness.
- Exists: *the least-norm solution P(b)*: the set of the solutions is closed, convex, and not empty by Ω ⪰ 0. *The two-tree forests*: G₊ is connected (Lemma 1.5) and has at least two vertices.
- Exists: *the large cell P*: case (A) of Lemma 1.18, once Proposition 1.19 excludes (B). *The added side of a pocket*: by definition of a pocket, and exactly one (1.3.1).
- Exists: *the density of M with respect to β + ν*: Radon–Nikodym, with |M| ≤ β + 5ν on positions. *The one-sided limits*: a dense set of allowed cuts, dominated convergence.
- Exists: *an arc that starts near ω_i*: positive net mass 4(1 − cos d)/√3. *The end of a kept arc on the circle*: arcs that contain an end of their strip are dropped.
- Exists: *the strips above an angle θ ∉ 𝒵*: r(θ) ≥ 1, because every connecting strip has at least one rhombus, the boundaries being disjoint. *The shift z*: s > 0 at every θ ∉ 𝒵.
- Boundary cases: one weighted diameter (m = 1: N = 0 in Lemma 1.7; the count (1.6) is clear); two (N = 0); a_i = a_{i+1}, or a_m = b_1 (blocks of the cyclic word); P a pocket (it shares two vertices with F, so Lemma 1.26 applies, and excludes it); one row, r = 1 (Lemma 1.30 with N ≤ 17; in Proposition 1.31 the last row is then the first, at height 1 + ε over the line of the first side); w_sm = 0 (then
  no loose strips, and Lemma 1.28 is not needed: r would be 0, against r ≥ 1, so F and P have a common vertex); D ≥ 2 in Lemma 1.32.
- Order of limits, the main places: in Lemma 1.17, R → ∞ for a fixed L, then L → ∞; in Lemma 1.20, η, r, δ are fixed in this order, then R → ∞; in Lemma 1.24, R → ∞ for a fixed δ, then δ → 0; in Proposition 1.31, σ₀, 𝒪, τ′, ε, B, then R → ∞.
- Only local leastness, triangle-freeness, separation, and the minimality of D among all 1-separated sets of n points were used in Proposition 1.3; the last one four times: in (1.2), for the stress, for πR² ≤ hn, and for Proposition 1.31, where the new set may contain unit triangles.
- No computer certificate is used in this section. The comparisons of numbers that ask for care are 18·G(π/9) > 0.432 > 0.422 > π(1 − h), π(1 + h) < 6, and 10.9r₀ + 7.9 < 18r₀ for r₀ ≥ 2.

**Credit.** The whole line of this section is due to the outside draft named at the head: the choice of a set with the fewest active pairs, the cost k − 4 of a cell, the half-plane count, the strips and their crossing rule, the two one-sided cuts (Lemma 1.17), the exclusion of the filled disk by three crossing strips, the linear bound, the thickness function, the pair of
opposite directions, the repacking, and the remark that locally least optima lie near every triangle-free optimum. The draft states that it had AI assistance (OpenAI Codex), and names for the stress approach the work of Das and the open research archive "Erdős Problem 99 project" of C. Davis and contributors (github.com/1337isnot1337/erdos-99). Part (b) of Theorem 1.1, the number ⌊πD⌋, and
Corollary 1.2 are deductions made in the present project. Changes against the draft: the text is new; the proof with arcs cut from the finite sets is the only one given in 1.6.3; the crossing of long and connecting strips is proved by separation in the ring (1.36) in place of an ordering argument; the width bound is stated for every set with a unit hull (Lemma 1.32).

# 2. Limits: the measure, the classes, the collars

Source: `GLUE:FINE`, `FLOOR30:GRAIN`, `L9_SHORT.md` section 2, with the fixes of the reviews sk281, sk282, sk283, sk286. New here: one proposition for a general scale H_n, proved by D2 and D5 alone, and a shorter proof of Lemma 2.3 (ii).

## 2.1 The general setting

*Data.* Numbers H_n → ∞; a bounded open set G ⊂ ℝ²; for each n a 1-separated set Y_n with a Delaunay triangulation 𝒯_n and an isometry of the plane, by which we read Y_n in coordinates such that the following holds. ("Scaled" means: divided by H_n.) There is a number M such that for every compact set K ⊂ G and all n ≥ n(K)

 the triangles of 𝒯_n that meet H_nK are admissible, cover H_nK, and have total excess ≤ M·H_n.  (2.1)

*The measure.* m_n := (1/H_n)·Σ ex(T)·(unit mass at the centroid of T, scaled), over the triangles that meet H_nK for one of the compact sets K = {z ∈ G : dist(z, ∂G) ≥ 1/j} with j ≤ j(n), where j(n) → ∞ so slowly that (2.1) holds for this K. A subsequence converges vaguely on G to a measure m with m(G) ≤ M. For a closed disk B ⊂ G of radius s,

 limsup_n (1/H_n)·(the excess of the triangles that meet H_nB) ≤ m(B),  (2.2)

because their centroids lie in the scaled disk enlarged by 2/H_n, and m(B) is the limit of m of the enlarged disks.

*Four uses.* (I) H_n = R_n, G = 𝔹 the open unit disk, Y_n = A_n (Sections 2.5, 5, 7, 8, 9.9, 9.10). (II) H_n = √D_n and (III) H_n = the length of a run of rim sides, G a block under the rim (Sections 6 and 9.9). (IV) H_n = the length of a box, G the open box, Y_n any 1-separated sets (Section 9.5).

## 2.2 Classes

> ◇ **Proposition 2.1.** After passing to a subsequence there are countably many disjoint Borel sets E_1, E_2, … ⊂ G, the *classes*, that cover G up to area 0, and directions θ_i^n ∈ Θ with θ_i^n → θ_i (n → ∞), such that:
> (a) H_n·d(θ_i^n, θ_j^n) → ∞ for i ≠ j. (θ_i = θ_j is allowed.)
> (b) For almost every x ∈ E_i there is s_x > 0 such that for every closed disk B(y, s) with rational centre and radius, |x − y| ≤ s/4 and s ≤ s_x, and for all n ≥ n(B), a unit lattice L_n(B) fits Y_n on H_nB up to σ₁ with share ε₁, and H_n·d(dir L_n(B), θ_i^n) stays bounded as n → ∞. Here σ₁ := min(σ_a, 1/10), σ_a the constant of Theorem D5, and ε₁ := 1/1000.
> (c) Each E_i has finite perimeter in G, and Σ_i Per(E_i; G) ≤ C·M.

*Proof.* Let ϑ be the number of Theorem D2 for the σ₁, ε₁ of (b). Call a closed disk B ⊂ G of radius s with rational centre and radius *clean* if m(B) ≤ ϑs/2. There are countably many. By (2.2) and D2, for n ≥ n(B) a unit lattice L_n(B) fits Y_n on H_nB up to σ₁ with share ε₁. By a diagonal choice pass to a subsequence for which, for all clean B, B′, the directions dir L_n(B) converge and H_n·d(dir L_n(B), dir L_n(B′)) has a limit in [0, ∞]. Write B ∼ B′ if this limit is finite. By the triangle inequality this is an equivalence relation; it has countably many equivalence classes. Choose one disk B_i in each and put θ_i^n := dir L_n(B_i) (any value for n < n(B_i)). This gives (a).

**(2.3)** *If B, B′ are clean, with radii s ≥ s′ ≥ s/2, and B ∩ B′ contains a disk of radius (3/4)s′, then B ∼ B′.* On that disk both lattices fit with shares ≤ ε₁(s/(3s′/4))² ≤ 7.2ε₁ < 1/100. By D5 their directions differ by ≤ Cσ₁/(s′H_n).

*The class of a point.* For j ≥ 1 let X_j be the set of the x ∈ G with B̄(x, 1/j) ⊂ G and m(B̄(x, s)) ≤ ϑs/8 for 0 < s ≤ 1/j. As s ↦ m(B̄(x, s)) is continuous from the right, rational s are enough, and x ↦ m(B̄(x, s)) is upper semicontinuous; so X_j is a Borel set. ∪X_j is all of G up to area 0: for t > 0 the set of the x at which m(B̄(x, s))/s ≥ t for arbitrarily small s has length ≤ Cm(G)/t (Vitali), so area 0.
Let x ∈ X_j. A disk B(y, s) with rational data, |x − y| ≤ s/4 and s ≤ 1/(2j) lies in B̄(x, 5s/4), so m of it is ≤ 5ϑs/32 < ϑs/2: it is clean. Two such disks with radii s ≥ s′ ≥ s/2 both contain B(x, 3s′/4). So they are equivalent by (2.3), and by repeated halving all disks of this kind are equivalent. Let x belong to E_i if they are equivalent to B_i. This is (b), with s_x = 1/(2j).
If x, x′ ∈ X_j and |x − x′| ≤ 1/(100j), some disk with radius between 1/(4j) and 1/(2j) is of this kind for both; so they are in the same class. So E_i ∩ X_j is relatively open in X_j, and E_i is a Borel set.

*Perimeter.* Let G′ be open with compact closure in G and r > 0 rational, small against dist(G′, ∂G). Take a grid of closed squares of side r with rational corners. For a square Q that meets G′ let B_Q be the disk of radius 3r round its centre. Call Q *clean* if m(B_Q) ≤ ϑr. Then B_Q is a clean disk (ϑr ≤ ϑ·3r/2); say that Q is of class i if B_Q ∼ B_i. At most Cm(G)/(ϑr) squares are not clean, as every point lies in ≤ C of the B_Q. For two clean squares with a common side, B_Q ∩ B_{Q′} contains a disk of radius 2.5r ≥ (3/4)·3r; so they are of one class by (2.3). Let E_i^r be the union of the clean squares of class i. A side of a square on the boundary of E_i^r in G′ belongs to a square that isn't clean, and it is counted for at most two i. So Σ_iPer(E_i^r; G′) ≤ 8r·Cm(G)/(ϑr) = C·m(G), ϑ being absolute.
As r → 0, for every x ∈ X_j ∩ E_i the square Q with x ∈ Q has B_Q ⊂ B̄(x, 4r), so m(B_Q) ≤ ϑr/2, and B_Q is of the kind considered above: |x − centre| ≤ .71r ≤ 3r/4. So Q is clean and of class i. Hence the indicator functions of E_i^r converge to that of E_i almost everywhere in G′. The perimeter is lower semicontinuous and the sum over i satisfies Fatou's lemma: Σ_iPer(E_i; G′) ≤ C·m(G). Let G′ increase to G. ∎

## 2.3 Boundaries and traces

∂\*E = the reduced boundary of a set of finite perimeter E. **J := ∪_i ∂\*E_i ∩ G.** By (c), H¹(J) ≤ Σ_iPer(E_i; G) < ∞.

> ◇ **Lemma 2.2.** (a) At H¹-almost every x ∈ J exactly two classes E, E′ have x in their reduced boundary, with opposite normals; J has an approximate tangent at x, and density 1; E and E′ have density 1 in the two half disks at x. 
> (b) Let G be a Lipschitz domain. At H¹-almost every x ∈ ∂G exactly one class E *has the trace* at x: |{z ∈ G ∩ B(x, r) : z ∉ E}| = o(r²).
> (c) 2H¹(J) = Σ_iH¹(∂\*E_i ∩ G).

*Proof.* Let first G be a Lipschitz domain. Then each E_i has finite perimeter in ℝ². At a point of ∂\*E_i the set E_i has density ½. Disjoint sets have densities with sum ≤ 1, so a point of G lies in at most two of the ∂\*E_i. At almost every point of ∂G the set G itself has density ½, so the point lies in at most one ∂\*E_i, and there E_i has the trace. So Σ_i|Dχ_{E_i}|(ℝ²) ≤ Σ_iPer(E_i; G) + H¹(∂G) < ∞, the series ΣDχ_{E_i} converges in total variation, and since Σχ_{E_i} = χ_G in L¹ its sum is Dχ_G. On ∂G this says that almost every point lies in some ∂\*E_i: (b). In G it says that at almost every point of J the normals of the ∂\*E_i through it, one or two unit vectors, add up to 0: so there are exactly two and they are opposite. The other statements in (a) are De Giorgi's theorem and the rectifiability of J; (c) follows. For general G use disks in G. ∎

*(The finiteness of the sum of the perimeters is needed in (b): each class having finite perimeter isn't enough.)*

## 2.4 Collars

We use the textbook density theorems for a finite measure ν on the plane: if ν(Σ) = 0 and H¹(Σ) < ∞, then ν(B(x, r))/r → 0 at H¹-almost every x ∈ Σ. And: let Σ be a rectifiable set of finite length and g ≥ 0 a Borel function; if

 liminf_{r→0} ν(B̄(x, r))/(2r) ≥ g(x) at almost every x ∈ Σ,  (2.4)

then ν(X) ≥ ∫_{X∩Σ}g dH¹ for every Borel set X. (The derivative of ν with respect to H¹ on Σ is ≥ g, as Σ has density 1 at almost every one of its points.) The left side of (2.4) is called the **price** of ν at x.

*Rim pieces.* In the uses (I) to (III), ∂G contains a circular arc or a straight segment 𝓡, the *limit rim*, and G lies on one side of 𝓡, locally; in all of them G is a Lipschitz domain, as Lemma 2.2 (b) asks (a disk, a rectangle, or a block between two radii). For x ∈ 𝓡 let ν be the unit normal of 𝓡 at x that points out of G, for x ∈ J one of the two normals.

*Collars.* Let 0 < h_c ≤ 1/8 and ρ > 0. For x ∈ J and the side of ν, S(x, ρ) := {z : |⟨z − x, ν^⊥⟩| ≤ .6ρ, h_cρ ≤ ⟨z − x, ν⟩ ≤ 5h_cρ}. For x ∈ 𝓡, S(x, ρ) := {z : |⟨z − x, ν^⊥⟩| ≤ .6ρ, h_cρ/2 ≤ −⟨z − x, ν⟩ ≤ 3h_cρ}.

> ◇ **Lemma 2.3 (collars).** Let h_c be fixed. For almost every x ∈ J and each side of J there, and for almost every x ∈ 𝓡, the following holds, E being the class on that side, resp. the class with the trace at x.
> (i) m(S(x, ρ))/ρ → 0 as ρ → 0. There are numbers σ(ρ) = σ(x, ρ) → 0 (ρ → 0) such that for n ≥ n(x, ρ) a unit lattice L_{x,ρ} = L_{x,ρ}^n fits Y_n on H_nS(x, ρ) up to σ(ρ) with misfit ≤ σ(ρ)(ρH_n)².
> (ii) For every small ρ, K(x, ρ) := limsup_n H_n·d(dir L_{x,ρ}, θ_E^n) is finite, and **ρ·K(x, ρ) → 0** as ρ → 0.

*Proof.* (i) *x ∈ J.* The measure m restricted to G ∖ J has density 0 at almost every x ∈ J, and so has the part of m on J that is singular to H¹. The rest is f·H¹ on J, f integrable. At almost every x ∈ J, ∫_{J∩B(x,r)}|f − f(x)| = o(r) and H¹(J ∩ B(x, r) ∩ {|⟨z − x, ν⟩| ≥ (h_c/2)|z − x|}) = o(r) by the approximate tangent. S(x, ρ) lies in B(x, ρ) and in the cone {|⟨z − x, ν⟩| ≥ (h_c/2)|z − x|}. So m(S(x, ρ)) = o(ρ). *x ∈ 𝓡:* m is a measure on the open set G and gives 𝓡 the mass 0, so m(B(x, r) ∩ G) = o(r) for almost every x ∈ 𝓡; and S(x, ρ) is a compact part of G for small ρ (if 𝓡 is an arc, its sagitta over the length 1.2ρ is O(ρ²)). The same holds for a slightly larger closed set S⁺(x, ρ) in place of S. *The numbers σ(ρ).* S(x, ρ) is a rectangle whose shape depends on h_c only. So for each integer k ≥ 1 there are an integer N_k and κ_k ∈ (0, 1], depending on h_c and k only, and for each small ρ a chain, as Corollary D3′ asks, of N_k disks in S⁺(x, ρ) with radii between κ_kρ and ρ, which leaves out so small a share of S(x, ρ) that this part, scaled up by H_n, holds at most (1/(2k))(ρH_n)² points of Y_n and at most as many sites of any unit lattice, for n ≥ n(ρ, k). Let ϑ_k be the ϑ of D3′ for 1/k, 1/(2k), κ_k, N_k in the place of σ, ε, κ₀, N. Put σ(ρ) := 1/k for the greatest integer k ≤ 1/ρ with m(S⁺(x, ρ′)) ≤ ϑ_kρ′/2 for all ρ′ ∈ (0, ρ], and σ(ρ) := 1 if there is none (then (i) says nothing). As m(S⁺(x, ρ))/ρ → 0, each k serves for all small ρ; so σ(ρ) → 0. If σ(ρ) = 1/k with k as described, then by (2.2) the excess on each disk of the chain is ≤ ϑ_kρH_n for n ≥ n(x, ρ), so large that also ρH_n ≥ 1/ϑ_k and that the triangles which meet these disks are admissible and cover them (2.1), and D3′ with H = ρH_n gives one unit lattice that fits Y_n on all of them up to 1/k with misfit ≤ (1/(2k))(ρH_n)². With the part left out the misfit on H_nS(x, ρ) is ≤ σ(ρ)(ρH_n)².

(ii) *Finite.* Fix ρ so small that σ(ρ) ≤ c₁h_c with a small absolute c₁, and that E fills more than 6/10 of S(x, ρ); this holds for all small ρ since E has density 1 at x in the half disk concerned. By Proposition 2.1 (b) and Vitali's theorem there are finitely many disjoint clean disks B(y_l, s_l) ⊂ S(x, ρ) of class E that cover 5/6 of E ∩ S(x, ρ), so with Σπs_l² ≥ ½|S(x, ρ)| ≥ ch_cρ². For given n the misfit of L_{x,ρ} on their union is ≤ σ(ρ)(ρH_n)² ≤ (1/600)·Σ(s_lH_n)², if c₁ is small; this holds for the points and for the sites, together ≤ (1/300)·Σ(s_lH_n)². So for some l = l(n) both are ≤ (s_lH_n)²/300. On this disk L_{x,ρ} and L_n(B(y_l, s_l)) both fit, and D5 says that their directions differ by ≤ C/(s_lH_n). The latter is within C_l/H_n of θ_E^n. There are finitely many l. So K(x, ρ) < ∞.
*Small.* For ρ/2 ≤ ρ′ ≤ ρ the sets S(x, ρ) and S(x, ρ′) have a disk of radius ch_cρ in common (heights h_cρ to 2.5h_cρ, resp. depths h_cρ/2 to 1.5h_cρ). Let σ₂(ρ) := sup_{ρ′≤ρ}σ(ρ′), which tends to 0, and take ρ so small that σ₂(ρ) ≤ σ_a and σ₂(ρ) ≤ c′h_c², c′ a small absolute number. Then the misfits of both lattices are ≤ σ₂(ρ)(ρH_n)² ≤ (ch_cρH_n)²/100, so on the common disk both fit with shares ≤ 1/100, and by D5 the directions of L_{x,ρ}, L_{x,ρ′} differ by ≤ Cσ₂(ρ)/(h_cρH_n). So K(x, ρ′) ≤ K(x, ρ) + Cσ₂(ρ)/(h_cρ), and g(ρ) := sup_{ρ/2≤ρ′≤ρ}ρ′K(x, ρ′) satisfies g(ρ/2) ≤ ½ρK(x, ρ) + Cσ₂(ρ)/h_c ≤ ½·g(ρ) + Cσ₂(ρ)/h_c, up to a factor in the last C. So g(ρ₀2^{−j}) → 0. ∎

*Where the fine classes are needed:* if classes were defined by the limit directions θ_i only, K(x, ρ) could be infinite, and two lattices of one "class" could differ by a turn that is large against 1/H_n.

## 2.5 The hoops

From here to the end of Section 8, and in Sections 9.9 and 9.10, **A_n are bare hoops that are minimal optima, with D_n → ∞.** F_n, k_n, R_n = D_n/2 belong to A_n. The index is often left out. The centre of C5 is at 0. For each n one Delaunay triangulation of A_n is fixed; it is meant wherever Sections 2 to 9 speak of the Delaunay triangles of A_n. (If four points of A_n lie on one empty circle there are several, and μ_n and the costs of runs in Section 6 depend on the choice.) C3 says that the Delaunay triangles of A_n are admissible, C4 that

 0 ≤ Ex(A_n) ≤ (√3/4)(πD_n + 2).  (2.5)

So μ_n := (1/R_n)·Σ_T ex(T)·(unit mass at the centroid of T, scaled by 1/R_n) has bounded mass, and along a subsequence μ_n → μ weakly. By C5 the scaled F_n tends to the closed unit disk, so μ lives there, and

 μ(closed disk) = lim Ex(A_n)/R_n.  (2.6)

**a** := the density of the part of μ on the unit circle that is absolutely continuous with respect to length: at almost every α, μ(B̄(e(α), r))/(2r) → a(α). (The singular part and μ on the open disk have density 0 at almost every α.)

*Classes.* Use (I): H_n = R_n, G = 𝔹 the open unit disk, 𝓡 = the unit circle. (2.1) holds by (2.5), as for compact K ⊂ 𝔹 the set R_nK lies in F_n for large n (C5). *(F_n doesn't contain the whole disk of radius R_n; that is why (2.1) speaks of compact subsets.)* Then m is μ restricted to 𝔹. Pass to the subsequence of Proposition 2.1. **From now on E, J, θ_E^n → θ_E and "trace" have this meaning,** K_E := the set of the α at which E has the trace (a Borel set: for fixed r the area of (𝔹 ∩ B(e(α), r)) ∖ E is a continuous function of α, and as it grows with r, rational r are enough in the condition that it is o(r²)), and

 **τ_E(α) := α + 90° − θ_E ∈ Θ**

is the *tilt* of E at e(α): the angle between the rim's direction α + 90° and the rows. By Lemma 2.2 (b) almost every α lies in exactly one K_E; τ(α) := τ_E(α) for α ∈ K_E. For each E the map α ↦ τ_E(α) is a local isometry and there are countably many classes. So **a property that holds for almost every tilt holds at τ(α) and at τ_E(α) for almost every α.**  (2.7)

Self-check. No optimality enters 2.1 to 2.4; 2.5 uses C3, C4, C5.
Exists: "the class of a point": x ∈ X_j; "the class with the trace": Lemma 2.2 (b), from ΣPer < ∞; "the limit direction θ_E": the subsequence; "the lattice L_{x,ρ}": (i); "the disk l(n)": an average over finitely many disks. One instance per case at a boundary: M = 0 (one class, if G is connected); a class with K_E of length 0; two classes with one limit direction, turned by D^{−1/2}; two pieces of one lattice shifted against each other (one class, nothing in J); a point of J where three classes meet (H¹-null).

---

# 3. Floors: every boundary and the rim cost at least b per unit of length

## 3.1 Wave sums

Source: `FLOOR:MW` (a), (b), `FLOOR:HALF`.

A *wave function* assigns a real number to every oriented segment pq of length at most 2, the opposite number to the reversed segment qp, in such a way that its sum round a unit triangle is 0. If its counterclockwise sum round every admissible triangle T is at most ex(T), then summing over the triangles of a region bounds the excess of the region from below by a sum along its boundary. The functions below have a boundary sum that grows linearly along a path in one unit lattice (the *frame lattice*) and stays bounded along a path in any lattice turned against it.

### 3.1.1 Definition

L₁ = {a·e(0) + b·e(60°) : a, b ∈ ℤ} is the unit lattice with 0 ∈ L₁ and a row of direction e(0). Its *row directions* are the multiples of 60°. L₁* = {k ∈ ℝ² : ⟨k, x⟩ ∈ ℤ for all x ∈ L₁} is its dual lattice. A vector k is given by the pair (p, q) = (⟨k, e(0)⟩, ⟨k, e(60°)⟩): k = (p, (2q − p)/√3), k ∈ L₁* if and only if p, q ∈ ℤ, and |k|² = (4/3)(p² − pq + q²).

*Data.* A finite set K ⊂ L₁* ∖ {0}, an integer J ≥ 0, and for k ∈ K complex numbers c_k, α_{kj}, β_{kj} (1 ≤ j ≤ J). Put, for angles t that are no multiple of 60°,

 κ_k(t) = 3c_k cot 3t + Σ_{j=1}^{J} (α_{kj} cos 6jt + β_{kj} sin 6jt),  w_k(t) = κ_k(t)·sin(π⟨k, e(t)⟩),
 P = π Σ_k Re(c_k)·k ∈ ℝ².

κ_k has period 60° and a pole at each multiple of 60° if c_k ≠ 0.

**Lemma 3.1 (the poles are removable).** w_k extends to a real-analytic function on ℝ of period 360°, with w_k(t + 180°) = −w_k(t). At t₀ ∈ 60°ℤ its value is

 w_k(t₀) = (−1)^N·π c_k ⟨k, e(t₀)^⊥⟩, N = ⟨k, e(t₀)⟩ ∈ ℤ.

For all t, |w_k(t)| ≤ π|k||c_k| + Σ_j (|α_{kj}| + |β_{kj}|).

*Proof.* Angles in radians. 3cot 3t = 3cos 3t/sin 3t is analytic off π/3·ℤ, and sin 3t has a simple zero at t₀ with derivative 3cos 3t₀ = ±3 ≠ 0; so 3cot 3t = 1/(t − t₀) + (an analytic function vanishing at t₀) near t₀. As e(t₀) ∈ L₁ and k ∈ L₁*, N is an integer, so sin(π⟨k, e(t)⟩) vanishes at t₀. It is analytic with derivative cos(πN)·π⟨k, e(t₀)^⊥⟩ there. The product of a simple pole of residue 1 and this zero is analytic at t₀ with the value (−1)^N π⟨k, e(t₀)^⊥⟩; the terms with α, β times the sine vanish at t₀. This gives the extension and its value.
The half turn: κ_k(t + 180°) = κ_k(t), as 180° is a multiple of 60°, and e(t + 180°) = −e(t).
The bound: let t₀ be a nearest multiple of 60° to t and δ = |t − t₀| ≤ π/6. If δ > 0, then |3cot 3t| = 3cot 3δ ≤ 1/δ, since tan x ≥ x on [0, π/2), and |sin(π⟨k, e(t)⟩)| = |sin(π⟨k, e(t) − e(t₀)⟩)| ≤ π|k|δ. ∎

From now on w_k means the extended function.

**Unit steps.** For |q − p| = 1, q − p = e(t), put with E_k(z) = e^{2πi⟨k, z⟩}

 U(p, q) = Re Σ_k w_k(t)·E_k((p + q)/2).  (3.1)

If t ∉ 60°ℤ, then, since E_k(q) − E_k(p) = 2i sin(π⟨k, q − p⟩)·E_k((p + q)/2),

 U(p, q) = Re Σ_k κ_k(t)·(E_k(q) − E_k(p))/(2i).  (3.2)

**All segments.** Let v = q − p, 0 < |v| = L ≤ 2, and let m₊, m₋ = (p + q)/2 ± √(1 − L²/4)·(v/L)^⊥ be the two points at distance 1 from both p and q (one point if L = 2). Put

 Φ(p, q) = ½[U(p, m₊) + U(m₊, q) + U(p, m₋) + U(m₋, q)].  (3.3)

*Closed formula.* Write v = L·e(t), L = 2cos B with 0 ≤ B < 90°, m = (p + q)/2. As e(t + B) + e(t − B) = 2cos B·e(t) = v, we have m₊ − p = q − m₋ = e(t + B) and q − m₊ = m₋ − p = e(t − B). The steps p→m₊ and m₊→q have the midpoints m − ½e(t − B) and m + ½e(t + B); the steps by m₋ have those with B replaced by −B. So by (3.1), the phases of the two paths being conjugate,

 Φ(p, q) = Re Σ_k [w_k(t + B)·cos(π⟨k, e(t − B)⟩) + w_k(t − B)·cos(π⟨k, e(t + B)⟩)]·E_k(m).  (3.4)

**Lemma 3.2.** (i) Φ(q, p) = −Φ(p, q). (ii) If |q − p| = 1, then Φ(p, q) = U(p, q). (iii) The sum of Φ round every unit triangle, and round every triangle with sides 1, 1, √3, is 0, at every position and turn.

*Proof.* (i) U(q, p) = −U(p, q) by (3.1) and w_k(t + 180°) = −w_k(t); reversing pq exchanges m₊ and m₋ and reverses every step in (3.3).
(ii), (iii) *U round a unit triangle.* The counterclockwise edges have directions t, t + 120°, t + 240°. If t ∉ 60°ℤ, κ_k takes the one value κ_k(t) on them, and by (3.2) the sum telescopes to 0. Both sides are continuous in t by Lemma 3.1, so the sum is 0 for every t; by (i) for U it is 0 in the clockwise sense too.
*Unit edges.* If |q − p| = 1, then p, m₊, q and p, m₋, q are unit triangles, so U(p, m_±) + U(m_±, q) = U(p, q), and (3.3) gives (ii). So Φ, too, has the sum 0 round unit triangles.
*Sides 1, 1, √3.* If L = √3, then |m₊ − m₋| = 2√(1 − 3/4) = 1, so p, m₋, m₊ and q, m₊, m₋ are unit triangles. Hence U(p, m₋) + U(m₋, m₊) = U(p, m₊) and U(m₋, q) = U(m₋, m₊) + U(m₊, q), so U(p, m₋) + U(m₋, q) = U(p, m₊) + U(m₊, q): both two-step paths have the sum Φ(p, q). The apex of a triangle with sides 1, 1 over the side pq is m₊ or m₋, so its sum is 0. ∎

*Remark.* A constant term α_{k0} in κ_k would add the difference of the values of one function at the two ends to each unit step, by (3.2), so nothing to a sum round a closed path. It is left out.

### 3.1.2 The condition (C), turns and mirrors, any frame

**(C)** For every admissible triangle, at every position and turn, with counterclockwise vertices p₁, p₂, p₃:
 Φ(p₁, p₂) + Φ(p₂, p₃) + Φ(p₃, p₁) ≤ ex(p₁p₂p₃).

The condition is one-sided. Admissible triangles have sides in [1, 2], where Φ is defined.

*Frames.* Let Λ be any unit lattice and g an isometry of the plane with g(L₁) = Λ; write g(z) = g₀(z) + z₀ with g₀ linear, and det g₀ = ±1. Put

 Φ_g(p, q) = det(g₀)·Φ(g⁻¹p, g⁻¹q), P_g = g₀(P).  (3.5)

Λ is then the *frame lattice* of Φ_g. For a given Λ there are twelve choices of g₀: if g₀ is one of them, the others are g₀ρ, ρ one of the 12 linear isometries that map L₁ onto itself, which are the turns by the multiples of 60° and the mirrors in the six lines through 0 whose directions are multiples of 30°. The translation z₀ then matters only modulo Λ, and not at all for Φ_g: replacing z by z + a, a ∈ L₁, multiplies E_k by e^{2πi⟨k, a⟩} = 1. The twelve vectors P_g are the *images* of P in the frame Λ. Among the ρ is the half turn, so −P_g is an image if P_g is.

◇ **Proposition 3.3.** Let Φ satisfy (C), let Λ, g be as above, and write Φ′ = Φ_g, P′ = P_g. Put c₀ = Σ_k |c_k|, a₀ = Σ_k Σ_j (|α_{kj}| + |β_{kj}|). Then Φ′ satisfies (C), Φ′(q, p) = −Φ′(p, q), and:

(a) *Boundary.* Let G be the union of finitely many triangles of one triangulation, all of them admissible, ex(G) the sum of their ex(T), and ∂G the set of the edges that belong to exactly one triangle of G, each oriented so that this triangle is on its left. Then Σ_{pq ∈ ∂G} Φ′(p, q) ≤ ex(G).

(b) *Frame lattice.* If z₀, z₁, …, z_m are points of Λ with |z_j − z_{j−1}| = 1, then
  Σ_{j=1}^{m} Φ′(z_{j−1}, z_j) = ⟨P′, X^⊥⟩, X = z_m − z₀.

(c) *Turned lattice.* Let Λ′ be a unit lattice, in any position, whose row directions are those of Λ turned by ω, 0 < |ω| ≤ 30° = π/6 (ω in radians in the bound). If z₀, …, z_m ∈ Λ′ and |z_j − z_{j−1}| = 1, then
  |Σ_{j=1}^{m} Φ′(z_{j−1}, z_j)| ≤ Σ_k |κ_k(ω′)| ≤ c₀/|ω| + a₀ ≤ (c₀ + a₀π/6)/|ω|, ω′ = det(g₀)·ω.

(c′) *Unit edges of any directions.* Let z₀, …, z_m be points of the plane, z_j − z_{j−1} = e(t_j), no t_j a row direction of Λ, and let t′_j be the direction of g₀⁻¹e(t_j), E′_k(z) = E_k(g⁻¹z). Then
  Φ′(z_{j−1}, z_j) = det(g₀)·Re Σ_k κ_k(t′_j)·(E′_k(z_j) − E′_k(z_{j−1}))/(2i),
  |Σ_{j=1}^{m} Φ′(z_{j−1}, z_j)| ≤ ½ Σ_k [|κ_k(t′_1)| + |κ_k(t′_m)| + Σ_{j=1}^{m−1} |κ_k(t′_{j+1}) − κ_k(t′_j)|].  (3.6)
 If moreover the t_j can be written as real numbers with t_1 ≤ t_2 ≤ … ≤ t_m ≤ t_1 + 2π, or in the reverse order, and all have distance ≥ ζ from the row directions of Λ, 0 < ζ ≤ π/6, then
  |Σ_{j=1}^{m} Φ′(z_{j−1}, z_j)| ≤ C/ζ, C = 14c₀ + (14J + 7)(π/6)a₀;
 C depends on the coefficients only.

(d) *Size and smoothness.* |Φ′(p, q)| ≤ 2Σ_k(π|k||c_k| + Σ_j(|α_{kj}| + |β_{kj}|)) for 0 < |q − p| ≤ 2, and half of that for |q − p| = 1. There is C, depending on the coefficients only, such that for all segments pq, p′q′ with lengths in [¾, 5/4]
  |Φ′(p, q) − Φ′(p′, q′)| ≤ C(|p − p′| + |q − q′|).

**The sign in (b).** Let the path be part of ∂G, so that G lies on its left, and let X = z_m − z₀ have length ℓ > 0. Then ν := X^⊥/ℓ is the unit normal of the segment from z₀ to z_m on its left side, the side of G. So the path contributes **ℓ·⟨P′, ν⟩, where ν points from the frame crystal into G**, and it is this number one wants large. (If the frame crystal lies above G, the path runs from right to left, ν points down, and the formula is the same.)

*Proof of Proposition 3.3.*

*(C) and the antisymmetry for Φ′.* If det g₀ = 1, g⁻¹ maps T to an admissible triangle with the same excess and the same sense of its vertices. If det g₀ = −1, the images p′_i = g⁻¹p_i are in clockwise order, and Σ −Φ(p′_i, p′_{i+1}) = Σ Φ(p′_{i+1}, p′_i) is the counterclockwise sum round g⁻¹T, at most ex(g⁻¹T) = ex(T).

*(a)* Add (C) over the triangles of G. An edge of two triangles of G is run in the two opposite directions and cancels, by the antisymmetry. The other edges form ∂G with the orientation stated.

*(b)* First g = id. Let p ∈ L₁, q = p + e(t₀), t₀ ∈ 60°ℤ, and N = ⟨k, e(t₀)⟩. The midpoint is p + ½e(t₀) and ⟨k, p⟩ ∈ ℤ, so E_k at the midpoint is (−1)^N. By (3.1), Lemma 3.1 and Lemma 3.2 (ii), Φ(p, q) = Re Σ_k π c_k⟨k, e(t₀)^⊥⟩ = ⟨P, (q − p)^⊥⟩. This is linear in q − p; add up. For general g the points g⁻¹z_j lie in L₁, so the sum is det(g₀)·⟨P, (g₀⁻¹X)^⊥⟩. A linear isometry A satisfies (Ax)^⊥ = det(A)·A(x^⊥). So the sum is ⟨P, g₀⁻¹(X^⊥)⟩ = ⟨g₀P, X^⊥⟩.

*(c′), first part.* The formula is (3.2) for the points g⁻¹z_j, with Lemma 3.2 (ii). Write κ(j) = κ_k(t′_j) and E(j) = E′_k(z_j). Summation by parts gives
 Σ_{j=1}^{m} κ(j)(E(j) − E(j−1)) = κ(m)E(m) − κ(1)E(0) − Σ_{j=1}^{m−1}(κ(j+1) − κ(j))E(j),
and |E(j)| = 1. This is (3.6).

*(c)* On Λ′ all directions are ω modulo 60° against the rows of Λ, so t′_j ≡ ω′ (mod 60°) for all j, a turn by g₀ keeping and a mirror reversing the angle. All κ_k(t′_j) equal κ_k(ω′), and (3.6) gives Σ_k|κ_k(ω′)|. Finally |3cot 3ω| ≤ 1/|ω| for 0 < |ω| ≤ π/6.

*(c′), second part.* The directions t′_j are again monotone (a mirror reverses the order), within an interval of length 2π, at distance ≥ ζ from 60°ℤ. So they lie in at most 7 consecutive intervals between neighbouring multiples of 60°, in each of them in the closed interval I of length π/3 − 2ζ that keeps distance ζ from its ends. On I we have |3cot 3t| ≤ 1/ζ and 3cot 3t is monotone, so |κ_k| ≤ |c_k|/ζ + a_k, a_k = Σ_j(|α_{kj}| + |β_{kj}|), and the variation of κ_k on I is at most 2|c_k|/ζ + 4J a_k, since cos 6jt and sin 6jt run through at most j ≤ J periods on I, with variation 4 each. There are at most 6 passages from one interval to the next, each with a difference ≤ 2(|c_k|/ζ + a_k). So the bracket in (3.6) is at most (2 + 14 + 12)|c_k|/ζ + (2 + 28J + 12)a_k. Half its sum over k is 14c₀/ζ + (14J + 7)a₀, and 1 ≤ (π/6)/ζ.

*(d)* The bound of |Φ| is (3.4) with Lemma 3.1; for unit edges use (3.1). For the second statement let 𝓔 = {(p, q) : ½ ≤ |q − p| ≤ 3/2}. On a neighbourhood of 𝓔 the length L stays between two constants inside (0, 2), so t (mod 360°), B = arccos(L/2) and m are smooth functions of (p, q), and the w_k are smooth by Lemma 3.1; so by (3.4) Φ is smooth there. (κ_k itself never occurs alone in (3.4), only w_k: this is why the rows of the frame make no trouble.) Φ doesn't change when p and q are both moved by the same vector of L₁, and 𝓔 modulo these moves is compact; so the first derivatives of Φ are bounded on 𝓔 by some C₁. Let pq, p′q′ have lengths in [¾, 5/4]. If |p − p′| + |q − q′| ≤ ¼, all segments between them (linear interpolation of the ends) have difference vectors within ¼ of q − p, so they lie in 𝓔 and the difference is ≤ 2C₁(|p − p′| + |q − q′|). Otherwise it is at most twice the bound of |Φ|, hence ≤ 8·(that bound)·(|p − p′| + |q − q′|). The isometry g changes no length. ∎

**Corollary 3.4 (one boundary between two exact lattices).** In the setting of Proposition 3.3 (a), let ∂G, run with G on the left, consist of a path of unit edges of Λ from z₀ to z_m, z_m − z₀ = −ℓν^⊥ with ℓ ≥ 0 and |ν| = 1, a path of unit edges of a unit lattice whose rows are turned by ω, 0 < |ω| ≤ π/6, from those of Λ, and M further edges. Then ex(G) ≥ ℓ⟨P′, ν⟩ − (c₀ + a₀π/6)/|ω| − M·max|Φ|.

*Proof.* (a) to (d), and (−ν^⊥)^⊥ = ν. ∎

For a fixed ℓ the bound says nothing as ω → 0, and for ω = 0 there is none: two copies of one lattice, shifted against each other by little enough, can be joined at a cost per length that is as small as one likes, so no bound of this kind can hold for ω = 0 (a remark, not used).

**Self-check.** The bound in (c) is infinite at ω = 0, as it must be. At ω = 30° the cotangent is 0 and only a₀ remains. The unit edges in (c′) may lie anywhere; only their directions matter. In (c′) a direction equal to a row direction of the frame is excluded; in use this excludes the places of the rim where a row of the crystal behind runs along the rim.
Exists: "the extended function w_k": k ∈ L₁* and e(t₀) ∈ L₁ (Lemma 3.1); "the points m₊, m₋": 0 < L ≤ 2; "the frame lattice": g(L₁) = Λ, and such a g exists for every unit lattice Λ; "the triangle on the left of an edge of ∂G": the edge belongs to exactly one triangle of G. One instance per case at a boundary: L = 1 (Φ = U), L = √3 (the two paths agree), L = 2 (m₊ = m₋ = m, B = 0, (3.4) still holds); t at a row direction (the value in Lemma 3.1, used in (b)); a closed path in Λ (X = 0, sum 0); m = 1 in (3.6) (the inner sum is empty, bound Σ_k|κ_k|).

## 3.2 The two certificates

Source: `FLOOR2:CERT21`.

**Theorem 3.5 (computer-assisted).** Let Φ_R and Φ_A be the functions (3.4) with J = 3 and the 21 dual vectors and coefficients of Tables R and A. Both satisfy (C). Their vectors are

 P_R = (0, 15349π/(131072√3)), |P_R| ≥ .2124023, across the rows of direction e(0);
 P_A = (35213π/524288, 0), |P_A| ≥ .2110002, along a row.

For both, in the notation of Proposition 3.3: c₀ ≤ .08324, a₀ ≤ .19622, c₀ + a₀π/6 < .186, |Φ| < 1.134, and |Φ| < .567 on unit edges.

**How to read the tables.** One line for each wave. (p, q) = (⟨k, e(0)⟩, ⟨k, e(60°)⟩), so k = (p, (2q − p)/√3). Every other entry is a complex number whose real and imaginary parts are integers to be divided by 1048576 = 2²⁰, the common denominator. c, α_j, β_j are the coefficients of κ_k(t) = 3c cot 3t + Σ_{j=1}^{3}(α_j cos 6jt + β_j sin 6jt).

**Table R** (Φ_R; file `R21b.txt`, sha256 d0efb5f7b69eb63d99356ae02cc88e1bbbb25b093d23af24757a3986f883daf7). Every entry divided by 1048576 = 2²⁰; α_{k0} = 0.

| (p, q) | c | α₁ | α₂ | α₃ | β₁ | β₂ | β₃ |
|---|---|---|---|---|---|---|---|
| (-1, 0) | 18800+6625i | -3375+513i | 1436+367i | 1637+739i | -431-4675i | -104+352i | 1031+111i |
| (1, 1) | 18800+6625i | 3375-513i | -1436-367i | -1637-739i | -431-4675i | -104+352i | 1031+111i |
| (0, 1) | 23470-17296i | 0 | 0 | 0 | -27927+763i | -9901+1660i | -3732-516i |
| (-2, -1) | 1150i | 2748 | 442 | -1486 | -4489i | -1483i | -491i |
| (-1, 1) | 2795+1779i | -2526-3358i | 364+207i | -126+773i | -1153-5021i | -2194-154i | -430-399i |
| (1, 2) | 2795+1779i | 2526+3358i | -364-207i | 126-773i | -1153-5021i | -2194-154i | -430-399i |
| (-2, 0) | 1712-129i | -611-1523i | -1088-243i | -308-15i | -2646-774i | -1789+1801i | -382+158i |
| (2, 2) | 1712-129i | 611+1523i | 1088+243i | 308+15i | -2646-774i | -1789+1801i | -382+158i |
| (0, 2) | 1009-2401i | 0 | 0 | 0 | -8090-2162i | 1598-2028i | -1078+441i |
| (-3, -1) | -189+159i | -679+1008i | 1200-146i | 518+162i | 2105-2085i | 1035-744i | 90-852i |
| (3, 2) | -189+159i | 679-1008i | -1200+146i | -518-162i | 2105-2085i | 1035-744i | 90-852i |
| (-2, 1) | 510+432i | 1098-179i | 928-438i | -472+262i | -244-3473i | -1000-1656i | 248-295i |
| (2, 3) | 510+432i | -1098+179i | -928+438i | 472-262i | -244-3473i | -1000-1656i | 248-295i |
| (-1, 2) | 533+555i | 1347+351i | -489-169i | -47-255i | 691-3160i | 598-1144i | -102+262i |
| (1, 3) | 533+555i | -1347-351i | 489+169i | 47+255i | 691-3160i | 598-1144i | -102+262i |
| (-3, 0) | -63+25i | -216-31i | -34+762i | 5+139i | 1270+684i | 924 | 415+242i |
| (3, 3) | -63+25i | 216+31i | 34-762i | -5-139i | 1270+684i | 924 | 415+242i |
| (0, 3) | 110-132i | 0 | 0 | 0 | -2265+854i | -674+355i | 114-811i |
| (-4, -2) | -19i | -143 | -773 | 232 | 1493i | 764i | -387i |
| (-2, 2) | 107+358i | 4+405i | -108+399i | -28-120i | 2106-991i | 663-44i | 119+96i |
| (2, 4) | 107+358i | -4-405i | 108-399i | 28+120i | 2106-991i | 663-44i | 119+96i |

**Table A** (Φ_A; file `A21b.txt`, sha256 da278d3f8dc8d16f6109ca48b8378da67ccf47b0a7c9140e07840fe8e8df42c8). Every entry divided by 1048576 = 2²⁰; α_{k0} = 0.

| (p, q) | c | α₁ | α₂ | α₃ | β₁ | β₂ | β₃ |
|---|---|---|---|---|---|---|---|
| (0, 1) | 18300i | 5843 | 316 | 923 | -9523i | -10163i | -5636i |
| (1, 1) | 21900-10448i | 1133+2335i | 392+991i | 42+156i | -10574-4959i | -3407-118i | -2378-719i |
| (1, 0) | 21900-10448i | -1133-2335i | -392-991i | -42-156i | -10574-4959i | -3407-118i | -2378-719i |
| (1, 2) | -795+483i | -1159-2221i | 853+34i | -742+438i | 43-170i | 1808+248i | 1018+349i |
| (1, -1) | -795+483i | 1159+2221i | -853-34i | 742-438i | 43-170i | 1808+248i | 1018+349i |
| (2, 1) | 4450-711i | 0 | 0 | 0 | -3302-3100i | -2016+3209i | -1661-644i |
| (0, 2) | 595i | 3474 | -430 | -253 | -2157i | -1871i | -718i |
| (2, 2) | 2007-1856i | -365-1750i | 234+63i | 351+311i | -3672-1158i | 2004+350i | -175-349i |
| (2, 0) | 2007-1856i | 365+1750i | -234-63i | -351-311i | -3672-1158i | 2004+350i | -175-349i |
| (1, 3) | 253-120i | 1438+1182i | -298-93i | -299-204i | 846-1059i | 1155+248i | 91-188i |
| (1, -2) | 253-120i | -1438-1182i | 298+93i | 299+204i | 846-1059i | 1155+248i | 91-188i |
| (2, 3) | 591-99i | 417+872i | -140-768i | 339+136i | -414-886i | 290+321i | -113+530i |
| (2, -1) | 591-99i | -417-872i | 140+768i | -339-136i | -414-886i | 290+321i | -113+530i |
| (3, 2) | 1517+1047i | 1591-1229i | 239-525i | -390+30i | -1315-4807i | -239-769i | 654-536i |
| (3, 1) | 1517+1047i | -1591+1229i | -239+525i | 390-30i | -1315-4807i | -239-769i | 654-536i |
| (0, 3) | 234i | -293 | 109 | 237 | 1488i | 390i | 29i |
| (3, 3) | -102+400i | -407+555i | 49+228i | -40+655i | -1237-470i | -896+171i | 13-391i |
| (3, 0) | -102+400i | 407-555i | -49-228i | 40-655i | -1237-470i | -896+171i | 13-391i |
| (2, 4) | 99+109i | 553+618i | -73-51i | -16-161i | 47-622i | 371+212i | 144+97i |
| (2, -2) | 99+109i | -553-618i | 73+51i | 16+161i | 47-622i | 371+212i | 144+97i |
| (4, 2) | -117+735i | 0 | 0 | 0 | 2447-1817i | 1026-104i | 73+571i |

*The vectors* (exact integers). Table R: Σ Re(c_k)·p = 0 and Σ Re(c_k)·(2q − p) = 122792, so P_R = (π/2²⁰)(0, 122792/√3), and 122792/2²⁰ = 15349/131072. Table A: 70426 and 0, so P_A = (π/2²⁰)(70426, 0), and 70426/2²⁰ = 35213/524288. The lengths follow with 3.14159265 < π. The bounds of c₀, a₀ and |Φ| are sums over the tables, rounded up (Proposition 3.3 (d) with |k|² = (4/3)(p² − pq + q²)).

**Corollary 3.6.** Let Λ be a unit lattice and ν a unit vector. Then one of the images P′ of P_R or of P_A in the frame Λ (3.5) has ⟨P′, ν⟩ ≥ **b := .2044**. If ν is orthogonal to a row of Λ, one has ⟨P′, ν⟩ ≥ .2124023.

*Proof.* Let the rows of Λ have the directions φ + 60°j. The 12 images of P_A are, each twice, the 6 vectors |P_A|·e(φ + 60°j): the turns move P_A by multiples of 60°, and the six mirrors map the set of these 6 directions onto itself. In the same way the images of P_R are |P_R|·e(φ + 30° + 60°j). So the images of the two vectors together have 12 directions, 30° apart, the vectors of P_A along the rows and those of P_R across them. Let x ∈ [0°, 30°] be the angle between ν and a nearest row direction φ + 60°j; then ν is at angle 30° − x from a direction φ + 30° + 60°j′. If x ≤ 14.3°, the first image has ⟨P′, ν⟩ ≥ .2110002·cos 14.3°; if x ≥ 14.3°, the second has ⟨P′, ν⟩ ≥ .2124023·cos 15.7°. With cos u ≥ 1 − u²/2 both are ≥ .204428. If ν is orthogonal to a row, x = 30°. ∎

(Each certificate alone gives |P|·cos 30° in the worst direction, and no more than .184. That is why there are two.)

### 3.2.1 The shapes of the admissible triangles

◇ **Lemma 3.7 (half angles).** Let a triangle have the sides L₁, L₂, L₃ ∈ [1, 2], L₃ the longest, and B_i = arccos(L_i/2) ∈ [0°, 60°]. Its circumradius is ≤ 1 if and only if B₃ ≥ |90° − B₁ − B₂|. Conversely, every triple with 0 ≤ B₃ ≤ B₁, B₂ ≤ 60° and B₃ ≥ |90° − B₁ − B₂| gives the sides 2cos B_i of an admissible triangle.

*Proof.* Let s_i = L_i/2 = cos B_i and Δ the area. The circumradius is L₁L₂L₃/(4Δ), and 16Δ² = 2Σ_{i<j}L_i²L_j² − ΣL_i⁴ (Heron). So "a nondegenerate triangle with circumradius ≤ 1" is the same as 4s₁²s₂²s₃² ≤ 2Σ_{i<j}s_i²s_j² − Σs_i⁴ (the left side is positive, so the right side Δ² is; and a product (L₁ + L₂ + L₃)(−L₁ + L₂ + L₃)(L₁ − L₂ + L₃)(L₁ + L₂ − L₃) with positive L_i is positive only if every factor is, since two of the last three can't be negative together: so there is a triangle). As an inequality for X = s₃² it reads

 X² − (2s₁² + 2s₂² − 4s₁²s₂²)X + (s₁² − s₂²)² ≤ 0.

Its roots are sin²(B₁ + B₂) and sin²(B₁ − B₂): with s_i = cos B_i their sum is 2(1 − s₁²)s₂² + 2s₁²(1 − s₂²), and their product is (sin²B₁ − sin²B₂)² = (s₁² − s₂²)². Also sin²(B₁ + B₂) − sin²(B₁ − B₂) = sin 2B₁ sin 2B₂ ≥ 0. So the condition is |sin(B₁ − B₂)| ≤ cos B₃ ≤ sin(B₁ + B₂). As 0 ≤ B₃ ≤ B₁, B₂ ≤ 60°, we have |B₁ − B₂| ≤ 60° − B₃ < 90° − B₃, so the first inequality holds always. In the second, 90° − B₃ ∈ [30°, 90°] and B₁ + B₂ ∈ [0°, 120°], so it says 90° − B₃ ≤ B₁ + B₂ ≤ 90° + B₃. ∎

So, up to a cyclic renaming of the sides (which keeps the sense of the vertices), the admissible triangles are the points of the convex polytope

 𝒫 = {(B₁, B₂, B₃) : 0 ≤ B₃ ≤ B₁, B₂ ≤ 60°, B₃ ≥ |90° − B₁ − B₂|}.  (3.7a)

The unit triangle is (60°, 60°, 60°), the triangle (1, 1, √3) is (60°, 60°, 30°). Both are vertices of 𝒫, both have area √3/4, so ex = 0, and the sum of Φ round them is 0 by Lemma 3.2 (iii). They are called the *zero shapes*.

◇ **Lemma 3.8 (angles).** Let A₁, A₂, A₃ be the angles of a triangle with circumradius r ≤ 1 and sides ≥ 1. Put α = arcsin(1/(2r)) ∈ [30°, 90°) and A_i = α + 90°·d_i. Then d_i ≥ 0, s := d₁ + d₂ + d₃ ≤ 1, α = 30°(2 − s), and the sides are sin A_i/sin α. Conversely every (d₁, d₂, d₃) with d_i ≥ 0 and s ≤ 1 gives an admissible triangle.

*Proof.* The side opposite A_i is 2r sin A_i = sin A_i/sin α; it is ≥ 1 if and only if α ≤ A_i ≤ 180° − α. The sum of the angles gives 3α + 90°s = 180°. So d_i ≥ 0, and s ≤ 1 is α ≥ 30°, that is r ≤ 1. (α exists and is < 90°: the sides are ≥ 1 and at most the diameter 2r, so r ≥ ½, and r = ½ would make all three sides diameters.) Conversely, d_i ≥ 0 gives A_i ≥ α, and A_i = 180° − (the other two) ≤ 180° − 2α < 180° − α. ∎

### 3.2.2 F as a function of shape, turn and position

Take the triangle with counterclockwise vertices p₁, p₂, p₃, the edge v₃ = p₂ − p₁ = L₃e(τ), v₁ = p₃ − p₂ = L₁e(τ + 180° − A₂), v₂ = p₁ − p₃ = L₂e(τ + 180° + A₁), where cos A₁ = (L₂² + L₃² − L₁²)/(2L₂L₃), cos A₂ = (L₁² + L₃² − L₂²)/(2L₁L₃). (A_i is the angle at p_i, L_i the side opposite to it.) Write t_i for the direction of v_i and m_i for the midpoint of that edge. With the centroid z, m₁ − z = (v₃ − v₂)/6, m₂ − z = (v₁ − v₃)/6, m₃ − z = (v₂ − v₁)/6. So by (3.4) the sum of (C) is

 F = Re Σ_k G_k·e^{2πi⟨k, z⟩},
 G_k = Σ_{i=1}^{3} [w_k(t_i + B_i)cos(π⟨k, e(t_i − B_i)⟩) + w_k(t_i − B_i)cos(π⟨k, e(t_i + B_i)⟩)]·e^{2πi⟨k, m_i − z⟩},  (3.8a)
 ex = ½L₂L₃ sin A₁ − √3/4.

G_k depends on the shape and on the turn τ ∈ [0, 2π) only. The position enters through (u, v) ∈ [0, 1)², z = u e(0) + v e(60°), ⟨k, z⟩ = pu + qv: for a fixed shape and turn F is a real trigonometric polynomial on the torus. So (C) is an inequality on a compact set of dimension 6: shape (3), turn (1), position (2). Both programs run a branch and bound over boxes in shape and turn, and in each box they bound over all positions at once.

*Why a naive bound can't close.* At the two zero shapes f := F − ex is 0 for every turn and position. Near them ex vanishes to first order only: with the sides 1 + δ_i near the unit triangle ex ≈ (δ₁ + δ₂ + δ₃)/(2√3). So the first derivatives of F must be no greater than those of ex, in each direction that leads into 𝒫, for every turn and position; smaller ones are enough. The programs prove this by signs of derivatives: rule (M) below.

### 3.2.3 Program I: half angles, Fourier coefficients in the position

*Variables.* Two linear charts of 𝒫, in radians: chart E, for B₃ ≥ π/4, y_i = π/3 − B_i; chart O, for B₃ ≤ π/4, y₁ = π/3 − B₁, y₂ = π/3 − B₂, y₃ = B₃ − (B₁ + B₂ − π/2). The unit triangle is y = 0 in chart E, the triangle (1, 1, √3) is y = 0 in chart O. In chart E, y ∈ [0, π/12]³. In chart O, y₃ ≥ 0 by (3.7a); 2B₁ + 60° ≥ B₁ + B₂ + B₃ ≥ 90° gives y₁ ≤ π/4, in the same way y₂ ≤ π/4; and the largest B_i is ≥ 30°, so y₃ = B₃ + 90° − B₁ − B₂ ≤ 90° − max(B₁, B₂) ≤ 60°. The fourth variable is y₄ = τ. All functions in (3.8a) are analytic in y near 𝒫, also at sides of length 2, because the B_i themselves are the variables and are never computed from the L_i.

*Boxes.* A box is a product of intervals [y⁰_i − r_i, y⁰_i + r_i], i = 1, …, 4. Start: chart O, [0, 1.125]³ in 16³ cubes; chart E, [0, .28125]³ in 4³ cubes; each with 51 turn intervals of length .125 (together [0, 6.375] ⊃ [0, 2π]). Boxes without a point of the chart's part of 𝒫 are dropped, now and later (tested with a margin of 10⁻⁹); 38097 are left at the start.

*Rule (V), the box is closed.* Write f = F − ex, f_i, f_ij for its derivatives in y, F_i, F_ij, ex_i, ex_ij in the same way. By Taylor's formula with second-order remainder, for y in the box and every position z

 f(y, z) ≤ F(y⁰, z) − ex(y⁰) + Σ_i r_i|F_i(y⁰, z) − ex_i(y⁰)| + Q,
 Q = ½Σ_i r_i²·max(0, sup f_ii) + Σ_{i<j} r_i r_j·sup|f_ij|,

sup over the box and all positions. The bound used: |F_ij| ≤ Σ_k|∂_i∂_jG_k|, where the first and second derivatives of G_k and ex are computed by the product and chain rules from (3.8a) in ball arithmetic with the whole box as argument. The box is closed if

 F(y⁰, z) + Σ_i r_i|F_i(y⁰, z) − ex_i(y⁰)| ≤ ex(y⁰) − Q for all z.  (3.9a)

*All positions in (3.9a).* Branch and bound on the torus: cells with centre (u, v) and half side η = 1/32, divided in four down to 1/256. For G = Re Σ_k g_k e^{2πi(pu + qv)} put S_j(G) = Σ_k|g_k|(2π(|p| + |q|))^j. In a cell each F_i differs from its value at the centre by at most ηS₁(F_i), and F(y⁰, ·) exceeds its value at the centre by at most the smaller of ηS₁(F) and η(|∂_uF| + |∂_vF|) + ½η²S₂(F), the derivatives taken at the centre. If (3.9a) fails at a centre, or a cell of the last size is not settled, rule (V) fails.

*Rule (M), a monotone direction.* Let i ≤ 3, r_i > 0 and all shape radii be < .1. If for one sign σ

 σ·(F_i(y⁰, z) − ex_i(y⁰)) + Σ_j r_j·sup|f_ij| ≤ 0 for all z

(tested as above), then σf_i ≤ 0 on the whole box at every position, so f is largest on the face y_i = y⁰_i − σr_i: the box is replaced by this face, r_i = 0. The rules are then applied again. A box may stick out of 𝒫: the bounds are proved for the formulas (3.8a) on the whole box, which is more than is needed.

*The zero shapes.* A box is closed if its shape part is the single point y = 0 in chart E or O, for then f = 0 by Lemma 3.2 (iii), at every turn and position. This is the only use of exact values. A box that has y = 0 as a corner gets there by three uses of rule (M), if all three derivatives of f are negative. In boxes near y = 0 that don't contain it the same rule moves the box to faces with y_i = the lower end, where rule (V) applies because ex there is positive to first order.

◇ *Nothing is lost by a face step.* A face stands for its whole box, and the program goes on dropping boxes without a point of (3.7a), faces too. So one must show that no admissible triangle is lost. Suppose f > 0 somewhere on the compact set of all admissible triangles, turns and positions. Among the points where f is greatest let p be one with the least ex. Name its sides so that side 3 is longest; in a run on half the shapes take, if needed, the mirror image, which has the same f and the same ex. Follow the boxes that contain p.
 *One step.* Let rule (M) apply with i, σ to a box that contains p. The program asks for its inequality with 10⁻¹³ to spare, so σf_i < 0 on the whole box at every position. For a fixed shape and turn F_i is a trigonometric polynomial in the position without a constant term, because no k is 0; so its mean is 0, and σ·ex_i > 0 on the box. Let p′ be the projection of p to the kept face y_i = y⁰_i − σr_i. On the way from p to p′ f rises and ex falls. So f(p′) ≥ f(p) and ex(p′) ≤ ex(p), with equality only if p′ = p. **If p′ is an admissible triangle, whichever of its sides is the longest, the choice of p gives p′ = p.** Then p stays in every box it is followed into. Such a box isn't dropped, as p is in (3.7a); it isn't closed by rule (V), as f(p) > 0, nor by the rule at the zero shapes, as f = 0 there. So the program can't have ended with "CLOSED".
 *It remains that p′ is admissible.* Two facts. (1) For any B₁, B₂, B₃ ∈ [0°, 60°] the 2cos B_i are the sides of an admissible triangle if and only if |90° − B₁ − B₂| ≤ B₃ and |B₁ − B₂| ≤ 90° − B₃: this is |sin(B₁ − B₂)| ≤ cos B₃ ≤ sin(B₁ + B₂) in the proof of Lemma 3.7, where the order of the sides wasn't used. (2) The derivative of the area in the side L_i is ½L_i cot A_i, so ∂ex/∂B_i = −sin 2B_i·cot A_i. (On a box to which (M) is applied all these triangles exist: the program splits a box on which it can't bound |cos A₁|, |cos A₂| away from 1.) All boxes lie in y₁, y₂, y₃ ≥ 0.
 – *Chart E.* At p all B_i ≥ 45°, so L₃² ≤ 2 ≤ L₁² + L₂² and all angles are ≤ 90°. So ex_i = sin 2B_i cot A_i ≥ 0 at p, σ = 1, and the lower face is kept: B_i grows, to at most 60°. Triples in [45°, 60°] fulfil (1).
 – *Chart O, y₁* (y₂ in the same way). A step is shorter than .2 < 11.5°. If y₁ falls by δ, B₁ and B₃ grow by δ. With the circumradius ϱ, cos B_j = ϱ sin A_j, so ex_1 = sin 2B₁ cot A₁ + sin 2B₃ cot A₃ = 2 sin B₁·ϱcos A₁ + 2 sin B₃·ϱcos A₃. At p A₁ is acute and B₃ ≤ B₁, so ϱcos A₁ = (ϱ² − cos²B₁)^{1/2} ≥ (ϱ² − cos²B₃)^{1/2} = |ϱcos A₃| and sin B₁ ≥ sin B₃. So ex_1 ≥ 0 at p, σ = 1, and the lower face is kept; B₃ + δ ≤ B₁ + δ ≤ 60°. In (1): B₁ + B₂ − B₃ doesn't change, B₁ + B₂ + B₃ grows, and B₃ + |B₁ − B₂| is at p′ at most 60° + δ (as B₃ ≤ B₂, and B₃ ≤ B₁).
 – *Chart O, y₃, upper face kept.* Only B₃ changes; it grows by δ < 11.5° from at most 45°. |90° − B₁ − B₂| ≤ B₃ gets easier. At p |B₁ − B₂| ≤ 60° − B₃, so at p′ B₃ + |B₁ − B₂| ≤ 60° + δ.
 – *Chart O, y₃, lower face kept.* Then ex_3 = −sin 2B₃ cot A₃ > 0 all the way from p to p′. So B₃, which falls, never is 0, side 3 stays the longest, and A₃ is obtuse all the way. y₃ ≥ 0 says B₁ + B₂ ≤ 90° + B₃. If B₁ + B₂ < 90° − B₃ held at p′, then B₁ + B₂ = 90° − B₃ at some point of the way; there cos B₃ = sin(B₁ + B₂), so ϱ = 1 by the proof of Lemma 3.7, A₁ = 90° − B₁ and A₂ = 90° − B₂ (both are acute), and A₃ = B₁ + B₂ = 90° − B₃ is not obtuse, a contradiction. B₃ + |B₁ − B₂| falls. ∎

*Otherwise* the box is halved in the direction i with the greatest r_i(.35(Σ_k|∂_iG_k(y⁰)| + |ex_i(y⁰)|) + Σ_j r_j sup|f_ij|); but if the program can't bound |cos A₁| and |cos A₂| by .99 on the box, or if Q isn't finite, in the direction with the greatest r_i. The program stops with "NOT CLOSED" when the half side it is about to halve is below 10⁻⁹, or after 4·10⁹ boxes. It prints "CLOSED" only when no box is left.

*The functions w_k and cos(π⟨k, e(t)⟩)* are evaluated from their Fourier series in t, so no pole occurs: 256 sample points (odd multiples of 2π/512, none nearer than .004 to a multiple of π/3), 113-bit arithmetic, terms |n| ≤ 100; a table of the derivatives of orders 0 to 4 at 2048 nodes; between nodes Taylor's formula, with the fifth derivative bounded by Σ_n|n|⁵|coefficient|.
 *The series may be cut there.* w_k is an entire function of t: (3cot 3t)·sin(π⟨k, e(t)⟩) has only removable singularities. On the lines Im t = ±2 we have |3cot 3t| ≤ 3coth 6 < 3.001, |cos 6jt|, |sin 6jt| ≤ e^{12j} ≤ e^{36}, and |sin(π⟨k, e(t)⟩)| ≤ cosh(π|k| sinh 2) ≤ e^{45.6}, as |k| ≤ 4. With 3.001|c_k| + Σ_j(|α_{kj}| + |β_{kj}|) ≤ .1233 this gives |w_k| < e^{79.6}, the same bound holds for the cosine, and by moving the line of integration the n-th Fourier coefficient is at most e^{79.6 − 2|n|}. So the terms |n| > 100 with their derivatives up to order 5 add up to less than 10⁻³⁸, and the error of the 256-point rule for |n| ≤ 100, a sum of coefficients of index ≥ 156, is less than 10⁻⁹⁹. Both are far below the 10⁻¹⁸ and 2·10⁻¹⁵ (relative) the program adds.

*Rounding.* Every number that enters (3.9a) or rule (M) is a ball, a centre and a radius in IEEE double precision; every operation enlarges the radius by 1.2·10⁻¹⁶ times the size of the result and a factor 1 + 10⁻¹⁵. Only the search over the positions adds in plain doubles, with the centres of the g_k. For it the threshold is lowered by the radii of the g_k and 2·10⁻¹⁴Σ_k|g_k| for each polynomial (the arguments of the library cosines are first brought below 2π in modulus, by a division with remainder in integers; so the sums of 21 terms err by < 6·10⁻¹⁵Σ_k|g_k|), and by 10⁻¹⁵ of itself for the last sums. *These charges are enough.* Let ε = 2⁻⁵³, the greatest relative error of one operation, E ≤ ex(y⁰) the lower end of the ball of ex(y⁰) (after a product with the constant 1, which is exact), and T₀ ≤ E the threshold before it is lowered. With T₀ ≤ 0 the program doesn't pass (3.9a): F with the computed coefficients has mean 0 over the positions, so it is ≥ 0 at one of them, and the errors relative to Σ_k|g_k| counted below are less than their charge. Let T₀ > 0. The program computes E and lowers it by 10⁻¹⁵ of itself (2 roundings), subtracts Q and the four numbers 1.0001·r_i·(radius of ex_i) (5 roundings, each ≤ εE), and lowers the result T₀ by 10⁻¹⁵ of itself (1 rounding, ≤ εT₀). In a cell it adds to the value of F at the centre the four terms r_i|F_i − ex_i| (4 sums; the difference and the product in each term make errors ≤ 2ε times the term, together ≤ 2ε times the sum of the terms), then the bound for the cell (at most 3 sums), and compares with the threshold (1 rounding). The partial sums only grow, from the value of F at the centre, which is ≥ −Σ_k|g_k| for the g_k of F, to at most T₀. So these 10 roundings err by ≤ 10ε(T₀ + Σ_k|g_k|); the part with Σ_k|g_k| is < 2·10⁻¹⁵Σ_k|g_k| and is covered by the 2·10⁻¹⁴Σ_k|g_k|. What remains, 7εE + 11εT₀, is less than the two charges 10⁻¹⁵E + 10⁻¹⁵T₀ (up to products of two errors, < 10⁻²⁹E): 10⁻¹⁵ > 9.007ε, and 2.007E ≥ 2.007T₀ > 1.993T₀. (Another 1.08εE is in reserve: the product with 1 is exact, but it widens the ball by 1.2·10⁻¹⁶ of ex(y⁰).) The bound for the cell is made of S₁ and S₂, rounded up by factors 1 + 10⁻¹³, and in the second test also of ∂_uF and ∂_vF at the centre, two more sums of 21 terms. Their errors, and that of |∂_uF| + |∂_vF|, are, times η ≤ 1/32, less than 2·10⁻¹⁶S₁(F); for them the threshold is lowered in this test by another 10⁻¹²S₁(F). Q is rounded up by a factor 1 + 10⁻¹². So (3.9a) holds as it stands whenever the program says so. In rule (M) the threshold is σ·ex_i(y⁰) − Σ_j r_j sup|f_ij| − 10⁻¹³ (2 roundings), lowered by 10⁻¹⁵ of itself (1), and a cell needs at most 2 sums and the comparison: 6 roundings, and 6ε < 10⁻¹⁵. The coefficients are integers below 2⁵³ over 2²⁰, so they are read exactly. Trusted: IEEE arithmetic; sin, cos, acos of the C library to within 3·10⁻¹⁶ (acos: 10⁻¹⁵); the 113-bit library.

*The mirror.* For Table A, and in its second run for Table R, the program was run on the half B₁ ≤ B₂ of the starting boxes. The other half follows: let σ be the mirror in the line of P (the line of direction 0° for Table A, 90° for Table R). Then −Φ(σp, σq) = Φ(p, q), so F(σT) = F(T), and σ exchanges L₁ and L₂. This is an identity between the integers of the tables: −Φ(σ·, σ·) is the function (3.4) with the wave σk having the coefficients c_k, −α_{kj}, β_{kj}; and a wave k with κ_k gives the same function as the wave −k with −conj(κ_k); with these two rules the 21 waves of either table go over into themselves (checked for every entry).

### 3.2.4 Program II: angles, a grid of positions

*Shapes.* Lemma 3.8, scaled: x = (d₁, d₂, d₃) in the simplex d_i ≥ 0, s ≤ 1, renamed so that d₃ is the largest; by the mirror d₁ ≤ d₂. Three charts. Chart 1, d₃ ≤ ½: x = (d₁, d₂, d₃). Chart 2, d₃ ≥ ½: x = (d₁, d₂, 1 − s), whose coordinates are ≥ 0 with sum 1 − d₃ ≤ ½. Chart 3, for L₃ ≥ 2cos(π/16), where B₃ = arccos(L₃/2) is not smooth in d: A₁ = π/6 + (π/2)x₁, B₃ = (π/2)x₂, A₃ = (π/2)(1 + x₃), A₂ = π − A₁ − A₃, L_j = 2 sin A_j cos B₃/sin A₃ (j = 1, 2). There r = L₃/(2 sin A₃) ≤ 1 says cos((π/2)x₂) ≤ cos((π/2)x₃), that is |x₃| ≤ x₂ ≤ 1/8; and A₁ ≥ α ≥ 30°, A₁ ≤ A₂ give 0 ≤ x₁ ≤ 1/6 + 1/16 < 1/4. A box of chart 1 or 2 on which B₃ ≤ π/16 throughout is left to chart 3. Fourth variable: the turn, τ = πx₄, 0 ≤ x₄ ≤ 2. The position is that of the midpoint of the third edge. Starting boxes: 64 intervals of the turn times 20 boxes, 8 of [0, ½]³ in each of charts 1 and 2 and 4 of [0, ¼] × [0, ⅛] × [−⅛, ⅛] in chart 3: 1280 parts.

*Box test,* with scaled variables y_i ∈ [−1, 1]: for every wave the value, the gradient and the Hessian of its coefficient at the centre, and a bound of the third derivatives on the box by majorants. With φ(g, h) = max_{|y| ≤ 1}(gy + hy²/2),

 f ≤ f(0) + Σ_i φ(f_i, f_ii + Σ_{j≠i}|f_ij|) + (1/6)Σ_{i,j,l} sup|f_ijl| (derivatives of order ≤ 2 at the centre),

since f_ij y_i y_j ≤ |f_ij|(y_i² + y_j²)/2. (V): this is ≤ 0 at all positions. (M): as in program I, but for boxes of any size, and with Σ_j|f_ij| at the centre plus ½Σ_{j,l} sup|f_ijl| (all in the scaled variables) in the place of Σ_j r_j sup|f_ij|. The rule at the zero shapes as in program I, but in charts 1 and 2 only: in chart 1 x = (0, 0, 0) is the unit triangle, in chart 2 the triangle (1, 1, √3). (In chart 3 it is the triangle (1, √3, 2), which isn't a zero shape.) A box that no rule closes is halved. If a box has been halved more than 100 times, the half width it is about to halve is below 10⁻¹⁰, or one part needs more than 2·10⁹ boxes, the program stops this part, starts no new one and prints "NOT CLOSED" at the end.

◇ *Boxes left to chart 3 after a face step.* Program II drops no face as lying outside the sorted set, but it leaves faces to chart 3, which knows of admissible triangles only. Again nothing is lost. Take p as in 3.2.3 (the error allowances in (M) are positive and rounded up, so its inequality is strict here too), and in charts 1 and 2 follow p̂, the image of p under the projections to the kept faces. Then f(p̂) ≥ f(p) > 0 and ex(p̂) ≤ ex(p), with equality only if p̂ = p; so p̂ = p as soon as p̂ is admissible. As f(p̂) > 0, its box isn't closed by (V) or at a zero shape, and must in the end be left to chart 3.
 – *In chart 1* p̂ is always admissible. The area is ½ sin A₁ sin A₂ sin A₃/sin²α. As ∂α/∂d_j = −π/6, the derivative of its logarithm in d_j is (π/6)(2cot A_j + 2cot α − cot A_a − cot A_b), a, b the other two indices. All coordinates are ≥ 0, so A_a, A_b ≥ α and this is ≥ (π/3)cot A_j. And A_j ≤ 90°: otherwise α ≤ ½(180° − A_j) < 45° and A_j = α + 90°·d_j ≤ α + 45° < 90°. So ex never falls in d_j, only lower faces are kept, and s falls.
 – *In chart 2* p̂ is admissible when its box is left to chart 3: all coordinates are ≥ 0, w := 1 − s ≥ 0 gives α = 30°(1 + w) ∈ [30°, 45°], A₃ = α + 90°·d₃ lies between −15° and 135°, and sin A₃ = L₃ sin α > sin α, so A₃ > α, that is d₃ > 0.
So p itself, with L₃ ≥ 2cos(π/16), is left to chart 3, whose starting boxes contain it. *In chart 3* no box is dropped or left out after a face step, before one only boxes without a point of the sorted set. So an image p̂ of p with f(p̂) > 0 is in a box that is closed in the end. In chart 3 only (V) closes a box, and it can't close this one. ∎

*Positions.* The points (i e(0) + j e(60°))/m, 0 ≤ i, j < m, with m = 32, and m = 64 where 32 doesn't suffice. They are the vertices of a triangular grid of side 1/m on the torus. Let g be a function with all second directional derivatives ≤ M in modulus, and g̃ the function that is linear on each grid triangle and equals g at the vertices. Then **|g − g̃| ≤ M/(6m²)**: on a triangle with circumcentre o the function ±(g − g̃) + (M/2)|x − o|² is convex, so at most its greatest value at the vertices, which is (M/2)/(3m²), the circumradius being 1/(m√3). Here M = Σ_k(2π|k|)²|g_k|. The bound in (V) is a convex function of the values f(0), f_i, f_ij at the position (φ is a maximum of linear functions), and Lipschitz in them with the constants 1, 1 and ½ (for f_ij, i < j: 1). So its values at the grid points plus these errors bound it at every position.

*Tables.* w_k and the cosines with derivatives at 16384 nodes, in interval arithmetic with own series for sine and cosine. Near a multiple t₀ of 60°, with δ = t − t₀, the pole is divided out: sin 3δ = 2 sin(δ/2)(cos(δ/2) + cos(3δ/2) + cos(5δ/2)) and e(t) − e(t₀) = 2 sin(δ/2)·e((t + t₀)/2)^⊥, so 3cot 3t·sin(π⟨k, e(t)⟩) is written without the factor sin(δ/2). *Rounding.* In the tables and in the geometry of a box (sides, angles, edge vectors, ex, with their first and second derivatives) every number is a centre and a radius, and every operation widens the radius. No library sine or cosine is trusted; the library's arccosine only makes guesses, whose range and whose cosines are checked. The sums over the waves are plain double precision sums. Their errors are charged in (V) and (M): 10⁻⁸, 10⁻⁷ and 10⁻⁵ times the majorants of the values, of the first and of the second derivatives. The majorants of the w_k and the cosines and of their derivatives of orders 1 to 3 are first raised by .01, .1, 1 and 10, those of the derivatives of the phases and of the angles t_i ± B_i by 10⁻³r_i and 10⁻³r_iΣ_jr_j. A box is halved unless the two edge vectors that enter the phases are known up to 10⁻¹², their first derivatives up to 10⁻¹²r_i and the second ones up to 10⁻¹⁰r_ir_j. The phases are π(|p| + |q|) ≤ 6π times that, so their derivatives are known to 1.9·10⁻⁸ and 1.9·10⁻⁶ of the raised majorants. Every other input of the sums is known to 2·10⁻⁹, 10⁻⁸ and 10⁻⁶ of its majorant (value, first and second derivatives; checked by the program). At most 3 inputs enter a term of a value and at most 8 a term of a derivative, of which one at most is a phase's derivative of the highest order in question. So the errors are ≤ 6·10⁻⁹, ≤ (7 + 1.9)·10⁻⁸ and ≤ (7 + 1.9)·10⁻⁶ of the majorants, up to products of errors, and the charges cover them. (Term by term the inputs are fewer: 4.1·10⁻⁹, 2.3·10⁻⁸ and 1.93·10⁻⁶. So the charges are at least 2.4, 4.3 and 5.1 times the errors.) The roundings of the sums themselves are below 10⁻¹³ of the majorants for the values and below 2·10⁻⁹ for the derivatives. The bound M/(6m²) is applied to the polynomials with the computed coefficients, whose M the program computes; at every position they differ from the true ones by at most the charge, so the charge enters once.

The two programs were written by two authors. They have in common the statement and the coefficient files. The mirror is used by program II, and by program I for Table A and in its second run for Table R. A third program by a third author, in the half angles of Lemma 3.7 and without steps to faces, closed both tables too (Appendix A.1).

### 3.2.5 Outcome

Both programs were run with ex on the right of (C) unchanged, on both tables. No box was left in any run. (Program II is the version `cert2_safe.cpp`. Its parent `cert2_tight.cpp` differs from it in five places of the code, listed in Appendix A.1; nothing is loosened. The first version has a test for the edge vectors ten times weaker than the one described under *Rounding*, so the count of errors given there isn't made for it. All three closed both tables, with the same numbers of boxes.)

| program | table | shapes | boxes | outcome |
|---|---|---|---|---|
| I | R | all | 209,676,824 | closed |
| I | R | B₁ ≤ B₂, the rest by the mirror | 144,917,477 | closed |
| I | A | B₁ ≤ B₂, the rest by the mirror | 127,079,915 | closed |
| II | R | d₁ ≤ d₂, the rest by the mirror | 20,081,346 | closed |
| II | A | d₁ ≤ d₂, the rest by the mirror | 18,064,677 | closed |

So F ≤ ex for every admissible triangle, every turn and every position, for Φ_R and for Φ_A. With the vectors and constants computed after the tables this proves Theorem 3.5. ∎ (computer-assisted; files, commands and times: Appendix A)

**Self-check.** (C) is one-sided, and so is what the programs prove. The boxes cover: all of 𝒫 (Lemmas 3.7 and 3.8, the charts' ranges above), up to a cyclic renaming that keeps the sense of the vertices, and for the runs with the mirror up to the exchange of the two shorter sides; all turns; all positions modulo L₁ (F has period L₁ in the position).
Exists: "the longest side": three numbers, any one on ties; "the circumradius": the triangle is not degenerate, by the strict inequality in the proof of Lemma 3.7; "the centroid": always; "the angle α" of Lemma 3.8: r ≥ ½, as the sides are ≥ 1. One instance per case at a boundary: the unit triangle and (1, 1, √3), f = 0, closed by the rule at the zero shapes; a side of length 2 (then r = 1 and a right angle opposite: B₃ = 0, B₁ + B₂ = 90°; inside chart O of program I with y₃ = 0, on the edge x₂ = x₃ = 0 of chart 3 of program II); circumradius exactly 1 (B₃ = |90° − B₁ − B₂|; w = 1 − s = 0).

## 3.3 From the certificates to prices

Source: `FLOOR2:NET`, `COUNTR:RIMNET21`, `SEAM:RIMPRICE` (`seam/L2_PRICE.md`), `L9_SHORT.md` 1.4, 3.1, 3.2, 6 (T). New wording: one cutting lemma for all uses, one rim price at every scale.

### 3.3.1 Cutting a point set along a line

*Top paths.* Let L be a unit lattice, t a unit vector, n = t^⊥, c a real number. The *level* of z is ⟨z, n⟩. Let the row of L nearest in direction to t make the angle τ with t, |τ| ≤ 30°; by a mirror image let 0 ≤ τ ≤ 30°. Put u₁ = e(τ), u₂ = e(τ − 60°), u₃ = e(τ + 60°) = u₁ − u₂, angles measured from t. Among the six unit vectors of L u₃ has the greatest n-component, sin(60° + τ) ≥ h. A site a is a *top site* for c if its level is ≤ c and that of a + u₃ is > c. Each line of L in the direction u₃ carries exactly one top site. If a is one, the top site on the next such line is a + u₁ if its level is ≤ c, and a + u₂ otherwise (its level is that of a minus sin(60° − τ), and a + u₂ + u₃ = a + u₁). So the top sites form a path Π(L, c) with steps u₁, u₂, each of which advances by at least ½ in the direction t. **The sites of level ≤ c are exactly those on or below Π(L, c), and the unit triangles of L below it are exactly those with all three corners of level ≤ c.** (Below a step u₁ from a lies the triangle with third corner a + u₂, above it the one with a + u₃. Below a step u₂ lies the one with a − u₃, above it the one with a + u₁, whose level is > c.)

> ◇ **Lemma 3.9 (a good level).** There are absolute σ_\* ∈ (0, 1/8] and C with the following property. Let Y be 1-separated with a Delaunay triangulation, t, n as above, z₀ a point, ℓ ≥ 1, and c_a + 100 ≤ c_b. Let U = {z : |⟨z − z₀, t⟩| ≤ ℓ/2 + 10, c_a ≤ ⟨z, n⟩ ≤ c_b}. Let the triangles that meet U be admissible and cover U, and let a unit lattice L fit Y on U up to σ ≤ σ_\* with misfit m. Then there is a level c ∈ [c_a + 20, c_b − 20] such that the following holds with **err := σℓ + m/(c_b − c_a) + 1.**
> Let V⁺ be the set of the points p of Y with |⟨p − z₀, t⟩| ≤ ℓ/2 + 5 and either ⟨p, n⟩ > c + 3, or |⟨p, n⟩ − c| ≤ 3 and p has a partner site of level > c. Let 𝒯⁺ be the set of the admissible triangles with a corner in V⁺ and with centroid in the *column* |⟨z − z₀, t⟩| ≤ ℓ/2, G⁺ their union. (Far above U nothing is asked of the triangles, and a large one can have corners beside the column. In every use all the triangles in question are admissible: by Lemma C3 for a hoop (Proposition 3.11, 5.3, Lemma 6.2); in Proposition 3.10, in Lemma 6.4 and in Lemma A of Section 9.6 because they meet the region where that is assumed.) Let Π be the part of Π(L, c) in the column, b the number of its sites.
> (a) The edges of ∂G⁺ at levels ≤ c + 5 are, but for ≤ C·err of them, the edges that join the partners of consecutive sites of Π; and all but ≤ C·err edges of Π occur. They are run in the direction t (G⁺ lies on their left).
> (b) For every edge function Φ′ of Proposition 3.3 made from Φ_R or Φ_A the sum of Φ′ over the edges of ∂G⁺ at levels ≤ c + 5 differs from its sum over Π by ≤ C·err.
> (c) The angles of the triangles of 𝒯⁺ at points not in V⁺ add up to ≤ πb + C·err.
> (d) The part of the column above Π and at level ≤ c + 5 that is not covered by G⁺ has area ≤ C·err. The same holds for the part of G⁺ below Π.
> C depends on the two certificates only.

*Proof.* Call a point of Y in U without partner, and a site in U that has no point of Y within σ, a *bad object*. There are ≤ 2m. Each has its level within 10 of c for c in an interval of length 20. So for some c in the given interval at most 80m/(c_b − c_a) bad objects have levels within 10 of c. (The interval has length ≥ ⅗(c_b − c_a).) Take it.
A site a of level within 6 of c in the column is called *good* if no bad object is within 4 of it and it is at distance ≥ 5 from the two ends of the column. A bad object spoils ≤ C sites and the ends spoil ≤ C. So all but C(m/(c_b − c_a) + 1) sites are good.
*At a good site a, with partner y(a), the triangles at y(a) are the six triangles whose corners are the partners of the corners of the six unit triangles of L at a.* Let T be a triangle with the corner y(a). Its sides are ≤ 2, so its corners are partners of three sites, and their triangle T_L has circumradius ≤ 1 + Cσ and angles ≥ 30° − Cσ. The sides of T_L are ≤ 2 + 2σ < √7, so each is 1, √3 or 2. The two bounds exclude (1, 1, 2), which is degenerate, and (2, 2, 2), whose circumradius is 2/√3. The triples (1, √3, √3), (1, 2, 2), (√3, √3, 2) and (√3, 2, 2) don't occur in L, as the area of a triangle of sites is a multiple of √3/4. So T_L has the sides (1, 1, 1), (1, 1, √3), (1, √3, 2) or (√3, √3, √3). In the last three cases its circumcentre is a site q with |q − a| = 1. Then y(q) exists and lies within σ of q; the circumcentre of T is within Cσ of q and its circumradius is ≥ 1 − Cσ. So y(q) lies in the open circumdisk of T, against the Delaunay property. So T_L is a unit triangle. The triangles at y(a) cover a neighbourhood of y(a), as y(a) is at distance > 2 from the ends of U. So all six unit triangles at a occur.
Near good sites a point of Y is in V⁺ exactly if its partner has level > c: if the point is more than 3 above or below the line this is clear. So a triangle at y(a) belongs to 𝒯⁺ exactly if the unit triangle it comes from has a corner of level > c, that is, lies above Π (up to the condition on the centroids, which matters only at the ends).
(a) An edge at y(a) of ∂G⁺ lies between a triangle below Π and one above Π, so it comes from an edge of Π, and conversely. The triangle of G⁺ lies above. The other edges of ∂G⁺ at levels ≤ c + 5 have an end that is within C of a bad object or of an end of the column, because a triangle of 𝒯⁺ has all corners at levels ≥ c − 3 − σ, and ∂G⁺ has no edge with both ends at levels in (c + 1, c + 5] near good sites. There are ≤ C·err of them.
(b) By (a) and Proposition 3.3 (d): each of the ≤ 2ℓ + C edges common to both changes Φ′ by ≤ C·2σ, and the others count ≤ C each.
(c) The sides of the triangles of 𝒯⁺ are ≤ 2. So a corner of one that isn't in V⁺ is within 2 of the column and has level in [c − 3 − σ, c + 3]. If it isn't the partner of a good site, it counts ≤ 2π and there are ≤ C·err such corners. If it is y(a), a good, then a has level ≤ c and is a corner of a unit triangle with a corner of level > c. So a is on Π: a + u₃ has the greatest level among the neighbours of a. The angle at y(a) is that above Π at a, up to Cσ. All angles above Π are > 0, and the sum of (angle above Π − 180°) over the sites of Π is, up to 180°, the difference of its first and its last direction. So the sum over the good ones is ≤ πb + Cσℓ + C.
(d) In a neighbourhood of a good site both triangulations agree up to Cσ. The rest has area ≤ C for each bad object and for each end. ∎

*(The set above Π may be bounded above by anything; the lemma speaks of what is near the line only. For a region below a line turn the picture by 180°.)*

### 3.3.2 The price of a boundary between two classes

> ◇ **Proposition 3.10.** In the setting of Section 2.1, with J from Section 2.3: at almost every x ∈ J, liminf_{r→0} m(B̄(x, r))/(2r) ≥ b. So **m(X) ≥ b·H¹(X ∩ J) for every Borel set X ⊂ G.**

*Proof.* Let h_c = 1/j, j ≥ 8 an integer. Let x ∈ J be a point as in Lemma 2.2 (a) and Lemma 2.3 for all these h_c (almost every x), E, E′ the two classes, ν the normal that points into E. Let ρ be so small that σ(ρ) ≤ σ_\* (Lemma 3.9). For n ≥ n(x, ρ) let L₁ = L_{x,ρ} be the lattice of the collar on the side of E, L₂ that on the side of E′. By Lemma 2.3 (ii) and Proposition 2.1 (a) the turn ω_n = d(dir L₁, dir L₂) has

 H_nω_n ≥ H_nd(θ_E^n, θ_{E′}^n) − K(x, ρ) − K′(x, ρ) − 1 → ∞ (n → ∞).  (3.7)

Use coordinates scaled up by H_n, put ℓ := ρH_n and apply Lemma 3.9 twice: with n = ν, L = L₂ in the collar {−5h_cℓ ≤ ⟨z − x, ν⟩ ≤ −h_cℓ}, and with n = −ν, L = L₁ in the other one. In both, σ = σ(ρ) and m/(c_b − c_a) ≤ σ(ρ)ℓ²/(4h_cℓ) ≤ σ(ρ)ℓ/h_c. We get two levels, sets V⁺ and V^+′, and let G be the union of the triangles that have a corner in V⁺, a corner in V^+′, and their centroid in the column. (A triangle near one of the levels has all its corners in the V of the other one.) ∂G consists of the edges near the lower level, those near the upper level, and ≤ C(h_cℓ + 1) edges near the ends of the column. Let Φ′ be one of the functions of Proposition 3.3 with frame lattice L₂ and with ⟨P′, ν⟩ ≥ b (Corollary 3.6; Φ_R and Φ_A satisfy (C) by Theorem 3.5). The lower path Π has end-to-end vector X with |X − ℓt| ≤ C, X^⊥ = ℓν + O(1); so by Proposition 3.3 (b) its sum is ≥ bℓ − C. The upper path consists of unit edges of L₁, so by Proposition 3.3 (c) its sum is ≤ C/ω_n in modulus. By Proposition 3.3 (a) and Lemma 3.9 (b)

 ex(G) ≥ bℓ − C/ω_n − C(σ(ρ)/h_c + h_c)ℓ − C.  (3.8)

G lies in the scaled disk of radius (½ + 6h_c)ρ round x. Divide by H_n and let n → ∞: by (3.7) 1/(ω_nH_n) → 0, so m(B̄(x, (½ + 6h_c)ρ)) ≥ (b − Cσ(ρ)/h_c − Ch_c)ρ. This holds for all small ρ. With ρ → 0 the lower limit in question is ≥ (b − Ch_c)/(1 + 12h_c), for every h_c = 1/j. The second statement is (2.4). ∎

*(The error in Lemma 3.9 (b) doesn't contain 1/ω_n: the bound (c) of Proposition 3.3 is used once, for the whole exact path of L₁, never edge by edge. That is why ω_n may tend to 0.)*

### 3.3.3 The price of a rim over a lattice with another direction

*Setting at a rim.* In addition to 2.1: Y_n = A_n is a hoop as in 2.5, in coordinates moved by an isometry; 𝓡 ⊂ ∂G is an open arc of a circle (or the whole circle) or an open segment; near each point of 𝓡 the scaled polygons (1/H_n)∂F_n converge to 𝓡 (in the Hausdorff sense), F_n lying on the side of G; the directions of the sides there converge to those of 𝓡. G is a Lipschitz domain (in the uses a disk, a rectangle, or a block between two radii). Let O be the union of G and of small open disks round the points of 𝓡, whose closures don't meet ∂G ∖ 𝓡 and in which G is the part on one side of 𝓡. For every compact K ⊂ O and n ≥ n(K) the triangles that meet H_nK have excess ≤ M·H_n. Then a subsequence of the measures (1/H_n)·Σex(T)·(unit mass at the scaled centroid), taken over the triangles near such K, converges vaguely on the open set O to a measure m̄. It is carried by G ∪ 𝓡, as the scaled F_n lie, near 𝓡, within o(1) of G, and m̄ = m on G.

> ◇ **Proposition 3.11.** Let x ∈ 𝓡 be a point as in Lemma 2.3 for all h_c = 1/j, j ≥ 8 an integer, E the class with the trace at x, and suppose that
> (3.9) for every h_c = 1/j, j ≥ 8, and every small ρ the least distance ζ_n(ρ) between the directions of the sides of F_n within scaled distance ρ of x and the direction of L_{x,ρ}^n satisfies H_n·ζ_n(ρ) → ∞ (n → ∞).
> Then liminf_{r→0} m̄(B̄(x, r))/(2r) ≥ b.

*Proof.* As before, with the rim in the place of the upper level. Let n be the outer normal of 𝓡 at x. Put ℓ := ρH_n and apply Lemma 3.9 to the collar at scaled depths between h_cρ/2 and 3h_cρ, scaled up by H_n, with L = L_{x,ρ}; for ρ small σ(ρ) ≤ σ_\* and the rim over the column lies within h_cρ/8 of the tangent at x. G := the union of the triangles with a corner in V⁺ and with centroid in the column; ∂G consists of the edges near the level, of the rim sides over the column, up to C(h_cℓ + 1) at the ends, and of ≤ C(h_cℓ + 1) edges near the ends of the column. Take the frame lattice L_{x,ρ} and P′ with ⟨P′, n⟩ ≥ b. The lower path gives ≥ bℓ − C. The rim sides are consecutive unit edges, run with F_n on the left, so with monotone directions, which stay at distance ≥ ζ_n(ρ) from the rows of the frame. By Proposition 3.3 (c′) their sum is ≤ C/ζ_n(ρ) in modulus. So ex(G) ≥ bℓ − C/ζ_n(ρ) − C(σ(ρ)/h_c + h_c)ℓ − C, and the end is as before. ∎

> ◇ **Corollary 3.12 (hoops at the scale R).** For the hoops of Section 2.5: **a(α) ≥ b for almost every α, and μ(open disk) ≥ b·H¹(J).** So
>  μ(closed disk) ≥ ∫_0^{2π} a(α)dα + b·H¹(J).  (3.10)

*Proof.* The second statement is Proposition 3.10 with H_n = R_n. For the first let α be a point at which Lemma 2.3 holds for all h_c = 1/j, j ≥ 8, with class E, at which a(α) is the density of μ, and with τ_E(α) ≠ 0 mod 60°. This is almost every α, by (2.7). The sides within scaled distance ρ of e(α) have directions within 1.1ρ + o(1) of α + 90° (C5 (b)), and dir L_{x,ρ}^n → θ_E by Lemma 2.3 (ii). So for ρ ≤ |τ_E(α)|/4, ζ_n(ρ) ≥ |τ_E(α)|/2 for large n, and (3.9) holds. As m̄ = μ near the rim, a(α) ≥ b. Finally ∫a ≤ μ(circle), and the circle and the open disk are disjoint. ∎

Self-check. Units: b is an area per unit of length, excess/H per scaled length. No optimality is used in 3.9 and 3.10; 3.11 and 3.12 use C1, C3 to C5.
Exists: "a level c": an average over an interval; "the partner y(q)": q is within 5 of a good site; "the image P′": Corollary 3.6; "the class E at x": Lemma 2.2. Boundary cases: τ = 0 in the top path (then u₁ keeps the level and Π is a row); τ = 30° (both steps are used in turn); a boundary between two classes with one limit direction (ω_n → 0, but H_nω_n → ∞); a rim side parallel to a row at the point x itself (excluded, a null set).

---

# 4. Flat walls

*(In this section F denotes the number .3540, called F° elsewhere.)*

*Source:* `RELAYR:UP` (its sections on the cost and on slides), `WALLGAP:LEMMA-W`, `WALLGAP:ALLTILTS`, `WALLGAPR:WCAP`, `E77REV:OWN`, `COUNTR:WALL30`; here with one definition of the cost and complete proofs.

In this section the *wall* is the line y = 0 and points below it are kept. The *depth* of a point (x, y) is −y. A tilt τ is an angle modulo 60°; we always take |τ| ≤ 30°. A *lattice at tilt τ* is a unit lattice with a row in the direction e(τ). C is an absolute constant that may change from line to line; o(N) is meant for N → ∞.

𝒢 is the set of tilts τ for which a lattice at tilt τ has no nonzero lattice vector along the wall. The tilts outside 𝒢 are countably many (one for each direction of a lattice vector), so 𝒢 has full measure.

## 4.1 The cost of a wall, and w(τ)

**Walls and paths.** A *wall at tilt τ* is a 1-separated set X ⊂ {y ≤ 0} for which there are a number T ≥ 1 and a lattice L at tilt τ with

 X ∩ {y < −T} = L ∩ {y < −T}.

We say that X has *lattice L* and *skin depth T*. A *path* of X is a sequence Π = (p₁, …, p_b), b ≥ 2, of sites of L at depths > T in which every step p_{i+1} − p_i is a unit vector with positive first coordinate. We also write Π for the polygonal line through these points; it is the graph of a function over the interval [s, s + N] from the first coordinate s of p₁ to that of p_b. This interval is the *stretch* of Π and N its length. G(Π) = {(x, y) : s ≤ x ≤ s + N, Π(x) ≤ y ≤ 0} is the region between the wall and the path, n(X, Π) the number of points of X in G(Π) that don't lie on Π, and

 **c(X, Π) = |G(Π)| + (√3/4)(N − b) − h·n(X, Π).**  (4.1)

*Paths exist.* For every T, every s and every N ≥ 3 there is a path with depths in (T, T + 2] whose stretch has its ends within 1 of s and of s + N. By a mirror image let 0 ≤ τ ≤ 30°. Every point has a site within 1/√3, so there is a site of depth between T + .4 and T + 1.6 with first coordinate within .6 of s; let (a, a + 1] with T ≤ a ≤ T + 1 contain its depth d. The step e(τ − 60°) has first coordinate ≥ 1/2 and raises the depth by sin(60° − τ); the step e(τ) has first coordinate ≥ h and lowers it by sin τ; and sin(60° − τ) + sin τ = cos(30° − τ) ≤ 1. Take the first step if d + sin(60° − τ) ≤ a + 1, otherwise the second; then the new depth is > a + 1 − sin(60° − τ) − sin τ ≥ a. So the path stays in (a, a + 1], and it can be continued until its first coordinate is within 1 of s + N.

◇ **Lemma 4.1 (the path doesn't matter).** (a) Let Π, Π″ be two disjoint paths of sites of one unit lattice L, Π″ below Π, both paths in one horizontal strip of height S, S ≥ 1, their stretches [s, s + N] and [s″, s″ + N″] with |s − s″| ≤ a, |s + N − s″ − N″| ≤ a, a ≥ 1. Let K be the closed region between them over the common part of the stretches, b and b″ the numbers of their sites, n_K the number of sites of L strictly between them over that part. Then

 | |K| − h(n_K + b/2 + b″/2) | ≤ C·a·S.  (4.2)

(b) If Π, Π′ are paths of one wall X with all depths ≤ T₁, T₁ ≥ 1, and their stretches have ends at most a ≥ 1 apart, then |c(X, Π) − c(X, Π′)| ≤ C·a·(T₁ + 1).

*Proof.* (a) If the common part of the stretches is shorter than 4 (or empty), all sites in question lie in a rectangle with sides ≤ C·a and S, and every term of (4.2) is ≤ C·a·S. Let it be longer. Edges of the lattice triangulation don't cross. So a lattice triangle whose interior meets K, and that isn't contained in K, meets one of the two vertical lines that bound K; these triangles lie within distance 1 of two segments of length ≤ S + 1, so there are at most C·S of them. Let 𝒯 be the set of lattice triangles in K. Each has area h/2, so |K| = (h/2)|𝒯| + O(S). Let t(v) be the number of triangles of 𝒯 at the site v; then |𝒯| = (1/3)Σ_v t(v). At most C·a·S sites in question have distance < 2 from the bounding lines or lie on the parts of the paths outside the common stretch (sites are 1-separated, and these places have area ≤ C·a·S; there t(v) ≤ 6). For the others t(v) = 6 if v is strictly between the paths, and t(v) = β(v)/60° if v lies on a path, β(v) the angle of K at v. Along the remaining piece of one path the angles 180° − β(v) are, up to one sign, the turns of the path, and their sum is the difference of two directions in (−90°, 90°). So Σβ(v) over the sites of one path is 180° times their number, up to 180°. Hence |𝒯| = (1/3)(6n_K + 3b + 3b″) + O(aS), which is (4.2).

(b) If N < 3, every term of c(X, Π) and of c(X, Π′) is ≤ C·a·(T₁ + 1). Let N ≥ 3. Take a path Π″ of X with depths in (T₁, T₁ + 2] and ends within 1 of those of Π. It is below Π and disjoint from it. It is enough to compare Π with Π″ and Π′ with Π″, so let us do the first. Let K, n_K, b, b″ be as in (a). Up to strips of width ≤ a + 1 at the two ends, whose area and whose number of points of X are ≤ C·a·(T₁ + 1), the region G(Π″) is G(Π) together with K. The points of X in K are the sites of L there, because K lies below depth T. So |G(Π″)| − |G(Π)| = |K| + O(a(T₁ + 1)), n(X, Π″) − n(X, Π) = b + n_K + O(a(T₁ + 1)) and, with (4.2),

 c(X, Π″) − c(X, Π) = h(n_K + b/2 + b″/2) − (√3/4)(b″ − b) − h(b + n_K) + O(a(T₁ + 1)) = O(a(T₁ + 1)),

because √3/4 = h/2. ∎

*Joining.* If a path is cut at one of its sites into two paths Π₁, Π₂, then c(X, Π) = c(X, Π₁) + c(X, Π₂) + O(T₁ + 1): the site is counted in both numbers b, and at most T₁ + 1 points of X lie above it on the vertical line through it.

**Definition.** For a wall X with skin depth T put

 cost(X) = lim_{M→∞} inf { c(X, Π)/N : Π a path of X with depths in (T, T + 2], N its length, N ≥ M },

and w(τ) = inf cost(X) over all walls X at tilt τ. So cost(X) is the lower limit of cost per length over all stretches whose length tends to ∞. By Lemma 4.1 (b) any other rule that offers, up to a bounded error at the ends, a path of bounded depth for every stretch gives the same number, and so does a larger skin depth. The definition gives at once:

 (4.3) for all η > 0 and M there are a path Π of X and N ≥ M with c(X, Π) ≤ (cost(X) + η)N.

*Two examples.* (i) A wall that contains a full unit row on y = 0 and below it the sites of the row's own lattice has cost 0: take Π along the row at depth mh, with N an integer. Then b = N + 1, |G| = Nmh, and each of the m rows above has N or N + 1 points in G(Π). So −√3/4 − hm ≤ c(X, Π) ≤ −√3/4. (ii) At a tilt τ ∈ 𝒢 the bare lattice L ∩ {y ≤ 0} has cost √3/4, at every position of L (Lemma 4.3 (c)).

**Lemma 4.2.** For every tilt 0 ≤ w(τ) ≤ √3/4, and w(−τ) = w(τ).

*Proof.* The mirror image (x, y) ↦ (−x, y) maps the walls at tilt τ to those at tilt −τ and paths to paths, and keeps (4.1).

*Lower bound.* Let X be a wall with lattice L and skin depth T, Π a path with depths in (T, T + 2] and stretch [s, s + N], N ≥ 3. Take a site z of L with depth between T + 4 and T + 6 and first coordinate within 1 of s + N/2, and let ρ be the point reflection in z. ρ maps L to itself. Let S be twice the depth of z, S ≤ 2T + 12, and let Q be the rectangle [s, s + N] × [−S, 0]. Let Y be the set of points of X in Q at depth ≤ S/2 together with the points of ρ(X) in Q at depth ≥ S/2. In the band of depths between T and S − T both X and ρ(X) are L; so two points of Y, one from X and one from ρ(X), are either sites of L or have distance ≥ 4. So Y is 1-separated, and Oler's inequality (a 1-separated subset of a compact convex set K has at most (2/√3)|K| + (1/2)·perimeter(K) + 1 points) gives

 |Y| ≤ (2/√3)NS + N + S + 1.

On the other hand ρ(Π), run backwards, is again a path of sites of L, with b sites and its stretch within 2 of [s, s + N]. Apply (4.2) to Π and ρ(Π), K the region between them. Up to errors C(T + 1), |Y| = 2n(X, Π) + 2b + n_K and NS = 2|G(Π)| + |K| = 2|G(Π)| + h(n_K + b). Eliminate n_K: |Y| = 2n + b + (NS − 2|G|)/h + O(T + 1). As 1/h = 2/√3, Oler's inequality becomes 2n + b − 2|G|/h ≤ N + O(T + 1). Times h/2 = √3/4: −c(X, Π) ≤ C(T + 1). Divide by N → ∞: cost(X) ≥ 0.

*Upper bound.* Let L be a lattice at tilt τ, B⁻ = L ∩ {y ≤ 0}, B⁺ = L ∩ {y ≥ 0}. The set −B⁺ is a wall at tilt τ too, with lattice −L. Take a path Π⁻ of sites of L at depths in (1, 3], and a path Π⁺ of sites of L at heights in (1, 3], so that −Π⁺, run backwards, is a path of −B⁺; choose both with ends within 1 of 0 and N. Let b⁻, b⁺ be their numbers of sites and n₀ the number of sites of L on the wall over the stretch. By (4.2) with S = 6 the region between Π⁻ and Π⁺ has area h(n⁻ + n⁺ − n₀ + b⁻/2 + b⁺/2) + O(1), n⁻ = n(B⁻, Π⁻), n⁺ = n(−B⁺, −Π⁺). So

 c(B⁻, Π⁻) + c(−B⁺, −Π⁺) = (√3/2)N − h·n₀ + O(1).  (4.4)

So for each N one of the two walls has c ≤ (√3/4)N + O(1), and one of them does so for arbitrarily large N. ∎

**Lemma 4.3 (tilts in 𝒢).** Let τ ∈ 𝒢 and let L be a lattice at tilt τ.

(a) For every ε > 0 there is S(ε, τ) such that for every point v there are t ∈ [0, S(ε, τ)] and a lattice vector λ of L with |(t, 0) − v − λ| ≤ ε. In words: slides along the wall of length ≤ S(ε, τ) bring the lattice within ε of any position, its depth included.
(b) For every ε > 0 there is η > 0 such that S(2ε, τ′) can be taken equal to S(ε, τ) for all τ′ ∈ 𝒢 with |τ′ − τ| ≤ η.
(c) For every bounded interval I the number of sites of L with depth in I and first coordinate in [s, s + N] is |I|N/h + o(N), and every path Π with depths in (1, 3] and length N has c(L ∩ {y ≤ 0}, Π) = (√3/4)N + o(N). Both o(N) are uniform in s and in the position of L.
(d) Let X be a wall with lattice L and skin depth T, B = L ∩ {y ≤ 0}, Π a path of X with depths in (T, T + 2] and stretch [s, s + N]. Then

 c(X, Π) = (√3/4)N − h·( #(X ∖ L) − #(B ∖ X) ) + o(N),  (4.5)

both sets counted over s ≤ x ≤ s + N, o(N) depending on T and τ only. At most one site of L lies on the wall itself, so B may also be read as L ∩ {y < 0}.

*Proof.* Let Λ be the group of lattice vectors of L and 𝕋 = ℝ²/Λ. The closure of {(t, 0) + Λ : t ∈ ℝ} is a closed connected subgroup of 𝕋. If it isn't 𝕋, it is a circle, and then (t, 0) ∈ Λ for some t > 0, against τ ∈ 𝒢. So it is 𝕋, the half line t ≥ 0 is dense too, and (a) follows by compactness. By Weyl's theorem on uniform distribution (for a dense linear flow on a torus the averages (1/N)∫₀^N g(u + (t, 0))dt of a Riemann integrable g tend to the mean of g, uniformly in u) we get (c), first part: up to at most C(|I| + 1) sites at the ends, the number in question is ∫_s^{s+N} g(t)dt, g(t) the number of sites with depth in I and first coordinate in [t, t + 1]; g is a Riemann integrable function of the position of L modulo Λ, with mean |I|/h.

(b) Let L′ be a lattice at tilt τ′, Λ′ its group, Λ′ the turn of Λ by τ′ − τ. Every v is congruent modulo Λ′ to some v₁ with |v₁| ≤ 1. Take t, λ from (a) for v₁; then |λ| ≤ S(ε, τ) + 1 + ε. For the turned vector λ′ ∈ Λ′ we have |λ′ − λ| ≤ |τ′ − τ|(S(ε, τ) + 2) ≤ ε if η is small. So |(t, 0) − v₁ − λ′| ≤ 2ε.

(c), second part. Lower the lattice by d ∈ [0, 2] and the path with it. The region G gains the area Nd, and the sites that enter are those with 0 < y ≤ d over the stretch. Their number f_N(d) is dN/h + o(N), uniformly in d ∈ [0, 2] too: f_N doesn't decrease in d, and if |f_N(d_i) − d_iN/h| ≤ εN for the finitely many multiples d_i of ε in [0, 2 + ε], as for N ≥ N(ε), then |f_N(d) − dN/h| ≤ 3εN for all d ∈ [0, 2]. So c changes by o(N), uniformly in d. A shift of the lattice and the path along the wall changes nothing in (4.1). Every translate of L is L shifted by a vector (a, −d) with 0 ≤ a, d ≤ 2. With Lemma 4.1 (b) for the choice of the path: the costs of any two bare walls at tilt τ, over any two stretches of lengths N + O(1), differ by o(N). The lattice −L is a translate of L. So the two costs in (4.4) are equal up to o(N); and n₀ ≤ 1, because two sites on the wall would differ by a lattice vector along it. So each is (√3/4)N + o(N).

(d) With the same path Π for X and for B, c(X, Π) − c(B, Π) = −h(n(X, Π) − n(B, Π)), and the bracket is the difference of the two numbers in (4.5), up to at most C(T + 1) points on the two vertical end lines. Now use (c) and Lemma 4.1 (b). ∎

**Lemma 4.4.** w is upper semicontinuous at every τ₀ ∈ 𝒢: limsup_{τ→τ₀} w(τ) ≤ w(τ₀). So w is measurable.

*Proof.* Let η > 0. We fix in this order: a wall X₀ at tilt τ₀ with cost(X₀) < w(τ₀) + η, its lattice L₀ and skin depth T; then ε ∈ (0, 1/100) and δ = √(6ε), with δ + 6ε ≤ η; S = S(ε, τ₀); by (4.3) a path Π₀ of X₀ of length N ≥ (T + 1)(S + 1)/η with c(X₀, Π₀) ≤ (w(τ₀) + 2η)N, its stretch [s₀, s₀ + N]. Now let τ be any tilt with |τ − τ₀|·(N + S + T + 20) ≤ ε, and L a lattice at tilt τ. We build a wall X with lattice L.

*Blocks.* Let P = N + S + 2. For each integer j we shift X₀ along the wall by a number t_j ∈ [jP + 1 − s₀, jP + 1 − s₀ + S], so that the shifted stretch I_j = [s₀ + t_j, s₀ + t_j + N] lies in [jP + 1, (j + 1)P − 1]. Let q_j be a site of L within 1 of (jP, 0), and Λ₀ the group of vectors of L₀. By Lemma 4.3 (a) t_j can be chosen so that L₀ + (t_j, 0) = q_j + (0, δ) + r_j + Λ₀ with |r_j| ≤ ε. L is q_j + (Λ₀ turned by τ − τ₀). So each site p = q_j + (0, δ) + r_j + λ of the shifted lattice has a *partner* p′ = q_j + λ′ in L, λ′ the turned λ, and for sites p over I_j at depths from 0 to T + 10

 |p − p′ − (0, δ)| ≤ ε + |τ − τ₀|·|λ| ≤ 2ε.  (4.6)

(4.6) also holds if p lies over I_j at a depth ≥ 0 and p′, instead of p, has depth ≤ T + 3: put K = N + S + T + 20; then |λ| ≤ (N + S + 3) + (T + 4) + |λ − λ′| ≤ K − 13 + (ε/K)|λ|, so |λ| ≤ K. Let U_j consist of the points of X₀ + (t_j, 0) over I_j of depth ≤ T, and of those sites p of its lattice over I_j of depth > T whose partner has depth ≤ T + 3. Let X be the union of all U_j and of all sites of L of depth > T + 3.

*X is a wall with lattice L and skin depth T + 4.* All points have y ≤ 0. Points of one U_j are points of one 1-separated set. Points of different U_j have first coordinates at least 2 apart. Let q ∈ L have depth > T + 3 and let p ∈ U_j. If p has depth ≤ T, then |p − q| > 3. Otherwise d = p′ − q is a nonzero lattice vector of L with d_y > 0, because p′ is less deep than q. So |d + (0, δ)|² ≥ 1 + δ², |d + (0, δ)| ≥ 1 + δ²/3, and by (4.6) |p − q| ≥ 1 + δ²/3 − 2ε = 1.

*Its cost.* Take a path Π of X with depths in (T + 4, T + 6] over k blocks. Cut it near the ends of the stretches I_j; by the remark on joining and Lemma 4.1 (b) each cut costs C(T + 1). Over a gap between two stretches (length ≤ 2S + 4) c is at most the area plus (√3/4)(2S + 4), so ≤ C(T + 1)(S + 1). Over I_j replace, by Lemma 4.1 (b), the piece of Π by the path of the partners of the sites of a path of X₀ + (t_j, 0) over I_j with depths in (T + 5, T + 7], made of the two steps with first coordinate ≥ 1/2 used above, so that the partners form a path too. Partner paths have the same number of sites; the points of X above the partner path are, up to C(T + 1) near the two ends, as many as those of X₀ + (t_j, 0) above the original path; the areas differ by at most (δ + 6ε)N + C(T + 1), because the partner path is the original one lowered by δ, up to an error ≤ 2ε in any direction, and its steps have slopes ≤ √3. So over I_j c is at most c(X₀, Π₀) + (δ + 6ε)N + C(T + 1). In all, per block of length P ≥ N,

 c ≤ (w(τ₀) + 2η)N + ηN + C(T + 1)(S + 1) ≤ (w(τ₀) + (3 + C)η)·P.

So w(τ) ≤ w(τ₀) + (3 + C)η for all τ near τ₀. Hence {τ ∈ 𝒢 : w(τ) < c} is open in 𝒢 for every c, and w is measurable, as 𝒢 has a countable complement. ∎

*Self-check of 4.1.* Exists: "the lattice of a wall" by the definition of a wall; "the site z" and "the site q_j" because each point has a site within 1/√3; "S(ε, τ)" needs τ ∈ 𝒢 (at τ = 0 slides never change the depth, and the lemma says nothing there); "the path Π₀" by (4.3); "the partner" by the bijection λ ↦ λ′. Boundary cases: τ = 30°: the steps e(30°), e(−30°) are both allowed; a wall with points on y = 0 is allowed; N small never enters, all statements are for N → ∞; a wall that attains w isn't assumed to exist.

## 4.2 The wall lemma: walls at small angles to a lattice vector

If the wall makes a small angle x with a lattice vector v, the last lattice line in the direction v under the wall comes closer to the wall slowly, until the next line enters. On the long terrace between two such events one can lay a structure that is periodic in the direction v and gains some points per period. This subsection says exactly when that works and what it costs. The finite conditions (A1) to (A5) are checked by a program (Appendix A). The letters E, F_r, F₀, G, X, D, a, b are local to this subsection.

**Setting.** L₀ = {i(1, 0) + j(1/2, h) : i, j ∈ ℤ}; the site i(1, 0) + j(1/2, h) is written (i, j). Let v = (a, b) be a lattice vector with gcd(a, b) = 1, ℓ = |v|, t = v/ℓ, n = t^⊥. The *level* of the site (i, j) is the integer aj − bi, and its *height* ⟨·, n⟩ is σ times the level, σ = h/ℓ. The sites of one level form a *line*; along a line they are ℓ apart.

*The wall.* Fix X with 0 < X < 1/100 and let x be real with 0 < |x| ≤ X. Put n_x = n cos x + t sin x, t_x = t cos x − n sin x. For real γ let dep(p) = γ − ⟨p, n_x⟩ (the depth of p under the wall {⟨p, n_x⟩ = γ}) and u(p) = ⟨p, t_x⟩ (the place along the wall), and H = {dep > 0}. Turning n_x to (0, 1) brings the wall to y = 0. The number γ is the position of the lattice.

*A family for v* is the number X and finitely many *windows* i = 1, …, I. Window i consists of an integer k ≥ 1 (its period is the vector P = kv), finite point sets A ≠ ∅, E, F₁, …, F_R (R ≥ 1) and numbers lo < hi. For an integer q ≥ 0 and r ∈ {1, …, R} let

 run(q, r) = E ∪ (A ∪ (A + P) ∪ … ∪ (A + (q − 1)P)) ∪ (F_r + qP).

A site is *knocked out* by a point if its distance from the point is < 1. We ask for each window:

- **(A1)** the points listed in run(q, r) are different and at mutual distances ≥ 1, for all q ≥ 0 and all r;
- **(A2)** ⟨y, n⟩ ≤ lo for all points y of E, A, F₁, …, F_R;
- **(A3)** there are an integer G ≥ 1 and integers e_r such that for all q ≥ 0 and r the number of points of run(q, r) minus the number of sites of level ≤ 0 knocked out by them is qG + e_r;
- **(A4)** there are numbers w_r ≥ 0 and D ≥ 0 such that for all q ≥ 0 the points of run(q, r) have ⟨·, t⟩ in an interval of length w_r + qkℓ and ⟨·, n⟩ in an interval of length D;
- **(A5)** 0 ≤ lo < hi; hi of window i is ≤ lo of window i + 1; the last hi is ≤ σ − tan X; and (hi − lo)/tan X ≥ (w + kℓ + ℓ + 1 + DX)/cos X, where w = max_r w_r.

For a window put c′ = sup { GΛ/(kℓ) − max{qG + e_r : q ≥ 0, w_r + qkℓ ≤ Λ} : Λ ≥ w }, which is finite, and

 c_i = G(1 + DX)/(kℓ cos X) + G/k + c′ (all letters of window i).

**Lemma 4.5 (wall lemma).** Let a family for v satisfy (A1) to (A5) and put

 F₀ = √3/4 − Σ_i (G_i/k_i)(hi_i − lo_i), C₀ = ℓ·Σ_i c_i.

Let 0 < |x| ≤ X. Then for every position γ of L₀ there is a 1-separated set W ⊂ H that contains the same points as L₀ beyond some depth T₀, T₀ depending on the family only, such that on every stretch of the wall of length M

 #(W ∖ L₀) − #((L₀ ∩ H) ∖ W) ≥ (M/h)·(√3/4 − F₀ − C₀ sin|x|) − C″,  (4.7)

C″ depending on x and the family only. So if the wall runs along no lattice vector, W is a wall of cost ≤ F₀ + C₀ sin|x|.

*Proof.* The last sentence follows from (4.7) and (4.5): cost(W) ≤ √3/4 − (√3/4 − F₀ − C₀ sin|x|).

*Terraces.* For a line λ let d_λ(u) be the depth of the point of the straight line through λ whose place is u. Going along t by α changes u by α cos x and the depth by −α sin x, so d_λ is an affine function of u with slope −tan x. For the line m levels below λ the function is d_λ + mσ/cos x. For a window (we leave out its index) and a line λ let

 J = {u : lo < d_λ(u) ≤ hi}, an interval of length |J| = (hi − lo)/tan|x|.

These intervals, for all pairs of a window and a line, are pairwise disjoint: for one line because the windows are ordered; for two lines because at any u the two depths differ by at least σ/cos x ≥ σ, while both would lie in (0, σ).

*The runs.* For each pair (window, line λ) we choose a site p on λ, q ≥ 0 and r such that

 (4.8) u(z) ∈ J, at distance ≥ 1/2 from both ends of J, for every point z of p + run(q, r),

and among the pairs q, r with w_r + qkℓ ≤ Λ (Λ as under *Room* below, where it is shown that each such pair has a site p) one with the largest qG + e_r. Let Q be the union of all these p + run(q, r), and W = Q ∪ {z ∈ L₀ ∩ H : z isn't knocked out by a point of Q}.

*W lies in H.* Let z = p + y, y ∈ run(q, r), η = ⟨y, n⟩. Going from z along −n_x by η/cos x leads to the line λ at the same place u, so

 (4.9) dep(z) = d_λ(u(z)) − η/cos x.

By (4.8) d_λ(u(z)) ≥ lo + (1/2)tan|x|, and η ≤ lo by (A2). If η ≤ 0, dep(z) ≥ (1/2)tan|x| > 0. If η > 0, then η ≤ lo < σ ≤ h < 1, and dep(z) ≥ (1/2)tan|x| − (1/cos x − 1) ≥ |x|/2 − x² > 0.

*Distances.* Two sites: ≥ 1. A point of Q and a site of W: ≥ 1 by the choice of W. Two points of one run: (A1). Two points of different runs lie over disjoint intervals J, each at distance ≥ 1/2 from their ends, so their places differ by ≥ 1.

*Depth.* By (4.9) the points of Q have depth at most hi + |η₀|/cos X, where η₀ is the least height of a point of the family if that is negative, otherwise 0; a site knocked out is less than 1 deeper. So T₀ = max hi + 2|η₀| + 1 will do.

*The gain of one run.* Let the site p + e, of level m ≥ 1 seen from p, be knocked out by a point z of p + run(q, r). Its place is within 1 of u(z), so it lies in J or less than 1/2 outside, and d_λ there is ≤ hi + (1/2)tan|x| < σ by (A5). Its depth is that minus mσ/cos x, which is < σ − σ/cos x ≤ 0. So p + e isn't in H. Hence every site of L₀ ∩ H that the run knocks out has level ≤ 0 seen from p, and by (A3) the run adds at least qG + e_r points more than it takes away. Sites knocked out by two runs are counted twice, which is on the safe side. (A point of Q that is itself a site counts +1 and −1.)

*Room.* By (A4) the places of the points of p + run(q, r) lie in an interval of length ≤ (w_r + qkℓ)cos x + D sin|x|. The places of the sites p of λ are ℓ cos x apart. So a p with (4.8) exists as soon as (w_r + qkℓ)cos x + D sin|x| + ℓ cos x ≤ |J| − 1, that is

 w_r + qkℓ ≤ Λ, Λ = (|J| − 1 − D sin|x|)/cos x − ℓ.

By (A5) Λ ≥ w + kℓ (the function (hi − lo)/tan|x| decreases in |x|). So the choice of a run is possible, and by the definition of c′ the best one gains at least GΛ/(kℓ) − c′. As |J|/cos x = (hi − lo)/sin|x|, this is

 ≥ (G/(kℓ))·(hi − lo)/sin|x| − c_i.

*The sum.* At a fixed depth the lines cross at places that are (σ/cos x)/tan|x| = σ/sin|x| apart. So each window has one interval J per length σ/sin|x| of the wall. The gain on a stretch of length M is therefore, up to the cut runs and the missing runs at its two ends, at least

 M·(sin|x|/σ)·Σ_i [ (G_i/(k_iℓ))(hi_i − lo_i)/sin|x| − c_i ] = (M/h)·[ Σ_i (G_i/k_i)(hi_i − lo_i) − ℓ sin|x| Σ_i c_i ],

because σℓ = h and h/σ = ℓ. This is (4.7). ∎

*Remarks.* 1. (4.7) holds at every position of the lattice and has no mean over positions in it. 2. At x = 0 the lemma says nothing, and C″ grows like 1/|x|. 3. A lattice alone gives nothing, as it must: take for A one site of level 1 pushed down onto the wall; (A2) refuses it, and a site of level 0 gives G = 0.

*Self-check.* Exists: "a site p with (4.8)" from the length of J, which (A5) bounds below, for every pair (window, line); "the largest qG + e_r" among finitely many. "sup" in c′: when Λ grows by kℓ both terms grow by G, so one period of Λ decides. Boundary cases: lo = 0: then all heights are ≤ 0 and dep(z) ≥ (1/2)tan|x|; x < 0: only the slope of d_λ changes sign, and nothing in the proof asks which end of J is the deeper one; a site with dep = 0 is in neither H nor W; a point at distance exactly 1 from a site doesn't knock it out.

## 4.3 A wall close to 30°, by hand

◇ **Lemma 4.6.** If 0 < |x| ≤ .0375° and the tilt 30° + x is in 𝒢, then w(30° + x) ≤ .3870.

*Proof.* Let L be a lattice at tilt 30° + x. It has a lattice vector v, |v| = √3, at the angle |x| to the wall. The lines of sites in the direction v are 1/2 apart, and on each of them the sites are √3 apart. For a place u on the wall let g(u) be the depth of the highest of these lines under the wall. Along the wall g is linear with slope ± tan|x| between 0 and 1/(2cos x), and then it jumps. One period of g is a *terrace*; its length is 1/(2 sin|x|).

Let V be the part of a terrace with g ≥ h − 1/2 (= .3660…). It is an interval of length

 |V| = (1/(2cos x) − h + 1/2)/tan|x| ≥ (1 − h)/tan|x| > 200.

For each terrace remove from L ∩ {y < 0} all sites of depth < h + 1 whose place is in V or less than 1/2 outside V. Put in two rows of points, at the depths 0 and h, in each row consecutive points 1 apart, all places in V and at distance ≥ 1/2 from its ends; the first row begins at the left end of the interval that is left, the second is shifted against it by 1/2, and both have as many points as fit. Let W be the set so obtained.

*W is a wall.* Row points of the same V belong to one unit lattice. Row points of different V have places at least 1 apart. Let p be a row point and q a site that was kept. If q has depth ≥ h + 1, then the depths differ by ≥ 1. Otherwise the place of q is at least 1/2 outside V and that of p at least 1/2 inside. So |p − q| ≥ 1.

*The count per terrace.* Over V the lines have the depths g, g + g₀, g + 2g₀, … with g₀ = 1/(2cos x) ≥ 1/2; the fourth has depth ≥ h + 1. So at most three lines lose sites over V, each at most |V|/(√3 cos x) + 1. In the two strips of width 1/2 beside V at most four lines have depth < h + 1, and each loses at most one site in each strip, together at most 8. The rows have at least f and f − 1/2 points, f = |V| − 1. So

 gain ≥ 2|V| − 5/2 − 3|V|/(√3 cos x) − 3 − 8 = (2 − √3/cos x)|V| − 27/2.

Divide by the length 1/(2 sin|x|) of the terrace. By |V| ≥ (1 − h)/tan|x|, 2(1 − h) = 2 − √3 and (4.5),

 cost(W) ≤ √3/4 − h·[(2 − √3)(2cos x − √3) − 27 sin|x|].

With |x| ≤ .0375° < .000655 we have 2cos x ≥ 2 − 10⁻⁶ and 27h·sin|x| ≤ .01532, so cost(W) ≤ √3/4 − h(2 − √3)² + .01533 ≤ .37084 + .01533 < .3870. ∎

*Self-check.* Exists: "the lattice vector v": the direction 30° to a row is that of a lattice vector of length √3; "V": the values of g fill [0, 1/(2cos x)) and h − 1/2 < 1/2. Boundary cases: x of either sign; a terrace that ends where V ends: the strip beside V then lies in the next terrace, where the highest line has depth near 0 and again at most four lines have depth < h + 1.

## 4.4 Walls from a list of local changes

At most tilts a wall is improved by changing the bare lattice at many separate places in one of a few ways: near a site whose depth lies in a certain window one takes out some sites and puts in more points. This subsection says when that is allowed and what it gains; the lists themselves are data, checked by programs (Appendix A).

**Setting.** L₀ and the notation (i, j) for its sites are as in 4.2. For an angle φ let n(φ) = (sin φ, cos φ). A *template* is a pair T = (Z, A) of a finite set Z of sites (to be taken out) and a finite set A of points of the plane (to be put in); its *gain* is g(T) = |A| − |Z|. Put

- E(T) = the set of all sites that aren't in Z and have distance < 1 from a point of A;
- K(T₁, T₂) = the set of all sites c with |a₁ − a₂ − c| < 1 for some a₁ ∈ A₁, a₂ ∈ A₂.

A *window* is a triple (T, lo, hi). A *cell* is a closed interval Φ ⊂ [0°, 30°] of angles. A *list for the cell Φ* is a finite sequence of windows with

- **(T)** two different points of A have distance ≥ 1, and g(T) ≥ 1, for each template T of the list;
- **(W1)** for every window (T, lo, hi) of the list and every φ ∈ Φ: 0 ≤ lo < hi, ⟨a, n(φ)⟩ ≤ lo for all a ∈ A, and ⟨e, n(φ)⟩ ≥ hi for all e ∈ E(T);
- **(W2)** for every ordered pair of windows w₁ = (T₁, lo₁, hi₁), w₂ = (T₂, lo₂, hi₂) of the list, the same window twice allowed, and every c ∈ K(T₁, T₂), c ≠ 0 if w₁ and w₂ are the same entry of the list: either hi₁ − ⟨c, n(φ)⟩ ≤ lo₂ for all φ ∈ Φ, or lo₁ − ⟨c, n(φ)⟩ ≥ hi₂ for all φ ∈ Φ.

**Lemma 4.7.** Let the cell Φ have a list with (T), (W1), (W2). Then for every tilt τ ∈ 𝒢 with |τ| ∈ Φ

 w(τ) ≤ √3/4 − Σ g(T)(hi − lo), the sum over the windows of the list.

*Proof.* Let φ = |τ| and, after a turn of the plane, let the lattice be L = L₀ + u and the kept half plane {p : D(p) ≥ 0}, D(p) = γ − ⟨p, n(φ)⟩ the depth. The wall has the direction (cos φ, −sin φ), so it makes the angle φ with the row (1, 0) of L; as w(−τ) = w(τ), the sign of τ doesn't matter. Let B = {p ∈ L : D(p) > 0}. A *placement* is a pair of a window (T, lo, hi) of the list and a site p ∈ L with

 lo < D(p) ≤ hi.

Let X be B without all points of p + Z, together with all points of p + A, over all placements.

*X lies in the half plane.* D(p + a) = D(p) − ⟨a, n(φ)⟩ > lo − lo = 0 for a ∈ A by (W1).

*A new point and a kept site.* Let q ∈ B have distance < 1 from p + a, a ∈ A. Then e = q − p is a site with |e − a| < 1. If e ∈ Z, q is taken out. Otherwise e ∈ E(T), so D(q) = D(p) − ⟨e, n(φ)⟩ ≤ hi − hi = 0, against q ∈ B.

*Two new points of one placement* have distance ≥ 1 by (T).

*Two new points of different placements* (w₁, p₁), (w₂, p₂): let them be p₁ + a₁ and p₂ + a₂ and let their distance be < 1. Then c = p₂ − p₁ is in K(T₁, T₂), and c ≠ 0 if w₁, w₂ are the same entry. We have D(p₂) = D(p₁) − ⟨c, n(φ)⟩. In the first case of (W2) D(p₂) ≤ hi₁ − ⟨c, n(φ)⟩ ≤ lo₂, in the second D(p₂) > lo₁ − ⟨c, n(φ)⟩ ≥ hi₂. Both contradict lo₂ < D(p₂) ≤ hi₂.

So X is 1-separated, new points of different placements are different, and X equals L beyond depth max hi + max|z| + 1 (z over the points of the sets Z, the maximum being 0 if they are all empty). For a site taken out this is clear. For a new point p + a take a site e with |a − e| ≤ 1/√3. If e ∈ Z, the depth of p + a is ≤ D(p) + |e| + 1/√3 ≤ hi + max|z| + 1/√3. If not, e ∈ E(T), so D(p + e) = D(p) − ⟨e, n(φ)⟩ ≤ hi − hi = 0 by (W1), and p + a has depth ≤ 1/√3. So X is a wall at a tilt ± φ.

*The count.* The new points number Σ|A| over all placements, the sites taken out at most Σ|Z|. A new point may coincide with a site; that site is then at distance 0 < 1, so it has been taken out, and in (4.5) both numbers are too large by one. By Lemma 4.3 (c) a window has (hi − lo)N/h + o(N) placements over a stretch of length N, at every position of the lattice, because τ ∈ 𝒢. So #(X ∖ L) − #(B ∖ X) ≥ (N/h)Σ g(T)(hi − lo) − o(N), and (4.5) gives the cost. ∎

No mean over the positions of the lattice is taken: at a tilt in 𝒢 every position has the same frequencies. The tilts outside 𝒢 are a null set, and nothing is claimed there.

*Self-check.* Exists: "the placements" may be none in a stretch; Lemma 4.3 (c) counts them. Boundary cases: a site with D(p) = lo isn't an anchor, one with D(p) = hi is; then e ∈ E(T) may have depth exactly 0 and isn't in B; two windows of one template on touching intervals (hi₁ = lo₂): c = 0 is allowed by the first case of (W2); an empty list gives w ≤ √3/4, the bare lattice.

## 4.5 The bound f° for w, and its numbers

Cut [0°, 30°] into the 4800 *unit cells* [m, m + 1]·(π/28800), m = 0, …, 4799, of width .00625°. The data are two files, described in Appendix A:

- the *list file*: 568 cells, no two with a common inner point, each a union of 1, 2, 4, …, 64 neighbouring unit cells, with a list for each of them; together 1390 windows. It leaves out 88 unit cells;
- the *family file*: one family for each of the seven vectors v = (1,0), (4,1), (3,1), (5,2), (2,1), (3,2), (4,3) of L₀, together 21 windows.

◇ **Lemma 4.8 (computer-assisted).** (a) The lists satisfy (T), (W1), (W2) of 4.4. (b) The families satisfy (A1) to (A5) of 4.2 with these constants (X is exact, F₀ and C₀ are rounded up):

| v | its angle to the row (1,0) | X | F₀ | C₀ |
|---|---|---|---|---|
| (1,0) | 0° | .001800 | .359776 | 6.9990 |
| (4,1) | 10.8934° | .000230 | .351401 | 34.3601 |
| (3,1) | 13.8979° | .000740 | .367174 | 18.6107 |
| (5,2) | 16.1021° | .000200 | .362901 | 24.8581 |
| (2,1) | 19.1066° | .001760 | .370440 | 12.6553 |
| (3,2) | 23.4132° | .000460 | .368316 | 33.1403 |
| (4,3) | 25.2850° | .000400 | .378326 | 26.6976 |

(c) For a unit cell m let f°(m) be the least of the following numbers: √3/4 − Σg(T)(hi − lo) over the list of the cell that contains m, or √3/4 if there is none; F₀ + C₀x for each family for which the greatest distance x of a point of the unit cell from the angle of v is ≤ X; .3870 if m ≥ 4794. Then, with F := .3540,

 f° ≤ F₁ := .393059 on every cell, the mean of f° is ≤ .36546,
 the mean of (f° − F)⁺ is ≤ η := .01272, the mean of (f° − .3750)⁺ is ≤ η₂ := .00211.  (4.10)

How each item is checked, exactly and in integers, is said in Appendix A.

Read f° as a function on ℝ/(60°)ℤ by f°(τ) = f°(m) for |τ| in the unit cell m, −30° ≤ τ ≤ 30° (at common ends of cells either value may be taken).

**Theorem 4.9.** w(τ) ≤ f°(τ) for every tilt τ ∈ 𝒢, so for almost every tilt. In particular w ≤ F₁ at almost every tilt.

*Proof.* By Lemma 4.8 the lists satisfy (T), (W1), (W2) and the families (A1) to (A5), as Lemmas 4.7 and 4.5 ask. Let |τ| be in the unit cell m; by w(−τ) = w(τ) let τ > 0 (0 ∉ 𝒢). If f°(m) comes from a list, use Lemma 4.7. If it comes from a family, let x := (the angle of v) − τ. x ≠ 0, because at x = 0 the wall runs along v; and |x| ≤ X. The wall at the tilt x from v has the direction t_x, at the angle (the angle of v) − x = τ to the row (1, 0). So it is a wall at tilt τ or −τ, and w(−τ) = w(τ). Lemma 4.5 gives w(τ) ≤ F₀ + C₀ sin|x| ≤ F₀ + C₀|x|. If it is .3870, use Lemma 4.6: the last six unit cells are [29.9625°, 30°], and 30° ∉ 𝒢. If it is √3/4, use Lemma 4.2. ∎

## 4.6 What the count takes from this section

*Constants.* c₀ = b = .2044, F = .3540, F₁ = .393059, η = .01272, η₂ = .00211. For the count, w is replaced by Â := max(c₀, min(w, F)). It is measurable by Lemma 4.4, c₀ ≤ Â ≤ F, and by Theorem 4.9, as c₀ < F,

 (4.11) w − Â ≤ (w − F)⁺ ≤ (f° − F)⁺ at almost every tilt.

◇ **Lemma 4.10 (the constant κ).** Let P = π/3, c₀ ≤ F, and let Â be any measurable function on ℝ/Pℤ with c₀ ≤ Â ≤ F almost everywhere, M its mean. For every arc W of ℝ/Pℤ

 ∫_W (M − Â) ≤ (π/12)(F − c₀),

so √((F − c₀)² + ω²) ≤ κ := 1.0338(F − c₀), ω the supremum of the left side over all arcs. For F = .3540: κ ≤ .154657 and b − κ ≥ q := .04974.

*Proof.* Let W have length s and complement W^c. PM = ∫_W Â + ∫_{W^c} Â, so

 ∫_W (M − Â) = (s/P)∫_{W^c} Â − (1 − s/P)∫_W Â ≤ (s/P)∫_{W^c} (g − c₀),  (4.12)

where g is any function with Â ≤ g: we have used Â ≤ g on W^c and Â ≥ c₀ on W, and (1 − s/P)s = (s/P)|W^c|. With g = F the right side is s(1 − s/P)(F − c₀) ≤ (P/4)(F − c₀). (An interval of ℝ longer than P may be shortened by whole periods, over which M − Â has the integral 0.) And 1 + (π/12)² < 1.0338². ∎

So κ uses of Â only that it lies between c₀ and F; neither a certificate nor the exact w enters. (With g = max(c₀, min(f°, F)) in (4.12) a program finds the slightly better κ ≤ .154466 for the 4800 finest lists. It isn't needed.)

◇ **Lemma 4.11 (the end of the count).** Let λ ≥ 0 be a number with

 (4.13) qλ ≤ 2πη,

and suppose that, if λ < 1.6871, there are a direction θ and a measurable set S of the circle ℝ/2πℤ with

 (4.14) |S| ≤ λ/√(1 − λ²/4) and qλ ≤ ∫_S (f° − F)⁺(α − θ + π/2) dα.

Then λ = 0.

*Proof.* By (4.13) λ ≤ 2π·.01272/.04974 < 1.607 < 1.6871, so (4.14) holds. Let λ > 0 and m(λ) = λ/√(1 − λ²/4), a convex function on [0, 2).

If λ ≤ 1: f° ≤ F₁ gives qλ ≤ (F₁ − F)m(λ), so √(1 − λ²/4) ≤ .039059/.04974 < .786. But √(1 − λ²/4) ≥ √(3/4) > .866.

If 1 ≤ λ ≤ 1.607: (f° − F)⁺ ≤ (.3750 − F) + (f° − .3750)⁺, and α ↦ α − θ + π/2 runs six times through ℝ/(60°)ℤ. So

 qλ ≤ .0210·m(λ) + 2πη₂, 2πη₂ ≤ .01326.

The function qλ − .0210·m(λ) − .01326 is concave. At λ = 1 it is ≥ .04974 − .02425 − .01326 > .012, at λ = 1.607 it is ≥ .07993 − .05671 − .01326 > .009. So it is positive between them, a contradiction. ∎

*Where the two hypotheses come from.* (4.13) is the count for the whole circle: bλ ≤ 2πη + κλ, by (7.1), (7.5), (4.10), (4.11), the comparison with one lattice under the whole rim (7.3), and Lemma 8.2 with the κ of Lemma 4.10. The number 1.6871 is a lower bound for π/√(1 + π²/4): below it some class of lattices has trace on more than half of the rim, θ is its direction, and S the rest of the rim. In (4.14) the bound of |S| is Lemma 8.3, and the second half is the comparison that keeps this class in place.

*Remark (finer lists).* The lists come from a finer file with a list for each of 4796 unit cells, 14182 windows in all. With it, the seven families and Lemma 4.6, the mean of (f° − F)⁺ is ≤ .0085273 and the mean of f° is ≤ .355125. Then λ ≤ 1.0772 by (4.13), and as (F₁ − F)/q < .7853 the first case of the proof excludes all λ ≤ 1.238; the second case isn't needed. (The first case asks for f° ≤ F₁: take in each cell the smaller of this f° and the one above; no mean grows.)

*Self-check of 4.4 to 4.6.* Exists: "the list of the cell that contains m": the cells of the file are disjoint, and unit cells without one have the value √3/4 there; every unit cell without a list, and every one whose list costs more than F₁, is covered by a family or by Lemma 4.6 (this is what "f° ≤ F₁ on every cell" checks). "The direction θ" is a hypothesis of Lemma 4.11. Boundary cases: λ = 1 is in both cases; λ = 0 is the conclusion; |S| may be 0 only for λ = 0, by (4.14). *Direction of the inequalities:* walls enter only as upper bounds of w, and only through (f° − F)⁺.

*Credit (for Appendix B).* The method of 4.4 (templates placed in windows of depth, conditions (T), (W1), (W2)) is that of the outside logs E-74 and E-77 on point sets of given diameter, where it bounds the number of points from below; the lists used here were found by our own search in the same format. Textbook results used: Oler's inequality (statement in the proof of Lemma 4.2), Weyl's theorem on uniform distribution for linear flows on a torus (statement in the proof of Lemma 4.3), closed connected subgroups of the torus.

# 5. The exchange: one class kept in place, flat walls elsewhere

Source: `RELAYR:UP` and `GLUE:INPLACE` with the repairs of the reviews sk279, sk283 and sk286 (`UPPER_SHORT.md`). New here: both are one theorem, and the count of the new set is made by the angles of the deep triangles, so no closed path is needed.

A_n, R_n, μ, a, the classes E, K_E, θ_E^n → θ_E, τ_E are as in Section 2.5, w as in Section 4.

> ◇ **Theorem 5.1.** Let E be a class and K ⊂ K_E a measurable set of angles α. Then
>  μ(closed disk) ≤ ∫_K a(α)dα + ∫_{[0, 2π) ∖ K} w(τ_E(α))dα.

> **Corollary 5.2** (K = ∅). μ(closed disk) ≤ 2π·w̄, w̄ := the mean of w over Θ.

*Proof of the corollary.* α ↦ τ_E(α) = α + 90° − θ_E runs six times through Θ at unit speed. ∎

*Idea.* Fill the hull with one exact lattice L₀ of the direction of E. Where the rim lies in K keep the hoop's own rim layer, each piece moved rigidly so that its bottom fits L₀. Elsewhere lay good flat walls over L₀ along chords of bounded length. No inner boundary is left.

## 5.1 A wall over a lattice of nearly its tilt

> ◇ **Lemma 5.3.** Let 0 < ε ≤ 2^{−10}, δ := 4√ε ≤ 1/8. Let τ₀ ∈ 𝒢 and let W be a wall at tilt τ₀ with lattice L and skin depth T. There is S = S(W, ε) such that for every N ≥ T + 10 the following holds. Let H be a closed half plane with outer unit normal n, m a point of ∂H, L₀ a unit lattice whose tilt to ∂H differs from τ₀ by ≤ ε/N. Lay W in H by an orientation-preserving isometry that maps the line y = 0 to ∂H. It can be slid along ∂H by some s ∈ [0, S] such that for the slid copies W′, L′ there is an isometry g of L₀ onto L′ with
>  |g(x) − x − δn| ≤ 3ε for all x ∈ L₀ within 1.9N of m.  (5.1)
> Let X′ consist of the points of W′ except the g(x) with depth(x) ≥ T + 1, and of the sites x ∈ L₀ with depth(x) ≥ T + 1. Two different points of X′, one of them within 1.5N of m, are at distance ≥ 1.

*Proof.* By Lemma 4.3 (a) there is S such that slides in [0, S] bring L within ε of any position. Let x₀ be a site of L₀ nearest to m; slide until a site y₀ of L′ is within ε of x₀ + δn. Let g be the turn by the difference of the tilts, combined with x₀ ↦ y₀. Then |g(x) − x − δn| ≤ ε + (ε/N)|x − x₀| ≤ ε + (ε/N)(1.9N + .6) ≤ 3ε.
Let p ∈ X′ come from W′ and x ∈ X′ from L₀, and suppose |p − x| < 1. Then (5.1) holds at x, and at x′ if p = g(x′). The depth of g(x) is ≥ T + 1 − δ − 3ε > T, so g(x) ∈ W′, and g(x) ≠ p by the choice of X′. So v := p − g(x) has |v| ≥ 1. If p ∉ L′, its depth is ≤ T, so v·n > 0. If p = g(x′), then depth(x′) < T + 1 ≤ depth(x), and v·n ≥ −6ε by (5.1). Now p − x = v + δn + e, |e| ≤ 3ε. If |v| ≥ 2, |p − x| ≥ 2 − δ − 3ε > 1. If |v| < 2,
 |p − x|² ≥ 1 + δ² − 12δε − 6ε(2 + δ) = 1 + 4ε − 18δε > 1,
as δ² = 16ε. Two points of W′, and two sites of L₀, are ≥ 1 apart anyway. ∎

*Orientation.* Section 4 measures the tilt of a wall as the angle of a row against the direction d of the wall with d^⊥ the outer normal. At a rim point with outer normal e(α), d = e(α − 90°), so the tilt there is θ − (α − 90°) ≡ −τ_E(α) mod 60° for a lattice of direction θ = θ_E. As w(−τ) = w(τ) (Lemma 4.2), and the mirror image of a wall for τ is one for −τ, the sign never matters, and we speak of the tilt τ_E.

## 5.2 The constants, in this order

Fix ε ≤ 2^{−10}, δ = 4√ε, and h_c := the largest 1/j ≤ ε, j an integer.

**(1) The walls.** For each τ ∈ 𝒢 choose a wall W(τ) at tilt τ with cost(W(τ)) ≤ w(τ) + ε, T(τ) its skin depth, S(τ) from Lemma 5.3, and **N(τ)**, an integer
 N(τ) ≥ (T(τ) + 10)(S(τ) + 1)/ε
such that W(τ) has a stretch of length N(τ) + S(τ) + 2 (up to 1) that costs ≤ (w(τ) + 3ε)N(τ). It exists by (4.3): there are arbitrarily long stretches of cost ≤ (w(τ) + 2ε)·length, and for a long one S(τ) + 3 is a small part of the length. *N(τ) is chosen from the wall for τ alone.*

**(2) The intervals.** Almost every τ ∈ Θ is in 𝒢 and a Lebesgue point of w (bounded and measurable by Lemmas 4.2, 4.4). By Vitali's theorem there are finitely many disjoint closed intervals I_1, …, I_q ⊂ Θ, I_i with centre τ_i ∈ 𝒢, |I_i| ≤ ε/N(τ_i), ∫_{I_i}|w − w(τ_i)| ≤ ε|I_i|, which cover Θ up to measure ε. Write W_i, T_i, S_i, N_i; T\* := max T_i, S\* := max S_i, N\* := max N_i.

**(3) The windows.** Let x = e(α), α ∈ K. For almost every such α the following hold:
 (i) α is a point of density of K, a Lebesgue point of a·1_K, and μ(B̄(x, r))/(2r) → a(α) < ∞ (r → 0);
 (ii) Lemma 2.3 holds at x with the class E, for this h_c;
 (iii) the direction t := e(α − 90°) of the rim at x is no direction of a lattice vector for a unit lattice of direction θ_E.
By (iii) and Lemma 4.3 (a), (b), used with ε/2 for ε (the proof of (b) doesn't use that the second tilt is in 𝒢, so it serves every lattice of nearly the tilt) there is S = S(x) such that for every unit lattice whose direction is within η(x) > 0 of θ_E the slides st, 0 ≤ s ≤ S, bring it within ε of any position. For small ρ and n ≥ n(x, ρ) we have, with L = L_{x,ρ}^n:
 (iv) σ(ρ) ≤ min(εh_c, σ_\*), σ_\* from Lemma 3.9, and 2ρ·(K(x, ρ) + 1) ≤ ε (Lemma 2.3: ρK(x, ρ) → 0); ρ ≤ h_c, ρ(S(x) + 1) ≤ ε, d(θ_E, dir L) ≤ η(x);
 (v) μ(B̄(x, (½ + 6h_c)ρ)) ≤ (a(α) + ε)(1 + 12h_c)ρ and (a(α) − ε)ρ ≤ ∫_{K ∩ Q}a, |Q ∖ K| ≤ ερ, Q := [α − ρ/2, α + ρ/2].
By Vitali there are finitely many such points x_l = e(α_l) and numbers ρ_l with disjoint intervals Q_l and |K ∖ ∪Q_l| ≤ ε. We write t_l, n_l = e(α_l), S_l, L_l = L_{x_l,ρ_l}^n.
(If K has measure 0 there are no windows.)

**(4)** Now n → ∞. O_ε(1), o_ε(R) may depend on everything chosen in (1) to (3). The number of windows, T\*, S\*, N\* occur only in such terms. *The index n is left out from here on.*

**L₀** := a unit lattice of direction θ_E^n, any position. **s := D^{−3/2}; F′ := F shrunk by the factor 1/(1 + s) about the centre 0.** So area(F) − area(F′) ≤ 2s·area(F) = O(√D), and a point of F at distance ≥ D^{−1/2} from ∂F lies in F′ (the shrinking moves each side line by ≤ (D/2 + .82√D)s < D^{−1/2}, C5 (a)).

## 5.3 The kept windows

Fix l and leave it out. ℓ := ρR. *The column* col(Q) := {z : the direction of z is in Q}. N_Q := the number of the sides of F whose midpoint lies in col(Q); they are the *sides over Q*. The rim over Q has distance ≤ ℓρ/4 + o(R) from the tangent line at Rx.
Apply Lemma 3.9 to A with the normal n, z₀ on the ray of x, L = L_l, to the collar at depths between h_cℓ and 2h_cℓ below Rx, over a length ℓ′ = ℓ(1 + O(h_c)) that contains the column there. (The collar S(x, ρ) of Section 2.4 contains this set.) As m ≤ σ(ρ)ℓ² ≤ εh_cℓ², err ≤ Cεℓ + 1. We get a level c and the path Π = Π(L_l, c). Let

 V⁺ := the points p of A in col(Q) with ⟨p, n⟩ > c + 3, or with |⟨p, n⟩ − c| ≤ 3 and a partner of level > c,

U := the part of F ∩ col(Q) above Π, b := the number of sites of Π in col(Q). **All points of A above the line are kept, whatever they are; only within 3 of the line do the partners decide.**

> ◇ **Lemma 5.4.** |U| − h|V⁺| + (h/2)(N_Q − b) ≤ Σ ex(T) + C(√ε ℓ + 1), the sum over the triangles T of A with centroid in col(Q) at level > c − 3.

*Proof.* Let 𝒯 be the set of the triangles with a corner in V⁺ and centroid in col(Q), G their union. The number of triangles is (1/π) times the sum of all their angles. A point of V⁺ that is no vertex of F counts ≤ 2π, a vertex of F ≤ π, and the points outside V⁺ count ≤ πb + C(εℓ + h_cℓ + 1) by Lemma 3.9 (c), whose b counts the sites in a rectangular column and differs from the b here by ≤ C(h_cℓ + 1); the term h_cℓ is also for the points within 3 of the two end radii between the rim and the line (the length of these is ≤ 3h_cℓ each, as ρ ≤ h_c). There are N_Q + O(1) vertices of F in V⁺. So |𝒯| ≤ 2(|V⁺| − N_Q) + N_Q + b + C(εℓ + h_cℓ + 1). By Lemma 3.9 (d), |G| ≥ |U| − C(εℓ + h_cℓ + 1), since the triangles of A cover F. So
 Σ_{T∈𝒯}ex(T) = |G| − (h/2)|𝒯| ≥ |U| − h|V⁺| + (h/2)(N_Q − b) − C(εℓ + h_cℓ + 1).
All ex(T) are ≥ 0 (C3), and h_c ≤ ε ≤ √ε. ∎

**The move.** Let y₀ be a site of L₀ nearest to the point of the ray of x at level c. By (3) there is s′ ∈ [0, S] such that a site of L_l + v, **v := s′t − δn**, is within ε of y₀ + δn. By Lemma 2.3 (ii) the directions of L₀ and L_l differ by ≤ (K(x, ρ) + 1)/R for large n. So, turning about that site, there is an isometry g of L₀ onto L_l + v with

 |g(y) − y − δn| ≤ ε + 2ℓ(K(x, ρ) + 1)/R ≤ 2ε for all y ∈ L₀ within 2ℓ of y₀.  (5.2)

Put **V := V⁺ + v** and call a site y ∈ L₀ *low* if ⟨g(y) − v, n⟩ ≤ c. *(The mismatch is turn times length of the cut, ≤ ρ(K + 1). Nothing above the cut is compared with L₀.)*

> ◇ **Lemma 5.5.** (a) V ⊂ F, at distance ≥ δ/4 from ∂F, so V ⊂ F′ for large n. V lies in the moved column 𝓦 := col(Q) + v.
> (b) Every point of V has distance ≥ 1 from every low site within 1.5ℓ of y₀.

*Proof.* (a) Let ν be the outer normal of a side of F at angle ψ from n. For large n: if |ψ| ≤ 2ρ, then for p ∈ F, ⟨p + v, ν⟩ ≤ h_F(ν) + S sin 2ρ − δcos 2ρ ≤ h_F(ν) + 2ρS − δ/2 ≤ h_F(ν) − δ/4, h_F the support function, as 2ρS ≤ 2ε ≤ δ/4. If |ψ| > 2ρ: for p ∈ V⁺ the direction of p is within ρ/2 of that of n and |p| ≤ R(1 + o(1)), so ⟨p, ν⟩ ≤ R(cos(3ρ/2) + o(1)) (if p·ν > 0), while h_F(ν) ≥ R(1 − o(1)); the difference is ≥ cρ²R, more than |v| + 1.
(b) Let p ∈ V⁺, y low, and suppose |p + v − y| < 1. By (5.2) the level of y is ≤ c + ⟨v, n⟩ − δ + 2ε. If ⟨p, n⟩ > c + 3, then ⟨p + v − y, n⟩ > 3. Else p has a partner a′, ⟨a′, n⟩ > c, |p − a′| ≤ σ ≤ ε. Put a := g(y) − v ∈ L_l, ⟨a, n⟩ ≤ c. So u := a′ − a ≠ 0, |u| ≥ 1, u·n > 0, and p + v − y = (p − a′) + u + (g(y) − y) = u + δn + e, |e| ≤ 3ε. If |u| ≥ 2 the length is ≥ 2 − δ − 3ε > 1. Else |u + δn| ≥ √(1 + δ²) = √(1 + 16ε) ≥ 1 + 7ε, and the length is ≥ 1 + 4ε. ∎

## 5.4 The new set

*Arcs and chords.* A side of F′ is *free* if it doesn't lie over ∪Q_l. Next to each window Q_l the first ⌈S_l⌉ + 10 free sides on either side are called bare. The directions of the free sides of one gap between windows are monotone in the cyclic order; so those whose tilt to L₀ lies in I_i form boundedly many runs; in all there are O_ε(1) runs. Cut each run (without the bare sides just named) from its beginning into *good arcs of type i* of exactly N_i consecutive sides; what is left over at its end, < N_i sides, and every other free side is *bare*. The chord of a good arc joins its ends. P := F′ with the pieces beyond the chords of the good arcs cut off. A bare side is a chord by itself, of depth T_c := 0; a good chord c of type i has T_c := T_i.

*Cells.* By C6 (c) the turn of F at a vertex is O(D^{−1/2}), so P has at the ends of its chords only turns ≤ C·N\*D^{−1/2} → 0. So down to the depth B₀ := T\* + 20 the bisectors at the ends of the chords don't meet, and they cut the collar along the chords into *cells*, one for each chord, of width ≥ 1 − o_ε(1) at every depth, so ≥ .98 (the last cell at a window, see below, may have width about ½; it is bare, ≥ 9 bare sides away from every good cell, and never the cell between two points in Lemma 5.6); in the cell of c the *depth* is the distance from the line of c. At an end of a free gap the last bisector is replaced by the end radius of Q_l.

*The set X* consists of
 (A) V_l for every window l;
 (B) for each good chord c of type i: the direction of c is a mean of those of its sides, so the tilt of L₀ to c lies in I_i, within ε/N_i of τ_i. Apply Lemma 5.3 with N = N_i, m = the middle of c and the wall W_i, or its mirror image (5.1, *Orientation*), laid so that the piece of (1) of length N_i + S_i + 2 covers the cell after every slide in [0, S_i]. Take the points of X′ that come from W_i′ and lie in the cell at depth < T_i + 2 — except those that are at distance < .55 from a bisector that bounds the cell, at depth ≤ max(T_c, T_{c′}) + 3, c′ the chord on its other side;
 (C) the sites y of L₀ in P, except:
  – in the cell of a good chord of type i those of depth < T_i + 1 (there (B) decides); and in every cell, good or bare, those within .55 of a bisector that belongs to at least one good chord c, c′, at depth ≤ max(T_c, T_{c′}) + 3;
  – in a moved column 𝓦_l the sites above the cut that aren't low, that is all sites in 𝓦_l ∩ {⟨z, n_l⟩ ≥ c_l − 10} that aren't low;
  – outside 𝓦_l the sites at distance < 1 from a point of V_l.

> ◇ **Lemma 5.6.** X is a finite 1-separated set in F′. So diam X ≤ D/(1 + s) < D and **|X| < |A|.**

*Proof.* X ⊂ F′ by Lemma 5.5 and P ⊂ F′. *Distances.* Two sites of L₀ are ≥ 1 apart. Points of one V_l are. Points of different V_l: the Q_l are disjoint closed intervals, so the V_l are ≥ cR − C apart. A point of V_l and a site of L₀: by Lemma 5.5 (b) if the site is in 𝓦_l, else by the definition (a site of L₀ outside 𝓦_l and within 1 of V_l is left out; one in 𝓦_l below level c_l − 10 is ≥ 6 away). A point of V_l and a point of type (B): the first lies in 𝓦_l; the second lies in a cell of a good chord, at depth < T\* + 2, and between them, at these depths, lies a distance ≥ 8. For of the ⌈S_l⌉ + 10 bare cells beside Q_l the first has at least half of its side beyond the end radius of Q_l (the sides over Q_l are those whose midpoint is), and the others have width ≥ 1 − o_ε(1); so together they reach at least S_l + 9.5 − o_ε(1) beyond this radius, S_l, T\* and N\* being fixed before n. The slide moves the points of V_l by ≤ S_l along t_l, and the end radius makes an angle O(D^{−1/4}) with the bisectors (C5 (b)), which at depths ≤ T\* + 3 shifts by o_ε(1).
Let p be of type (B), in the cell of c, so of depth < T_c + 2, and q a point of type (B) or (C) with |p − q| < 1, q ≠ p. If p is itself a site of L₀ we may let q be of type (B) and exchange names, or both are sites of L₀. So let p be a point of W_i′ of depth < T_c + 1 + δ + 3ε ≤ T_c + 1.2 (deeper points g(x) of W_i′ are not in X′). Then q has depth < T_c + 2.3. If q is in the same cell, Lemma 5.3 says |p − q| ≥ 1. If q is in a neighbouring cell, then p, q lie on different sides of the common bisector at depths ≤ max(T_c, T_{c′}) + 3 (depths in neighbouring cells at one point differ by o(1)), so both are ≥ .55 from it and |p − q| ≥ 1.1. If q is in another cell, a whole cell lies between them: |p − q| ≥ .55 + .98.
*The last claim* is the definition of an optimum: if |X| ≥ |A|, then |A| points of X would be a 1-separated set of |A| points with a smaller diameter than D. ∎

*(No minimality is used here, only that A is an optimum.)*

## 5.5 The count

For a finite set Y put 𝓔(Y) := area(F) − (√3/4)(2|Y| − k − 2) = area(F) − h|Y| + (h/2)k + h. By (0.1) and Lemma 5.6, **Ex(A) = 𝓔(A) < 𝓔(X).**

*Deep triangles.* Call a site y ∈ L₀ *deep* if it lies in P and
– it isn't in any 𝓦_l nor within 3 of one, nor in any col(Q_l), and if it is in the cell of a chord c its depth is ≥ T_c + 4, and if moreover it is within 3 of a bisector at an end of c its depth is ≥ max(T_c, T_{c′}) + 5; or
– it is in 𝓦_l and low, and at distance ≥ 3 from the boundary of 𝓦_l; or it is within 3 of the boundary of 𝓦_l and has level ≤ c_l − 10; or
– it is in col(Q_l) ∖ 𝓦_l, not within 3 of 𝓦_l, and at distance ≥ 4 from ∂F.
All deep sites are in X. Let M be the union of the unit triangles of L₀ whose three corners are deep. The area of a unit triangle is h/2, and its angles add up to π. So |M| = (h/2)·Σ_y ang_M(y)/π, the sum over the deep sites, and

 **𝓔(X) = area(F ∖ M) + (h/2)k − h·Σ_{p ∈ X} (1 − ang_M(p)/2π) + h,**  (5.3)

ang_M(p) = the sum of the angles of M at p (0 if p isn't deep). Every bracket is ≥ 0. We cut F ∖ M into parts, give each side and each point p to a part, and add. *So a part never costs more than its area plus h/2 for each of its sides.*

**(a) The windows.** *Part:* 𝓦_l ∩ (F ∖ M), and the N_{Q_l} sides over Q_l. In 𝓦_l the unit triangles with three low corners are those on or below the path Π₀ := the image of Π + v under g^{−1}, a path of unit edges of L₀: g maps the low sites of L₀ onto the sites of L_l + v on or below Π + v. So up to the points within C of the boundary of 𝓦_l (length ≤ 7h_cℓ_l down to the level c_l − 10) M ∩ 𝓦_l is what lies below Π₀. By (5.2) Π₀ lies within δ + 2ε of Π + v. F ∩ 𝓦_l above Π₀ has area ≤ |U_l| + C(δ + ρ_lS_l)ℓ_l + C: U_l + v ⊂ F, and what lies in F ∩ 𝓦_l above U_l + v is a layer of height ≤ δ + 4ρ_lS_l + o(1), as the rim is moved along itself by ≤ S_l and its slope against t_l is ≤ ρ_l. The points of V_l are |V_l⁺| in number and have ang_M = 0. The sites of Π₀, b_l up to C(h_cℓ_l + 1), have Σ(1 − ang_M/2π) ≥ b_l/2 − C(h_cℓ_l + 1), as in the proof of Lemma 3.9 (c). So by Lemma 5.4 the part costs at most

 |U_l| − h|V_l⁺| − (h/2)b_l + (h/2)N_{Q_l} + C(√ε ℓ_l + 1) ≤ Σex(T) + C(√ε ℓ_l + 1),

the sum over the triangles of A_n with centroid in col(Q_l) at levels > c_l − 3. Their centroids, scaled, lie in B̄(x_l, (½ + 6h_c)ρ_l) for large n. So by (v) of 5.2 the sum is ≤ R[(a(α_l) + ε)(1 + 12h_c)ρ_l + ερ_l] ≤ R[(1 + 12ε)∫_{K∩Q_l}a + Cερ_l]. As ∫a ≤ μ(closed disk) ≤ C, all windows together cost ≤ **R(∫_{K∩∪Q_l}a + C√ε) + O_ε(1).**

**(b) Beside the windows.** What lies in F ∖ M within 4 of the boundary of a 𝓦_l, down to level c_l − 11, has area ≤ C(h_cℓ_l + 1). In col(Q_l) ∖ 𝓦_l, a strip of width ≤ S_l + 1 left behind by the slide, F ∖ M is a layer of thickness ≤ 5 under the rim: area ≤ C(S_l + 1); its sides are counted in (a). The bare sides over 𝓦_l beyond Q_l are ≤ S_l + 2 in number. Together ≤ CεR + O_ε(1).

**(c) A good cell of type i.** *Part:* the cell of a good chord c without what lies within 4 of its two bisectors; its N_i sides. Up to its ends M is there what lies below the top path Π_c of L₀ for the depth T_i + 4. g maps Π_c onto a path of L′ at depths in (T_i, T_i + 7], with as many sites; the points of X′ above Π_c (kept points of W_i′ and sites of L₀) are, but for C(T_i + 10) of them near the ends, in bijection with the points of W_i′ above g(Π_c) by p ↦ p, x ↦ g(x). So with Lemma 4.1 (b) the area above Π_c, plus (h/2)N_i, minus h times the weights in (5.3) is at most c(W_i, ·) over a stretch of length N_i, plus the area (δ + 3ε)N_i of the shift, plus C(T_i + 10) for the ends, the deleted points and the difference of N_i and the length of c (o(1), as the turn of the arc tends to 0). The stretch of length N_i is part of the piece of length N_i + S_i + 2 of 5.2 (1); the rest of that piece, at most one stretch at each end, costs ≥ −C(T_i + 1) (by the proof of the lower bound in Lemma 4.2; clear for a stretch shorter than 3, over which ≤ C(T_i + 1) points lie) and its length is S_i + 2. So **the part costs ≤ (w(τ_i) + C√ε)N_i,** since (T_i + 10)(S_i + 1) ≤ εN_i. What lies within 4 of a bisector between two good cells of one type has area ≤ C(T_i + 10) ≤ CεN_i.
**(d) Other joints.** Between two chords that are not both good of one type: at the ends of the runs O_ε(1) bisectors have T\* involved, cost O_ε(1) in all; between two bare sides see (e).
**(e) Bare sides.** The part over a bare side, at depth ≤ 7 with C for its surroundings, costs ≤ C.
**(f) Outside P.** area(F) − area(F′) = O(√D). An arc of N_i sides that turns by β cuts off ≤ N_i²β; the sum over all arcs is ≤ 2πN\*² = O_ε(1).

*How many.* By C6 (a), and k = 2πR + O(1), an interval I of directions holds R|I| + O(√D) outward normals. (Counted by the directions of the midpoints of the sides the number is the same up to o(R): by C5 (b) the direction of a midpoint and the normal differ by O(D^{−1/4}).) The set Z := [0, 2π) ∖ ∪Q_l consists of finitely many intervals. Let Z_i := {α ∈ Z : τ_E(α) ∈ I_i}, a union of O_ε(1) intervals. (The tilt of L₀ to a side with normal e(α) is τ_E(α) + θ_E − θ_E^n, up to sign; this changes the count by o(R).) So the good arcs of type i have together ≤ R|Z_i| + o_ε(R) sides. The bare sides number ≤ R|Z ∖ ∪Z_i| + o_ε(R) ≤ 6εR + o_ε(R). And
 Σ_i|Z_i|w(τ_i) ≤ ∫_Z w(τ_E(α))dα + 6Σ_i∫_{I_i}|w − w(τ_i)| ≤ ∫_Z w(τ_E(α))dα + 6ε·π/3.

*Sum.* With (a) to (f) and w ≤ √3/4:
 Ex(A_n)/R_n < 𝓔(X)/R_n ≤ ∫_{K∩∪Q_l}a + ∫_Z w(τ_E(α))dα + C√ε + o_ε(1) ≤ ∫_K a + ∫_{[0,2π)∖K}w(τ_E(α))dα + C√ε + o_ε(1),
as |K ∖ ∪Q_l| ≤ ε. Let n → ∞, with (2.6), and then ε → 0. ∎ (Theorem 5.1)

*Check of the units.* With no windows, ε → 0 and w ≡ √3/4 (bare lattice everywhere) the bound says Ex ≤ (√3/4)·2πR = (√3/4)k + o(R), that is |X| ≥ (2/√3)area(F) − o(R): the number of lattice points of a disk. ✓

Self-check. *Circles in the choices:* N(τ) comes from the wall for τ only, the intervals from N(τ), then the windows from ε, h_c and x, then n. T\* and N\*, which belong to all walls together, occur only in O_ε(1) and for D → ∞.
*Which points stay:* every point of A_n above the cut in a kept window, also those that fit no lattice.
*Which optimality:* the definition of an optimum in Lemma 5.6; a minimal optimum through C3 to C6 only.
Exists: "the ⌈S_l⌉ + 10 bare cells beside a window": the Q_l are disjoint closed intervals fixed before n, so every gap between them holds ≥ cR sides, more than these for large n; "the slide s′": 5.2 (3) for that window; "the piece of length N + S + 2": an average over a long stretch; "the class E": given; "the isometry g": two unit lattices, one site prescribed, the small turn. Cases at a boundary: K = ∅; K = the whole circle up to measure 0 (then Z has measure ≤ ε, and the theorem says μ(closed disk) ≤ ∫a, that is, μ has no mass but a dα); a layer of A_n of thickness o(R) under the rim, in any direction (kept inside the window; its cost is in a); a component of E shifted against another (two windows, two slides, one L₀); a side whose tilt is an end of an I_i (it is of type i, as the I_i are closed and disjoint).

---

# 6. The rim costs at least min(w, √3·b)

Source: `GLUE:RIMPRICE` in the form `calreview2/L9_SHORT.md` (review sk282), rewritten with Sections 2 to 5. The method is a calibration at the scale √D and the choice of a shortest bad run. *Letters.* b is .2044, but in (6.2) and its proof the number of sites of Π, as in 5.3; L₀ is a length in 6.4 and 6.5, not the lattice of Section 5; Θ is a lattice in 6.2 and 6.5, not the set of directions of 0.2. In 6.3 to 6.6 (scale √D_n) and in case (T) of 6.7 (scale |Q\*|) m, m̄, J, the classes, their directions θ_E^n and their traces are those of the block spoken of there; elsewhere in this section they are those of 2.5.

> ◇ **Theorem 6.1.** For the hoops of Section 2.5: a(α) ≥ min(w(τ(α)), √3·b) for almost every α. (√3·b = .35403… > F°.)

## 6.1 Runs, clean runs

*Rim.* For D ≥ 10¹², by C6 and C7: N ≤ D/4 consecutive sides of F turn by ≤ (2N + 4.6√D + 4)/D, and an interval I of directions of length ≤ π/2 holds between R|I| − 2.3√D − 2 and R|I| + 2.3√D + 2 sides (R = D/2).

*Runs.* A *run* Q is a set of |Q| = N consecutive sides. col(Q) is the part of F between the radii to its ends. The *depth* of a point is its distance from ∂F. For a fixed ι ∈ (0, 1/100] put

 cost(Q) := Σ ex(T), over the triangles T of A with centroid in col(Q) at depth ≤ 3ιN.

(A centroid on a common end radius counts for the first run.) So for disjoint runs Q′, Q″ ⊂ Q: cost(Q′) + cost(Q″) ≤ cost(Q). For ϑ > 0, Q is *clean* if the triangles with centroid in col(Q) at depths in [ιN/2, 3ιN] have total excess ≤ ϑN.

Let η₂ := c₁ιη with a small absolute c₁ > 0. We say that a unit lattice L **fits the strip of Q** if L fits A up to η₂ with misfit ≤ η₂ι²N² on the part of col(Q) that has depths in [ιN, 2ιN] and is at distance ≥ 10 from the two end radii.

**(6.1)** *For every η ∈ (0, 1/100) there are ϑ > 0 and N₀, depending on ι, η only, such that for each clean run Q with N₀ ≤ N ≤ D/100 a unit lattice fits the strip of Q; and any two unit lattices that do have directions within η/(2N) of each other.* Choose one, **L_Q**.
*Proof.* We take N₀ ≥ 10¹⁰, so D ≥ 100N₀ ≥ 10¹². The triangles of A are admissible and cover F (C3). By C7 the sides of Q turn by ≤ (2N + 4.6√D + 4)/D ≤ .03, so the strip has width ιN and runs along an arc of length about N that is nearly a segment. It contains a union of ≤ C(ι, η₂) disks of radius ≥ c(ι, η₂)N, chained as in Corollary D3′, that leaves out as small a share of its area as we like; the disks lie at depths in [ιN, 2ιN]. D3′ gives a lattice for all of them, up to an accuracy and with a share as small as we like, if ϑ is small and N₀ large. This is the first claim. For the second take a disk of radius ιN/3 in the strip. On it both lattices fit up to η₂ with shares ≤ 9η₂ ≤ 1/100. D5 bounds the difference of the directions by Cη₂/(ιN) ≤ η/(2N), if c₁ is small. ∎

*Relation of the constants* (used throughout): first ε, then ι, then η, then what depends on them.

## 6.2 A flat stretch of the rim over its lattice

> ◇ **Lemma 6.2.** Let τ₀ ∈ 𝒢 and 0 < η ≤ η_\*, η_\* := min(2^{−10}, σ_\*), σ_\* from Lemma 3.9. There are r > 0 and R₁ ≥ 40, depending on η, τ₀ only, with the following property. Let Q be a run of ℓ ≥ R₁/η sides whose rim lies within η of its chord; let 0 < h_c ≤ 1/8, h_cℓ ≥ 110. Let a unit lattice L fit A up to η with misfit ≤ ηh_cℓ² on the part of col(Q) at depths in [h_cℓ, 2h_cℓ] and at distance ≥ 10 from the end radii. Let τ ∈ 𝒢, |τ − τ₀| ≤ 2r, be such that the direction of L and the direction (direction of the chord) − τ differ by ≤ 10η/ℓ. Then
>  w(τ) ≤ (1/ℓ)·Σ ex(T) + C(h_c + √η), the sum over the T with centroid in col(Q) at depth ≤ 3h_cℓ.

*Proof.* We lay the rim layer of Q again and again under one straight wall over one lattice Θ of tilt τ. (Θ has the direction −τ against the wall, as L has against the chord, up to the error allowed. In the sense of Section 4 this is the tilt −τ; by the remark *Orientation* in 5.1 the sign doesn't matter. The same in 6.5.) Lemma 3.9 for the strip, with t along the chord and n its outer normal, gives a level c and a path Π; err ≤ C(ηℓ + 1). (Each side of Q makes an angle ≤ arcsin η with the chord, so the chord is ≥ ℓ√(1 − η²) long, and it is ≤ D. As ℓ ≥ R₁/η ≥ 40·2¹⁰, D ≥ 4·10⁴, and by C5 (b) an end radius of col(Q) makes an angle ≤ 3D^{−1/4} < .29 with the normal of the side of Q at its end. This side has length 1 and lies within η of the chord, so it makes an angle ≤ arcsin η with it. So the end radii make angles ≤ .3 with n. Let U₀, the set U of Lemma 3.9, be given by the levels from h_cℓ + 1 to 2h_cℓ − 1 below the chord, and let it end 2h_cℓ + 30 before the two ends of the chord. At these levels the end radii have moved by ≤ .62h_cℓ from the ends of the chord, so U₀ is further than 10 from them. The point of ∂F nearest to a point z of U₀ is at most 2h_cℓ away, so it lies over Q (the opposite part of ∂F is further than D/2 away), where the rim is within η of the chord; so the depth of z and its level below the chord differ by ≤ η, and U₀ lies in the part of col(Q) where L fits. In the rest of the column a point within 3 of the line that has no partner is left out. There nothing is known of the points near the line, but all errors lie within 5 of the line or of the end radii, on lengths ≤ C(h_cℓ + 1). So all this costs C(h_cℓ + 1).) Let V⁺ be, as in 5.3, the points of A in col(Q) above the line (within 3 of it: those whose partner is). Let U be, as in 5.3, the part of F ∩ col(Q) above Π, and b the number of the sites of Π in col(Q). By the proof of Lemma 5.4, which uses only Lemma 3.9 and C3 (here with η for ε and σ, with 'the rim over Q is within η of its chord' in the place of ρ ≤ h_c, and with the term h_cℓ kept),

 |U| − h|V⁺| + (h/2)(ℓ − b) ≤ Σ ex(T) + C(ηℓ + h_cℓ + 1).  (6.2)

Put δ := 8√η, and R₁ := the greater of 40 and the number S of Lemma 4.3 (a) for τ₀ and accuracy η; r by 4.3 (b), so that slides in [0, R₁] bring every lattice with a tilt in 𝒢 within 2r of τ₀ within 2η of any position. Let the wall be y = 0 and P₁ := ℓ + R₁ + 10. For j ∈ ℤ put a copy of V⁺ over [jP₁, jP₁ + ℓ], chord on y = 0, moved by s_j along the wall, 0 ≤ s_j ≤ R₁, and by δ + 2η downwards, s_j chosen such that the copy of L fits Θ + δe_y (the slide is read in the group of Θ, whose tilt τ is in 𝒢; the tilt of L needn't be): as in (5.2) there is an isometry g_j of Θ onto the moved L with |g_j(y) − y − δe_y| ≤ 2η + 20η over the copy. The *moved column* of a copy is col(Q), moved like the copy. Different moved columns are at distance ≥ 8, however their end radii lean: neighbouring ones are translates of each other by a horizontal vector of length ≥ P₁ − R₁ = ℓ + 10; every horizontal section of col(Q) is an interval of length ≤ ℓ + 1, as the end radii meet at the centre of F, far below the line; so at each height the gap between the two is ≥ 9, and as the end radii make angles ≤ .3 with the vertical, the distance is ≥ 9 cos .3 > 8. Take away the sites of Θ with y > 0, those that lie in the moved column of a copy and aren't low for it, and outside all moved columns those within 1 of a point of a copy. The result X lies in y ≤ 0 (the rim is ≤ η above its chord) and equals Θ below depth 2h_cℓ + 10. It is 1-separated: two points of one copy are points of A; points of two copies are ≥ 8 apart; two sites of Θ are ≥ 1 apart; a point of a copy and a site in its own moved column by the proof of Lemma 5.5 (b), the site being low (the error |e| is ≤ 23η now, and √(1 + δ²) = √(1 + 64η) ≥ 1 + 30η); a point of a copy and a site in another copy's moved column are ≥ 8 apart; a point of a copy and a site outside all moved columns by the last rule. So X is a wall at tilt τ. Count over many periods as in 5.5 (a), (b): a period costs at most the left side of (6.2), plus C(δ + η)ℓ for the shift, C(h_cℓ + 1) for the ends of the copy and C(R₁ + 10) for the gap. This sum is ≥ P₁w(τ) ≥ 0, as X is a wall at tilt τ (Lemma 4.2). Divide by P₁ ≥ ℓ, and use R₁ ≤ ηℓ. ∎

*(τ₀ ∈ 𝒢 is needed: if the wall runs along a lattice vector, slides don't change the depth. Every filling of the rim layer is copied as it is.)*

## 6.3 The scale √D: statement

> ◇ **Proposition 6.3.** Let τ₀ ∈ 𝒢 be no coincidence angle. For all ι ∈ (0, 1/100], η ∈ (0, η₀(ι)) there are r, ϑ > 0 with the following property. Let Q_n be clean runs of N_n sides of A_n, N_n/√D_n → λ ∈ (0, ∞). Let t_n := (direction of the middle side of Q_n) − dir L_{Q_n}, and |t_n − τ₀| ≤ r. Let B ≥ 1 and w̄ := liminf_n ess sup{w(τ) : |τ − t_n| ≤ B/√D_n}. Then
>  liminf_n cost(Q_n)/N_n ≥ min(w̄, √3·b) − C(ι + √η).

*C is absolute; r, ϑ depend on ι, η, τ₀ but neither on λ nor on B; η₀(ι) ≤ η_\*, since Lemma 6.2 is used in (6.8) and Lemma 3.9 in 6.4.* We may assume cost(Q_n) ≤ N_n, and pass to a subsequence for which cost(Q_n)/N_n tends to its lower limit. The proof fills 6.4 to 6.6.

*The block.* Take the frame in which e_x is the direction of the middle side, e_y its outer normal, the left end of Q_n is at 0. Use Section 2.1 with H_n = √D_n, G := (0, λ) × (−3ιλ, 0), 𝓡 := (0, λ) × {0}. The rim over Q_n turns by ≤ (4λ + 10)/√D_n for large n, so it stays within C(λ) of the line y = 0 in unscaled units: the setting of 3.3.3 holds, with M = 2λ (cost(Q_n) ≤ N_n ≤ 2λ√D_n for large n), and m(G) ≤ λ. We get m, m̄, classes E with directions θ_E^n, J. Let p_n := the direction of e_x (0 mod 60°) and Θ_n := dir L_{Q_n} = −t_n. Pass to a further subsequence for which, for every class E, √D_n·d(θ_E^n, p_n) and √D_n·d(θ_E^n, Θ_n) have limits in [0, ∞]. **E_p** := the class with √D_n·d(θ_E^n, p_n) bounded, **E_θ** := the class with √D_n·d(θ_E^n, Θ_n) bounded. There is at most one of each; E_p may be missing; E_p ≠ E_θ, as |t_n| stays away from 0 mod 60°: with τ̂₀ := the distance of τ₀ from 60°ℤ let r ≤ τ̂₀/4. Let r also be at most the r that Lemma 6.2 gives for η and τ₀, and so small that r(R₂ + 2) ≤ cη, with R₂ = R₂(η, τ₀) from the proof of Lemma 6.4 and a small absolute c.

**(6.3)** *E_θ exists and fills all but a share η of the strip −2ιλ < y < −ιλ of G.* By Proposition 2.1 (b) and Vitali's theorem there are finitely many disjoint clean disks B(y_l, s_l) in the strip, each as in (b) for a point x of density 1 of a class E(l), |x − y_l| ≤ s_l/4, that fills all but a share η/4 of the disk, which cover the strip up to a share η/4 of its area; and L_n(B(y_l, s_l)) has a direction within C_l/√D_n of θ_{E(l)}^n. L_{Q_n} fits the strip with misfit ≤ η₂ι²N². So the disks on which its misfit is > (s_lH_n)²/100, for the points or for the sites, have Σs_l² ≤ 201η₂ι²λ² for large n. Their total area is ≤ 700η₂ι²λ² = 700c₁ι³ηλ², a share ≤ η/4 of the strip, as ι ≤ 1/100 and c₁ ≤ 1. On the others D5 applies to L_{Q_n} and L_n(B(y_l, s_l)); they are of class E_θ. There are finitely many disks, so along a subsequence the exceptional ones are the same for all n.

## 6.4 The price of a boundary between E_p and E_θ

*Windows.* Let h_c := the largest 1/j ≤ η, and L₀ a number depending on η, τ₀ only, chosen below. An **η-window at the index n for the unit vector ν** is a 1-separated set Y with a Delaunay triangulation and a number ℓ, h_cℓ ≥ L₀, **ℓ ≤ η√D_n/(1 + B)**, such that with W := {|⟨z, ν^⊥⟩| ≤ ℓ/2, |⟨z, ν⟩| ≤ 4h_cℓ}: the triangles that meet the 10-neighbourhood of W are admissible and cover this neighbourhood; on the part h_cℓ ≤ ⟨z, ν⟩ ≤ 4h_cℓ of W, prolonged by 10 beyond its two lateral ends, a unit lattice of direction within η/ℓ of p_n fits Y up to η with misfit ≤ ηh_cℓ²; on the part −4h_cℓ ≤ ⟨z, ν⟩ ≤ −h_cℓ, prolonged in the same way, one of direction within η/ℓ of Θ_n does. e(W) := the sum of ex over the triangles with centroid in W. Φⁿ(ν) := inf e(W)/ℓ over all these windows. As directions of lattices count mod 60°, turning a window by 60° gives a window for the turned ν: **Φⁿ is invariant under the turn by 60°.** Pass to a subsequence for which lim_n inf_IΦⁿ exists in [0, ∞] for every open arc I of the unit circle whose ends are at rational multiples of π (a *rational* arc; the turn by 60° maps these arcs to each other), and put

 φ(ν) := sup{lim_n inf_IΦⁿ : I ∋ ν}.

φ is lower semicontinuous and invariant under the turn by 60°.

**(6.4)** *b/2 ≤ φ ≤ C if L₀ ≥ C/(ητ̂₀) and η is small.* Lower bound: the proof of (3.8) for a window gives e(W) ≥ bℓ − C/ω − C(η + h_c)ℓ − C with ω ≥ d(p_n, Θ_n) − 2η/ℓ ≥ τ̂₀/2. Upper bound: take the sites of a lattice of direction p_n in ⟨z, ν⟩ ≥ ½ and those of one of direction Θ_n in ⟨z, ν⟩ ≤ −½, and add points until every point of the plane is within 1 of the set (greedily). Take the part of it in a disk round 0 that reaches far beyond W, a finite set. Its Delaunay triangles that meet the 10-neighbourhood of W have circumradius ≤ 1, as every point within 2 of this neighbourhood is within 1 of the part. Away from a strip of bounded width round the line all triangles are unit triangles, so the excess is ≤ Cℓ. Such windows exist for all large n.

**(6.5) (floor)** *At almost every point x of J between E_p and E_θ, ν the normal pointing into E_p: the density of m is ≥ φ(ν) − Cη.* For small ρ the hoop itself, in the rectangle of size ℓ = ρ√D_n at x, is an η-window for ν at n: ρ ≤ η/(1 + B); by Lemma 2.3 its collars are fitted by lattices up to σ(ρ), turned from p_n and Θ_n by ≤ C(x, ρ)/√D_n with ρ·C(x, ρ) → 0, as √D_nd(θ_{E_p}^n, p_n) and √D_nd(θ_{E_θ}^n, Θ_n) are bounded. So its excess is ≥ Φⁿ(ν)ℓ ≥ ℓ·inf_IΦⁿ for every arc I ∋ ν. So m(B̄(x, (½ + 4h_c)ρ)) ≥ ρφ(ν).

**(6.6) (supply)** *For each ν and ε′ > 0, for all large n (of the subsequence) there are ν′ with |ν′ − ν| ≤ ε′ and an η-window for ν′ at n with e(W) ≤ (φ(ν) + ε′)ℓ:* take a rational arc I ∋ ν of length ≤ ε′; lim inf_IΦⁿ ≤ φ(ν).

## 6.5 A sawtooth is a flat wall

Let φ\*\*(e_y) := inf{Σλ_iφ(ν_i) : λ_i ≥ 0, Σλ_iν_i = e_y}, over finite sums.

> ◇ **Lemma 6.4.** φ\*\*(e_y) ≥ w̄ − C√η.

*Proof.* Two terms suffice. For let there be more than two of the ν_i, or two dependent ones, all λ_i > 0. Then there is a relation Σc_iν_i = 0, not all c_i zero, and we may choose its sign so that Σc_iφ(ν_i) ≥ 0. As φ > 0, some c_i > 0. Subtract from (λ_i) the multiple of (c_i), with a positive factor, that first makes a coefficient 0: Σλ_iν_i stays, and Σλ_iφ(ν_i) doesn't rise. So either ν₁, ν₂ independent and λ₁, λ₂ > 0, or one term ν₁ = e_y, λ₁ = 1. Choose them within η of the infimum. As φ ≥ b/2 and φ ≤ C, Σλ_i ≤ C. Then take ε′ small, depending on ν₁, ν₂; one large n; η-windows W_i for ν_i′ from (6.6), of length ℓ_i, sets Y_i; and τ ∈ 𝒢 with |τ − t_n| ≤ B/√D_n and w(τ) ≥ w̄ − 2η. For ε′ small there are λ_i′ > 0 within η of λ_i with Σλ_i′ν_i′ = e_y (two terms).
*The zigzag.* Let d_i := ν_i′ turned by −90°, so Σλ_i′d_i = e_x. Let the broken line Z have sides M₀λ_1′d_1, M₀λ_2′d_2 in turn, M₀ ≫ ℓ_1, ℓ_2. In the basis d_1, d_2 both coordinates never decrease along Z, so Z doesn't cross itself. Per period it advances by M₀e_x. (With one term: Z has long sides normal to ν_1′ and, at right angles to them, short steps back to the horizontal; the long sides have the share λ_1′ := ⟨ν_1′, e_y⟩ ≤ 1 of the period, the steps a share ≤ ε′; no copies are laid along the steps. If ν_1′ = e_y there are no steps. Put λ_2′ := 0, ℓ_2 := 0 and ψ := 90° in this case.) Place Z in y < 0, at distance ≥ 10h_c(ℓ_1 + ℓ_2) from y = 0. Let P be the unit lattice with the row ℤ × {0}, Θ one unit lattice of tilt τ to e_x (direction −τ).
*The set X.* Above Z (on the side of the ν_i′) the sites of P with y ≤ 0, below Z those of Θ, at distance ≥ ½ from Z. (Z is further than 4h_cℓ_i + R₂ + 1 from y = 0, as h_cℓ_i ≥ L₀ ≥ R₂/η².) Along each side of type i lay translates of the window set Y_i in slots of length ℓ_i + 2R₂ + 20, leaving out on each side of a corner the length s := R₂ + (4h_c(ℓ_1 + ℓ_2) + R₂ + 2)/tan(ψ/4), ψ ∈ (0°, 180°) the angle of the two sides there. So s ≤ C′(ℓ_1 + ℓ_2 + R₂), C′ depending on ν₁, ν₂ (ψ may be small). In each copy cut Y_i by Lemma 3.9 at a good level in each of its two collars and keep the points V between the two lines (near the lines by partners, as before) in the column. Move the copy by a vector v, |v| ≤ R₂, such that, δ a fixed large multiple of √η,
 its upper collar's lattice comes within Cη of P − δν_i′, and its lower collar's lattice within Cη of Θ + δν_i′, over the length of the copy.
Take away, within the rectangle of a copy (the window's rectangle, moved like the copy), the sites of P and Θ on the wrong side of the respective cut line (by the corresponding sites, as in 5.3), and outside these rectangles those within 1 of a point of a copy.
*Such v exist.* The directions fit over the length ℓ_i up to C(η/ℓ_i + B/√D_n)ℓ_i ≤ Cη: this is the bound on ℓ in the definition of a window. τ₀ is no coincidence angle. So the group of vectors of P and that of a lattice Θ⁰ of tilt τ₀ have dual groups with intersection {0} (the dual group of a unit lattice is that lattice turned by 90° and scaled by q₀), hence the vectors v are dense in the product of the two tori: every disk of radius R₂(η, τ₀) contains a v that brings both to prescribed positions up to η, also for all τ near τ₀, by the argument of Lemma 4.3 (b): a vector of the group of Θ⁰ of length ≤ R₂ + 2 moves by ≤ (R₂ + 2)|τ − τ₀| when Θ⁰ is turned to the tilt τ, and this is ≤ Cη by the choice of r in 6.3, for large n. **L₀ := (R₂ + C/τ̂₀)/η².**
*Distances.* Two points of one copy: points of Y_i. Two copies on one side of Z: ≥ 20 apart, by the slots. *Two copies on the two sides of a corner* with the angle ψ: a point of a copy is at distance ≥ s − R₂ from the corner in the direction of its side, and at distance ≤ 4h_cℓ_i + R₂ ≤ (s − R₂)tan(ψ/4) from the line of this side. So, seen from the corner, it lies within the angle ψ/4 of its side. Two such points, one for each side, are seen from the corner at an angle between ψ/2 and 3ψ/2 < 270° and are both at distance ≥ s − R₂ from it. So they are ≥ (s − R₂)sin(ψ/2) ≥ 2 sin(ψ/2)/tan(ψ/4) = 4cos²(ψ/4) ≥ 2 apart; and neither copy meets the other side of Z. (With one term: the copies on the two sides of a step are ≥ 2(s − R₂) > 2 apart in the direction d_1.) Copies on sides of Z without a common corner (with one term: and not joined by one step): ≥ c·M₀ − C(ℓ_1 + ℓ_2 + R₂) ≥ 2 apart, c > 0 depending on ν_1′, ν_2′. Two sites of P, or two of Θ: ≥ 1. A site of P and one of Θ: on different sides of Z, each at distance ≥ ½ from it. A copy and a site in its rectangle: ≥ 1 at each cut as in Lemma 5.5 (b), for both cuts are opened by δ, since the copy is moved away from P and Θ is lower by δ than the copy's lattice. A copy and a site outside all rectangles: ≥ 1 by the last rule; and the rectangles of different copies are as far apart as the copies. So X is 1-separated, lies in y ≤ 0, and equals Θ below some depth. It is a wall at tilt τ.
*The cost.* Count as in 5.5: X is area, minus h for each point, corrected by deep triangles of P and of Θ. The grain P with its row on y = 0 costs 0 (example (i) of 4.1; its N row points have the angle π and cancel the term (h/2)N). A copy costs, by the proof of Lemma 5.4 for two cuts (number of triangles with a corner in V and centroid in W_i ≤ 2|V| + b_up + b_low + C(err + h_cℓ_i + 1), the term h_cℓ_i for the points beside the two lateral ends),
 ≤ e(W_i) + C(√η + h_c)ℓ_i + C.
What lies between the copies: ≤ C(R₂ + h_cℓ_i + 1) for each copy; as ℓ_i ≥ h_cℓ_i ≥ L₀ ≥ R₂/η² this is ≤ Cηℓ_i. Corners, and the rest of each side that is shorter than one slot: ≤ C′(ℓ_1 + ℓ_2 + R₂) for each, a share → 0 for M₀ → ∞, as ν₁, ν₂, n, ℓ_1, ℓ_2 are fixed before M₀. So
 w̄ − 2η ≤ w(τ) ≤ Σλ_i′(φ(ν_i) + ε′) + C√η + Cε′ ≤ φ\*\*(e_y) + C√η. ∎

## 6.6 The calibration: end of the proof of Proposition 6.3

*A vector.* 𝒦 := {v ∈ ℝ² : ⟨v, ν⟩ ≤ φ(ν) for all unit ν}. By (6.4) it is compact and convex and contains a neighbourhood of 0; it is invariant under the turn by 60°; and its support function in the direction e_y is φ\*\*(e_y) (φ\*\*, extended to all vectors, is finite as φ ≥ b/2 > 0, convex and positively homogeneous, and the greatest such function below φ; so it is the support function of 𝒦). Let v₁ ∈ 𝒦 have the greatest y-coordinate h₁ = φ\*\*(e_y). Its images under the turns by ±60° aren't higher, so v₁ makes an angle ≤ 30° with e_y, and |v₁| ≤ h₁/cos 30°. Put

 m₀ := min(w̄ − C√η, √3·b) ≤ h₁ (Lemma 6.4), **v := (m₀/h₁)v₁.**

If m₀ ≤ 0 there is nothing to prove. Else v ∈ 𝒦 (convex, 0 ∈ 𝒦), its y-coordinate is m₀, and **|v| ≤ m₀·(2/√3) ≤ 2b.**

*Assignment.* v_E := 0 for E = E_p, v for E = E_θ, v/2 for every other class.

*Divergence.* By (6.3) there is s ∈ (ιλ, 2ιλ) such that all but a share Cη of the line y = −s lies in E_θ, this line meets J in a set of length 0, and almost every point of the line that lies in a class is a point of density 1 of it (true for almost every s, by Fubini's theorem). S := (0, λ) × (−s, 0). For each class ∫_{∂\*(E ∩ S)}ν dH¹ = 0, ν the outer normal. Multiply by v_E and add; by Proposition 2.1 (c) everything converges absolutely. On J ∩ S put ν = the normal out of E into E′. The bottom gives −m₀λ up to Cηλ, the lateral sides ≤ 2·2ιλ·2b. So

 m₀λ ≤ ∫_{J∩S}⟨v_E − v_{E′}, ν⟩dH¹ + ∫_0^λ⟨v_{E(x)}, e_y⟩dx + C(ι + η)λ,  (6.7)

E(x) the class with the trace at (x, 0). (The first integrand doesn't change if E and E′ are exchanged.) *Each integrand is at most the density of m̄ there, up to C√η, at almost every point:*

| place | integrand | density of m̄ |
|---|---|---|
| J, from E_θ into E_p | ⟨v, ν⟩ ≤ φ(ν) | ≥ φ(ν) − Cη (6.5) |
| J, between E_p or E_θ and another class | ≤ \|v\|/2 ≤ b | ≥ b (Proposition 3.10) |
| J, between two other classes | 0 | ≥ 0 |
| rim over E_p | 0 | ≥ 0 |
| rim over E_θ | m₀ ≤ w̄ − C√η | ≥ w̄ − C√η (6.8) |
| rim over another class | m₀/2 < b | ≥ b (Proposition 3.11) |

*Last line:* the sides over the block have directions within C(λ)/√D_n of p_n, and √D_n·d(θ_E^n, p_n) → ∞ for E ≠ E_p, so by Lemma 2.3 (ii) hypothesis (3.9) holds, for every h_c = 1/j, j ≥ 8.
**(6.8)** Let x ∈ 𝓡 have the trace E_θ and be as in Lemma 2.3 for h_c = the largest 1/j ≤ η. Take the run Q of ℓ = ρ√D_n sides round x. It turns by ≤ (2ℓ + 4.6√D_n + 4)/D_n, so it stays within ρ(2ρ + 5) ≤ η of its chord for small ρ and large n. The lattice L_{x,ρ} fits the depths [h_cℓ, 2h_cℓ] up to σ(ρ). Let τ ∈ 𝒢, |τ − t_n| ≤ B/√D_n, w(τ) ≥ w̄ − 2η. The direction of the chord minus τ differs from Θ_n by ≤ C(λ, B)/√D_n, and dir L_{x,ρ} from Θ_n by ≤ C(x, ρ)/√D_n with ρC(x, ρ) → 0. So for small ρ the hypotheses of Lemma 6.2 hold, and the triangles over Q at depths ≤ 3h_cℓ have excess ≥ (w̄ − C√η)ℓ. So m̄(B̄(x, (½ + 4h_c)ρ)) ≥ (w̄ − C√η)ρ.

J ∩ S and the rim are disjoint, and both lie in the relatively open set S ∪ 𝓡 of G ∪ 𝓡. By Proposition 3.10 and as cost(Q_n) ≤ N_n, b·H¹(J ∩ S) ≤ m(G) ≤ λ; so the errors C√η of the table, integrated over J ∩ S and over the rim, add up to ≤ C√ηλ. So by (2.4) m₀λ ≤ m̄(S ∪ 𝓡) + C(ι + √η)λ ≤ liminf_n cost(Q_n)/√D_n + C(ι + √η)λ. Divide by λ. ∎ (Proposition 6.3)

*Where the number √3·b comes from:* the vector is given to the third classes by halves, so |v| ≤ 2b is needed; the hexagonal symmetry of φ gives |v| ≤ (2/√3)m₀.

## 6.7 Proof of Theorem 6.1: a shortest bad run

Suppose that for some ε ∈ (0, 1/100) a(α) < min(w(τ(α)), √3·b) − 6ε on a set of α of positive length. By (2.7) it contains α₀ such that, with x₀ = e(α₀), E := the class with the trace at x₀, τ₀ := τ_E(α₀): τ₀ ∈ 𝒢, τ₀ is no coincidence angle, w is approximately continuous at τ₀; μ(B̄(x₀, r))/(2r) → a(α₀); μ(B(x₀, r) ∩ 𝔹) = o(r) as r → 0; Lemma 2.3 holds at x₀ for all h_c = 1/j, j ≥ 8. Put **g₀ := min(w(τ₀), √3·b) − ε.** So a(α₀) < g₀ − 5ε, and g₀ < 1.

*Constants, in this order:* ε; ι = 1/j and then η with C(ι + √η) ≤ ε/8, η < η₀(ι), η ≤ η_\*, C from Lemma 6.2 and Proposition 6.3; r, R₁ (for η, τ₀); ϑ ≤ ιb/4, N₀ ≥ R₁/η, N₀ ≥ 110/ι, by (6.1) and Proposition 6.3; ρ₀ ≤ min(r/8, 1/60, 4ι), so that |Q₀| ≤ D/100 for large n, as (6.1) asks, and the arc of length ρ₀ round x₀ lies within ρ₀²/8 ≤ ιρ₀/2 of its tangent at x₀ (then the strip of Q₀, scaled, lies in the straight collar S(x₀, ρ₀) of Lemma 2.3 for h_c = ι); and ρ₀ is as small as the next two paragraphs ask; then n → ∞.

*The first run.* Q₀ = Q₀ⁿ := the run of the sides over the arc of scaled length ρ₀ round x₀. For ρ₀ small and n large it is clean (the part of its column at depths in [ι|Q₀|/2, 3ι|Q₀|] tends, scaled, to a compact part of 𝔹 inside B(x₀, ρ₀), where μ is o(ρ₀)), cost(Q₀) ≤ (a(α₀) + ε)|Q₀| (its triangles have scaled centroids in B̄(x₀, (½ + 4ι)ρ₀), and Cι ≤ ε/4), and dir L_{Q₀} is within ρ₀ of θ_E (Lemma 2.3 for h_c = ι). θ_ref := dir L_{Q₀}, t_i := (direction of side i) − θ_ref for i ∈ Q₀. So |t_i − τ₀| ≤ 2ρ₀.

*Exceptional sides.* V̂ := the set of the i ∈ Q₀ with w < g₀ almost everywhere on (t_i − 1/√D, t_i + 1/√D). *|V̂| ≤ ε|Q₀| for small ρ₀.* Let 𝒪 be the union of all open intervals on which w < g₀ almost everywhere; w < g₀ almost everywhere on 𝒪. As g₀ ≤ w(τ₀) − ε, approximate continuity gives |𝒪 ∩ [τ₀ − 3ρ₀, τ₀ + 3ρ₀]| ≤ (ε/8)ρ₀ for small ρ₀. The intervals of the i ∈ V̂ lie in components of 𝒪 ∩ (τ₀ − 3ρ₀, τ₀ + 3ρ₀) of lengths ℓ′ ≥ 2/√D, and such a component contains t_i for at most Rℓ′ + 2.3√D + 2 ≤ 4Rℓ′ sides, as √D ≤ Rℓ′. So |V̂| ≤ 4R(ε/8)ρ₀ ≤ ε|Q₀|.

*Admissible runs.* 𝒬 := the set of the clean runs Q ⊂ Q₀ with |Q| ≥ N₀ and |dir L_Q − θ_ref| ≤ 4η/|Q|.
**(6.9)** *If Q ∈ 𝒬, Q′ ⊂ Q is clean, N₀ ≤ |Q′| ≤ ¾|Q|, and |dir L_{Q′} − dir L_Q| ≤ η/|Q′|, then Q′ ∈ 𝒬:* 4η/|Q| + η/|Q′| ≤ 4η/|Q′|.

*Bad runs.* Q ∈ 𝒬 is *bad* if cost(Q) ≤ (g₀ − 2ε)|Q| − |Q ∩ V̂|. Q₀ is bad: cost(Q₀) ≤ (g₀ − 4ε)|Q₀|. **Let Q\* = Q\*_n be a shortest bad run.** Q\* isn't contained in V̂, as cost ≥ 0 and g₀ < 1. Pass to a subsequence for which |Q\*|/√D_n has a limit in [0, ∞].

**(F) The limit is 0.** (|Q\*| may stay bounded.) The rim over Q\* is within o(1) of its chord. Let i ∈ Q\* ∖ V̂. There is τ ∈ 𝒢 with |τ − t_i| ≤ 1/√D and w(τ) ≥ g₀. The direction of the chord minus τ differs from θ_ref by ≤ C/√D, and dir L_{Q\*} by ≤ 4η/|Q\*|. As |Q\*| = o(√D), the difference is ≤ 10η/|Q\*|. So Lemma 6.2 with h_c = ι and ℓ = |Q\*| gives cost(Q\*) ≥ (g₀ − ε/8)|Q\*|: not bad.

**(H) The limit is λ ∈ (0, ∞).** Let t_n be as in Proposition 6.3 for Q\*. For i ∈ Q\* ∖ V̂: |t_i − t_n| ≤ (4λ + 10)/√D + 4η/|Q\*| ≤ B′/√D with B′ := 4λ + 10 + 8η/λ, for large n. Also |t_n − τ₀| ≤ 2ρ₀ + o(1) ≤ r. With B := B′ + 1 the interval t_i ± 1/√D lies in t_n ± B/√D, and w ≥ g₀ on a part of it of positive measure. So w̄ ≥ g₀, and Proposition 6.3 gives cost(Q\*) ≥ (g₀ − ε/4)|Q\*| for large n: not bad.

**(T) The limit is ∞.** Use Section 2.1 with H_n := |Q\*|. The scaled block (col(Q\*) down to depth 3ι|Q\*|) converges to a block G over an arc 𝓡 of length 1 of a circle of radius lim R/H_n ∈ [1/ρ₀, ∞], as |Q\*| ≤ |Q₀| = ρ₀R(1 + o(1)) (a segment if it is ∞). The setting of 3.3.3 holds with M = 1. Lengths below are scaled. We have m, m̄, J, classes. Let m̂ be the weak limit, on the closed block, of 1/H_n times the excess counted in cost(Q\*); so cost(Q\*)/|Q\*| → m̂(closed block), and m̂ ≥ m̄ on G ∪ 𝓡. **E_θ** := the class of L_{Q\*}; as in (6.3) it fills all but a share η of the strip of depths [ι, 2ι].

(T1) *Rim over any class: density of m̄ ≥ b, at almost every point.* Let E′ be a class. By C6 the direction of the sides at the scaled place u ∈ (0, 1) along Q\* is ϕ₀ − uH_n/R + O(1/√D), and 1/√D = o(H_n/R). It is monotone and changes by ≤ 2ρ₀ in all. So for a subsequence (it may depend on E′; the claim speaks of m̄, of E′ and of its trace, which a further subsequence doesn't change) there is one place u′ such that for u ≠ u′ and large n its distance from θ_{E′}^n mod 60° is ≥ c|u − u′|H_n/R near u. By Lemma 2.3 (ii) dir L_{x,ρ}^n is within K/H_n = o(H_n/R) of θ_{E′}^n, as H_n² ≫ R. So ζ_n(ρ)·H_n ≥ c|u − u′|H_n²/R → ∞ for small ρ: (3.9), for every h_c = 1/j, j ≥ 8. Proposition 3.11 applies.

(T2) *Below almost every rim point x without the trace E_θ the radial segment down to depth 3ι meets J.* Otherwise, by the theorem on slices of sets of finite perimeter (in polar coordinates on the block, for each of the countably many classes), a set of positive length of rim points without the trace E_θ has radial segments that lie, up to length 0, in one class each. This class is E_θ at almost none of them: if E_θ filled almost all of the segments below a set of positive length, it would have the trace at each density point of that set. So there are a class E′ ≠ E_θ and a set X₁ of rim points of positive length such that E′ contains almost all of the segments below X₁. For all levels in [ι, 2ι] but a set of measure ≤ Cηι the class E_θ has positive length on the level. On each such level both E_θ and E′ have positive length, so (for almost every level) the level meets J. So H¹(J ∩ {depths in [ι, 2ι]}) ≥ (1 − Cη)ι, and by Proposition 3.10 the excess there is ≥ bι/2 > ϑ in the limit: Q\* isn't clean.
Let 𝒦₀ be the set of the rim points with trace E_θ, 𝒦₀^c the rest. By (T1), (T2), Proposition 3.10, and since the projection along the radii from depth ≤ 3ι to the rim lengthens by a factor ≤ 1 + 4ιρ₀:

 *m̄ of the columns over any relatively open rim set X₂ is ≥ (2 − ι)b·|X₂ ∩ 𝒦₀^c|.*  (6.10)

(T3) *Short runs.* For almost every x ∈ 𝒦₀ and ρ ≤ ρ(x) the run Q′ of scaled length ρ round x is, for large n, in 𝒬, shorter than Q\*, so not bad. For it is clean, as m(B(x, r) ∩ G) = o(r) at almost every rim point x and the part of its column at depths in [ιρ/2, 3ιρ] is a compact part of G inside B(x, ρ); by Lemma 2.3 with h_c = ι and (6.1), L_{Q′} and L_{x,ρ} differ by ≤ η/(2|Q′|), and dir L_{x,ρ} differs from dir L_{Q\*} by ≤ C(x, ρ)/H_n with ρ·C(x, ρ) → 0; so |dir L_{Q′} − dir L_{Q\*}| ≤ η/|Q′|, and (6.9) applies. |Q′| ≥ N₀ as H_n → ∞.
Let δ′ > 0. By Vitali finitely many disjoint such runs Q′_j cover 𝒦₀ up to length δ′ and meet 𝒦₀^c in length ≤ δ′. The columns of the Q′_j are disjoint parts of that of Q\*, and the columns over the rest of the rim are over a relatively open set. So, by weak convergence for this rest,

 cost(Q\*)/|Q\*| ≥ Σ_jcost(Q′_j)/|Q\*| + (2 − ι)b(|𝒦₀^c| − δ′) − o(1) as n → ∞.  (6.11)

And cost(Q′_j) > (g₀ − 2ε)|Q′_j| − |Q′_j ∩ V̂|, for every large n. *(Both are used at the same n: the shares |Q′_j ∩ V̂|/|Q\*| may change with n, so lower limits can't be taken term by term.)*

*Case 1: |𝒦₀^c| > 0*, a number that doesn't depend on δ′. (2 − ι)b ≥ .4067 > √3·b + .05 > g₀ + .05. So cost(Q\*)/|Q\*| ≥ (g₀ − 2ε)(1 − 2δ′) + .05|𝒦₀^c| − δ′ − |Q\* ∩ V̂|/|Q\*| − o(1). For δ′ small this says that Q\* isn't bad.
*Case 2: |𝒦₀^c| = 0 and m₁ := m̂(closed block ∖ closed rim) > 0.* Choose all ρ_j so small that the part of the block at depths > 4ι·max ρ_j has m̂-mass ≥ m₁/2 in its interior relative to the block. For each n this part is counted in cost(Q\*) and in no cost(Q′_j), and by weak convergence for this part alone its excess is ≥ (m₁/2 − o(1))|Q\*|. Add it, at the same n, to the inequalities of the Q′_j. So cost(Q\*)/|Q\*| ≥ (g₀ − 2ε)(1 − δ′) + m₁/2 − |Q\* ∩ V̂|/|Q\*| − o(1): not bad for small δ′.
*Case 3: m̂ is carried by the closed rim.* Then the depths [ι/8, 3ι] have excess o(|Q\*|). Cut Q\* into two halves Q′, Q″ (lengths ≤ ¾|Q\*|; if |Q\*| is odd they differ by one side, and the strip of the shorter one begins ι/2 above the depth ι|Q\*|/2, which brings in O(|Q\*|) points and sites). Both are clean for large n. By D3′, for a chain of disks at depths in [ι/2, 2ι]|Q\*| over Q\*, one unit lattice fits the strips of Q\*, Q′ and Q″ together up to o(1); so by (6.1) L_{Q′} and L_{Q\*} differ by ≤ η/(2|Q′|) + η/(2|Q\*|) ≤ η/|Q′|; the same for Q″. By (6.9) both are in 𝒬; both are shorter than Q\*, so not bad. Add their two inequalities: cost(Q\*) ≥ cost(Q′) + cost(Q″) > (g₀ − 2ε)|Q\*| − |Q\* ∩ V̂|: not bad.

In every case Q\* isn't bad, a contradiction. ∎ (Theorem 6.1)

Self-check. *Units:* cost(Q)/|Q| is an excess per side; m̄ in units of H_n.
*Order:* λ and B enter only through how small ρ (Lemma 2.3) and how large n must be; r, ϑ, N₀ don't depend on them.
*Where minimal optimality enters:* C3 (admissible triangles, ex ≥ 0) and C6, C7.
Exists: "the nearest point of ∂F over Q" (Lemma 6.2): U₀ ends 2h_cℓ + 30 before the ends of the chord; "the moved column of a copy": defined with the copy; "the angle ψ at a corner" (Lemma 6.4): d_1, d_2 are independent, or 90° with one term; "a shortest bad run": finitely many runs, Q₀ is one; "the class E_θ": (6.3); "the level s": an average; "the place u′": a monotone function; "the vector v₁": 𝒦 compact; "L_Q": (6.1), one is chosen. Cases at a boundary: ν_1′ = e_y (one term, no corners); a step shorter than s (its two corners' copies are kept apart along d_1); ψ near 0° (s is large, but fixed before M₀); ψ near 180° (s stays ≤ C(ℓ_1 + ℓ_2 + R₂), C absolute); |Q\*| = N₀ (case (F)); limit 0 with |Q\*| → ∞ (case (F)); t_i ± 1/√D with w ≥ g₀ on a null set only (then i ∈ V̂); m₀ ≤ 0; E_p missing; a run with 𝒦₀ of length 0 (case 1, no short runs needed); infinitely many classes (absolute convergence by Σ perimeters).

---

# 7. The four facts about μ

For a sequence of hoops as in Section 2.5 we have, with b = .2044, F° = .3540, and w from Section 4:

- **(7.1)** μ(closed disk) ≥ ∫_0^{2π}a dα + b·H¹(J), and a ≥ b almost everywhere (Corollary 3.12).
- **(7.2)** a(α) ≥ min(w(τ(α)), F°) at almost every α (Theorem 6.1, F° < √3·b).
- **(7.3)** μ(closed disk) ≤ 2π·w̄, w̄ the mean of w (Corollary 5.2).
- **(7.4)** μ(closed disk) ≤ ∫_{K_E}a dα + ∫_{[0,2π)∖K_E}w(τ_E(α))dα for every class E (Theorem 5.1 with K = K_E).

All four speak of the same subsequence, the same measure μ, the same fine classes (Proposition 2.1 at H_n = R_n), and the same function w. Put

 Â := max(b, min(w, F°)), M := the mean of Â over Θ.

Â is measurable (Lemma 4.4), b ≤ Â ≤ F°, and by (7.1), (7.2) and (2.7) **a(α) ≥ Â(τ(α)) for almost every α.**  (7.5)
By (4.11) w − Â ≤ (f° − F°)⁺ at almost every tilt; so w̄ ≤ M + η with η = .01272 from (4.10).

# 8. One class

Source: `RELAYR:COUNT` with the repair of sk286, `SEAM:LEMD`, `SEAM:THM-B`, `seam/L4_THEOREM.md`.

> **Theorem 8.1.** For the hoops of Section 2.5 H¹(J) = 0. So exactly one class E has positive area, it fills the disk up to area 0, and K_E is the whole circle up to length 0.

## 8.1 What showing good tilts costs in boundary

Let P = π/3 (radians), κ ≤ .154657 as in Lemma 4.10 for Â, and ω := the supremum of |∫_W(M − Â)| over the arcs W of Θ. So (F° − b)² + ω² ≤ κ². (Lemma 4.10 bounds ∫_W from above; the integral over the complementary arc is its negative.)

> **Lemma 8.2.** ∫_0^{2π}(M − Â(τ(α)))dα ≤ κ·H¹(J).

*Proof.* *One function for each direction.* Let Ψ be a primitive of M − Â on Θ; it exists because M is the mean over all of Θ. |Ψ(s) − Ψ(t)| ≤ ω for all s, t. For θ ∈ Θ let ψ_θ(re(α)) := rΨ(α + π/2 − θ), ψ_θ(0) := 0, a Lipschitz function on ℝ²: its gradient in the polar frame is (Ψ, Ψ′)(α + π/2 − θ), bounded by one Λ for all θ. For two directions θ, θ′ the gradient of ψ_θ − ψ_{θ′} is (Ψ(s) − Ψ(t), Â(t) − Â(s)) with s = α + π/2 − θ, t = α + π/2 − θ′. So |∇(ψ_θ − ψ_{θ′})| ≤ √(ω² + (F° − b)²) ≤ κ almost everywhere.
*Smoothing.* Let ψ^ε be ψ averaged over disks of radius ε with a smooth weight ≥ 0 of integral 1. It is smooth, and |∇ψ_θ^ε| ≤ Λ, |∇(ψ_θ^ε − ψ_{θ′}^ε)| ≤ κ hold at every point.
*Gauss–Green.* Each class E has finite perimeter in ℝ²; its reduced boundary is, up to length 0, ∂\*E ∩ 𝔹 and the arc set {e(α) : α ∈ K_E} (Lemma 2.2). ∇ψ^ε turned by −90° has divergence 0. Its flux through a boundary element with outer normal ν is the derivative of ψ^ε in the direction ν^⊥. So for ψ = ψ_{θ_E}

 ∫_{K_E}∂_αψ^ε_{θ_E}(e(α))dα + ∫_{∂\*E ∩ 𝔹}∂_{ν^⊥}ψ^ε_{θ_E}dH¹ = 0.

Add over all classes. This converges absolutely, as Σ_EPer(E; 𝔹) < ∞ (Proposition 2.1 (c)). At almost every point of J exactly two classes meet, with opposite normals (Lemma 2.2). So the terms on J join to one derivative of ψ^ε_{θ_E} − ψ^ε_{θ_{E′}}, and

 ∫_0^{2π}∂_αψ^ε_{θ(α)}(e(α))dα ≤ κH¹(J), θ(α) := θ_E for α ∈ K_E.

*ε → 0.* ∂_αψ_θ^ε(e(α₀)) is, up to an error ≤ CεΛ from the turn of the polar frame, a weighted mean of (M − Â)(α + π/2 − θ) over the ε-disk round e(α₀). It tends to (M − Â)(α₀ + π/2 − θ) at each Lebesgue point. There are countably many θ_E, so this holds for almost every α₀ with θ = θ(α₀), and everything is bounded by Λ + 1. Dominated convergence gives the claim, as τ(α) = α + π/2 − θ(α). ∎

*(Two classes with θ_E = θ_{E′} contribute 0 on their boundary. Without Σ Per < ∞ the lemma fails: disks of size 2^{−j} at distance 2^{−j} from the circle can hide every trace.)*

> **Lemma 8.3.** Let Ω ⊂ 𝔹 have finite perimeter in 𝔹, ℓ := H¹(∂\*Ω ∩ 𝔹), and let A_Ω be the set of the α at which Ω has the trace (Lemma 2.2 (b), read for the two sets Ω and 𝔹 ∖ Ω, for which its proof is the same), |A_Ω| ≤ π. Then |A_Ω|/√(1 + |A_Ω|²/4) ≤ ℓ. So if ℓ < 2, |A_Ω| ≤ ℓ/√(1 − ℓ²/4).

*Proof.* Let x := |A_Ω| and let g on the circle have g′ = 1 on A_Ω and g′ = −x/(2π − x) elsewhere. It is periodic, |g′| ≤ 1 as x ≤ π, and between two points it rises by ≤ x; so we may take |g| ≤ x/2. ψ(re(α)) := rg(α) has |∇ψ|² = g² + g′² ≤ 1 + x²/4. Smoothing, Gauss–Green on the one set Ω and ε → 0 as in the last proof give x = ∫_{A_Ω}g′ ≤ √(1 + x²/4)·ℓ. ∎

## 8.2 The count

Let λ := H¹(J) < ∞.

**The whole circle.** By (7.1), (7.5), (7.3):
 bλ + ∫_0^{2π}Â(τ(α))dα ≤ μ(closed disk) ≤ 2πw̄ ≤ 2π(M + η).
So bλ ≤ 2πη + ∫_0^{2π}(M − Â(τ(α)))dα ≤ 2πη + κλ by Lemma 8.2. As b − κ ≥ q = .04974,

 **qλ ≤ 2πη.**  (8.1)

**A class with more than half of the circle, if λ < 1.6871.** The function x ↦ x/√(1 + x²/4) =: H(x) is concave on [0, ∞) with H(0) = 0, so H(x) ≥ (x/π)H(π) for 0 ≤ x ≤ π, and H(π) = π/√(1 + π²/4) > 1.6871. Suppose |K_E| ≤ π for all E. By Lemma 8.3 and Lemma 2.2 (c), 2λ = Σ_EH¹(∂\*E ∩ 𝔹) ≥ Σ_EH(|K_E|) ≥ (H(π)/π)·Σ_E|K_E| = 2H(π), so λ ≥ H(π) > 1.6871. So if λ < 1.6871 there is a class E with |K_E| > π. Let S := [0, 2π) ∖ K_E. The set 𝔹 ∖ E has the trace on S up to length 0, its boundary in 𝔹 is ∂\*E ∩ 𝔹 ⊂ J, and |S| < π. By Lemma 8.3

 |S| ≤ λ/√(1 − λ²/4).  (8.2)

**The comparison that keeps E.** From (7.1) and (7.4): bλ + ∫_Sa dα ≤ ∫_Sw(τ_E(α))dα. (∫_{K_E}a is finite and is subtracted on both sides.) With (7.5)

 bλ ≤ ∫_S[w(τ_E(α)) − Â(τ(α))]dα = ∫_S(w − Â)(τ_E(α))dα + ∫_S[Â(τ_E(α)) − Â(τ(α))]dα.

On K_E τ = τ_E, so the last integral may be taken over the whole circle; there ∫Â(τ_E(α))dα = 2πM. So it is ∫_0^{2π}(M − Â(τ(α)))dα ≤ κλ. With (4.11):

 **qλ ≤ ∫_S(f° − F°)⁺(α − θ_E + π/2)dα.**  (8.3)

(8.1) is (4.13); (8.2) and (8.3) are (4.14) with θ = θ_E. **By Lemma 4.11 λ = 0.**

*The end.* Every class has perimeter 0 in the connected open disk 𝔹, so it is empty or everything, up to area 0. As the classes fill 𝔹, exactly one is everything. It has the trace at almost every point of the circle. ∎ (Theorem 8.1)

*Where the numbers are tight.* κ < b is needed for (8.1): .154657 against .2044. In Lemma 4.11 the slack of qλ at its worst place is ≥ .009.
Self-check. Exists: "the primitive Ψ": the mean is over all tilts; "the class with |K_E| > π": the sum over all classes; it is unique. Cases at a boundary: infinitely many classes; a class without trace (counts 0 on the circle, > 0 in λ); λ = 0 at the start (then nothing is to be shown but the last paragraph); two half disks (λ = 2 is excluded by (8.1), λ ≤ 1.607).

---

# 9. The contradiction

## 9.0 What is left to do

By Theorem 8.1 one class E fills the disk, and K_E is the whole circle up to length 0. As α runs once round the circle, the tilt τ_E(α) = α + 90° − θ_E takes every value six times. So for small x₂ > 0 the set of the α with d(τ_E(α), 30°) < x₂ has length 12x₂. On this set two bounds collide.

1. A rim of unit sides over a unit lattice at a tilt near 30° costs at least c_\* − ε per unit of length. Here c_\* is the least cost of a *flat row* of unit sides over a unit lattice at exactly 30° to it (Theorem G; Sections 9.4 to 9.9).
2. A flat wall over the same lattice, which needn't hold a unit row, costs less than c_\* by a fixed amount at every small tilt 30° + x, x ≠ 0 (Lemma X4; Section 9.1).

So the exchange of Section 5, used a second time, with the hoop's own rim kept everywhere except over this set, gives a contradiction (Section 9.10).

## 9.1 Walls near tilt 30°

Source: `CURVE:FREEWALL` (`data/erdos-99/hoop/curve/PROOF_A_EXCHANGE.md`), with the fixes of `data/erdos-99/hoop/curvereview/REVIEW_SK275.md`; the added rows of points in Lemma X2 from `CURVE:ROWS`; the straight form, Lemma X4, from `FLOOR30:GAIN`.

**What this section proves.** Explicit flat walls at the tilts 30° + x, x ≠ 0 small, whose cost per unit of length is at most U(c_\*) + o(1) as x → 0; and U(c_\*) < c_\*.

**What is used.** Section 4.1, and c_\* ≥ b, which is (9.1) below. It is proved in 9.7 (Lemma S2) from 9.4, 9.5, (9.0) and one claim in the proof of Lemma X2, none of which uses (9.1). So there is no circle.

**Constants.** h = √3/2, C0 := (√3 − 1)/4 = .18301…, c_\* as defined in 9.1.0, and
  **U(c) := c − (c − C0)².**
By (9.1) and (9.2) below, C0 < .2044 ≤ c_\* ≤ (3 − √3)/4 = C0 + (1 − √3/2) < C0 + .134. For C0 ≤ c ≤ C0 + ½, U(c) is the mean of min(C0 + g, c) over g ∈ [0, ½): with a = c − C0 the mean is 2(C0a + a²/2 + c(½ − a)) = c − a². So U(c_\*) < c_\*.

### 9.1.0 Chains, depth, and the cost of a wall

*Chain.* Γ = (v_0, …, v_N), N ≥ 1 unit sides s_i = v_i − v_{i−1}, run from left to right, at angles α_1 ≥ α_2 ≥ … ≥ α_N to e_x, all |α_i| ≤ .01. n_i = the unit normal of side i that points up; ℓ_i(z) = n_i·(v_i − z); F̂ = {z : ℓ_i(z) ≥ 0 for all i}; depth(z) = min_i ℓ_i(z), for every point z of the plane. *Under Γ* means x(v_0) ≤ x(z) ≤ x(v_N) and depth(z) ≥ 0. The *lateral lines* are x = x(v_0) and x = x(v_N). The *straight wall* is the case α_i = 0 for all i, with Γ on y = 0: then F̂ is the half plane y ≤ 0 and depth(z) = −y(z). (Below only the straight wall is used.)

*Two facts on depth.* It is 1-Lipschitz, as a least value of 1-Lipschitz functions. If z moves down by t ≥ 0, each ℓ_i grows by t cos α_i, so the depth grows by at least t·min cos α_i and at most t. In particular a point under Γ at vertical distance t from Γ has depth between t·min cos α_i and t.

*Paths.* Let Λ be a unit lattice. A *path* of Λ under Γ is a broken line B with corners at sites of Λ, all steps from left to right at angles ≤ 45° to e_x, that lies under Γ, starts at distance ≤ 2 from the left lateral line and ends at distance ≤ 2 from the right one. We continue it horizontally to the lateral lines. b = b(B) = the number of sites of Λ on B (on the broken line itself). (In 9.1 the letter b has this meaning; only in (9.1) and where (9.1) is quoted it is the floor .2044.) G(B) = the region under Γ and above B.

*Such paths exist.* If Λ has unit vectors u₁, u₂ at angles 30° + x and −30° + x to e_x, |x| ≤ .01, then for every t ≥ 3 there is a path of unit edges of Λ at depths in [t − 1.5, t + 1.5], from within 1 of one lateral line to within 1 of the other (N ≥ 2). Start at a site under Γ within 1/√3 of a point at depth t. To the right take the step u₁ if the depth is ≥ t and u₂ if not, to the left −u₂ if it is ≥ t and −u₁ if not, as long as the path stays under Γ. A step changes the depth by between .48 and .52, towards t, so the depth stays within 1.1 of t; its width is < .9, so the path ends within .9 of the lateral lines.

*Cost.* Let X ⊂ F̂ be 1-separated and let its points under Γ at depths ≥ t₀ be exactly the sites of Λ there. For a path B of Λ at depths ≥ t₀ put
  **κ_B(X) := area(G(B)) + (√3/4)(N − b) − (√3/2)·#{points of X in G(B), not on B}.**

> ◇ **Lemma X1 (change of the path).** *Let Λ have unit vectors at the angles 30° + x and −30° + x to e_x, |x| ≤ .01. If B and B′ are two paths of Λ at depths in [t₀, t], then |κ_B(X) − κ_{B′}(X)| ≤ C(t + 1), C absolute.*

*Proof.* Let N ≥ 5; for N ≤ 4 every term of κ_B(X) and κ_{B′}(X) is O(t + 1). It is enough to compare each of the two paths with a third one, at depths between t + 10 and t + 14. So let now B lie at depths in [t₀, t] and B′ at depths in [t + 10, t + 14]. Join the two left ends by a segment and the two right ends too. Each segment is ≤ 2 wide and ≥ 9 high, so it is steeper than all steps, and B, B′ and the two segments bound a simple polygon Q with corners at sites. The segments have length ≤ 2t + 20 and hold ≤ 2t + 21 sites each. Let i be the number of sites inside Q. By Pick's theorem (a simple polygon with corners at sites, i sites inside and β on its boundary has area (√3/2)(i + β/2 − 1)),
  area(Q) = (√3/4)(2i + b + b′) + O(t + 1).
G(B′) ∖ G(B) and Q differ by sets within 4 of the lateral lines, of area ≤ C(t + 1), which hold ≤ C(t + 1) points at mutual distances ≥ 1. The points of X in G(B′), not on B′, and not already counted for B, are the b sites on B and the i sites inside Q, up to C(t + 1). So
  κ_{B′}(X) − κ_B(X) = area(Q) − (√3/4)(b′ − b) − (√3/2)(b + i) + O(t + 1) = O(t + 1). ∎

*The cost and the excess.* If X contains v_0, …, v_N, then no other point of X lies on Γ (a point of a unit side is within ½ of an end). So the N + 1 rim points are counted in κ, and with i := the number of points of X in G(B) off Γ and off B we have κ_B(X) = area(G(B)) − (√3/4)(2i + N + b) − √3/2. On the straight wall let B be a path of unit edges at depths ≤ t, and let Y be a finite 1-separated set that has near G(B) the same points as X in the half plane y ≤ 0 (above the wall it may have others), with a Delaunay triangulation in which the sides of Γ and the edges of B are edges and the triangles between Γ and B are admissible. At each of the i points the angles of these triangles add up to 2π, at the points of Γ to π, and along B to πb + O(1). So, up to C(t + 1) for what happens at the two lateral lines, there are 2i + N + b of them, and
  κ_B(X) = Σ ex(T) + O(t + 1), the sum over the triangles between Γ and B with centroid between the lateral lines.  (9.0)

*The two least costs.* For the straight wall write κ(X; [a, a + N]) for the cost of X over the N sides from (a, 0) to (a + N, 0); by Lemma X1 its size to leading order in N does not depend on the path.
- For X as there let cost(X) := liminf_{N→∞} inf_a κ(X; [a, a + N])/N, the lower limit over all stretches whose length tends to ∞ (as in 4.1; a path there may also use the third unit vector, which is nearly vertical here; by Lemma 4.1 (b) and Lemma X1 the paths change nothing; only tilts near 30° occur in this section).
- A *rim structure at exactly 30°* is a 1-separated set P ⊂ {y ≤ 0} that contains the row ℤ × {0} and equals, from some depth on, a unit lattice with rows at exactly 30° to e_x. **c_\*** is the infimum of cost(P) over all of them. (The sources call it e(30°).)
- w(τ) is the infimum of cost(X) over all 1-separated X ⊂ {y ≤ 0} that equal, from some depth on, a unit lattice with a row at angle τ to e_x. No row on y = 0 is asked for.

**(9.1)** c_\* ≥ b = .2044 > C0. *Proof:* Lemma S2 in 9.7.
**(9.2)** c_\* ≤ (3 − √3)/4 < .3170. *Proof.* Let M be the unit lattice with rows at 30°, 90° and 150° to e_x. Its sites lie on horizontal lines ½ apart, √3 apart on each line. Put one line at depth 1 and take all sites at depth ≥ 1 and the row ℤ × {0}: a 1-separated set. Take B = the line at depth 1. Per unit of length the area is 1, there are 1/√3 sites on B and one point above B. So the cost is 1 + √3/4 − 1/4 − √3/2 = (3 − √3)/4. ∎
In the same way *the sites of M at depth ≥ g, the first line at depth g ≥ 0, cost C0 + g:* with B on that line, g + √3/4 − 1/4.

### 9.1.1 The straight wall

> **Lemma X2 (rim structures at every height).** *Let 0 < η < 1/200. There are numbers T_S ≥ 1 and J ∈ ℕ, sets P^0, …, P^J, and an infinite set 𝒩 ⊂ ℕ, all depending on η only, such that each P^j is a 1-separated set in {y ≤ 0}, contains ℤ × {0}, and equals at depths ≥ T_S + jh a unit lattice M^j with rows at exactly 30° to e_x, and*
> *(a) for every N₁ ∈ 𝒩 there is an integer a with κ(P^j; [a, a + N₁]) ≤ (c_\* + 2η)N₁ + C(T_S + J + 1) for all j, C absolute;*
> *(b) for every unit lattice M with rows at exactly 30° to e_x there are j ≤ J, r and t with |r| ≤ √3/2, |t| ≤ η and M^j + re_x = M + te_y.*

*Proof.* By the definition of c_\* there is a set P^0 as in the definition with cost(P^0) ≤ c_\* + η. So for infinitely many N₁ there is a stretch of length N₁ (up to 1) on which P^0 costs ≤ (c_\* + 2η)N₁; moving its ends to integers costs O(T_S + 1). T_S and 𝒩 are chosen with P^0. For j ≥ 1 put j rows of the wall's own unit lattice on top of P^0:
  P^j := {(m + i/2, −ih) : m ∈ ℤ, 0 ≤ i < j} ∪ (P^0 + (ι_j, −jh)), ι_j = 0 for j even, ½ for j odd.
*P^j is 1-separated.* The new points together with the row of the lowered P^0 are part of one unit lattice. The new rows with i ≤ j − 2 are ≥ 2h > 1 above all of the lowered P^0. For the row i = j − 1 the claim is this. *Let P ⊂ {y ≤ 0} be 1-separated with ℤ × {0} ⊂ P. Then every point of P is at distance ≥ 1 from every (m + ½, h).* Take m = 0, a = (½, h), and suppose z = (x, y) ∈ P has |z − a| < 1. This says x² + y² < x + 2hy ≤ x, as y ≤ 0; so 0 < x, and in the same way (mirror image in x = ½) (1 − x)² + y² < 1 − x. One of x, 1 − x is ≤ ½. So z is at distance < 1 from (0, 0) or from (1, 0), hence equal to that point. But both have distance exactly 1 from a: a contradiction.
*(a)* An added row brings the area hN₁ and N₁ + O(1) points, and (√3/2)N₁ = hN₁. So it costs O(1). The shift by ½ changes the cost by O(T_S + J + 1).
*(b)* The horizontal lines of M^j are ½ apart and lie at the depths of those of M^0 plus jh, modulo ½. Modulo ½ the numbers jh, j ≥ 0, come within η of every real number, with j ≤ J(η). *Proof:* 2jh = j√3; let m ≥ 1/(2η). Two of the m + 1 numbers j√3, 0 ≤ j ≤ m, are within 1/m of each other modulo 1; so for some 1 ≤ q ≤ m, q√3 ≡ ϱ modulo 1 with |ϱ| ≤ 1/m, and ϱ ≠ 0 as √3 is irrational. The multiples iq√3, 0 ≤ i ≤ 1/|ϱ| + 1, go once round ℝ/ℤ in steps ≤ 1/m ≤ 2η. Halve. So for some j ≤ J the lines of M^j lie within η of those of M, all by the same t. M^j and M have the same three row directions, 30°, 90°, 150°, so they are translates of each other; once a line lies on a line, a slide by |r| ≤ √3/2 brings sites to sites. ∎

The next lemma builds the wall over one block. It is used for the stretches of a straight wall. (The lemma allows c a small angle to e_x, and a length a little below N₁; that isn't needed here.)

> ◇ **Lemma X3 (one block).** *There is an absolute C_X such that for every η ∈ (0, 1/200) there are T₂ ≥ 10 and an integer N₁ ≥ T₂/η, depending on η only, with the following property. Let c be a segment of length ℓ ∈ [N₁ − η, N₁] from p to q, from left to right, at an angle ≤ η/(8N₁) to e_x; n its unit normal pointing up; d(z) := n·(p − z) the* chord depth*; and call {z : x(p) ≤ x(z) < x(q)} its* column*. Let L° be a unit lattice whose rows make the angle 30° + x with c, |x| ≤ η/(4N₁). Let ρ be the rotation by ∓x about a site o of L° nearest to the midpoint of c for which 𝔏 := ρL° has rows at exactly 30° to c; write s♭ = ρ(s). The lines of 𝔏 parallel to c are ½ apart; let g ∈ [3η, 3η + ½) be the least chord depth ≥ 3η of such a line, and d_B ∈ [T₂ + 3, T₂ + 7/2) the one in that range. Then there is a 1-separated set Y in the column with:*
> *(1) d ≥ 2η on Y;*
> *(2) every point of Y with d ≥ T₂ is a site of L°, and every site of L° in the column with d ≥ T₂ + 2 is in Y;*
> *(3) a point of Y with d < T₂ + 2 is at distance ≥ .55 from both lines x = x(p), x = x(q); a point of Y that is not a site of L° has d < T₂ − ½;*
> *(4) let b be the number of sites s of L° in the column with d(s♭) = d_B, and m(Y) the number of points of Y that are not sites s of L° with d(s♭) ≥ d_B. Then*
>   N₁d_B + (√3/4)(N₁ − b) − (√3/2)m(Y) ≤ (min(C0 + g, c_\*) + C_Xη)N₁.

*Proof.* **Choice of T₂ and N₁.** Take T_S, J, P^j, 𝒩 from Lemma X2 for η. T₂ := T_S + Jh + 10, N₁ := the least element of 𝒩 that is ≥ T₂/η. So N₁ ≥ 200T₂. O(·) has absolute constants; T₂ ≤ ηN₁.

**The rotation.** |o − midpoint| ≤ 1/√3. For z in the column with −1 ≤ d(z) ≤ T₂ + 5 we have |z − o| ≤ N₁/2 + T₂ + 7 ≤ 2N₁, so
  |ρ(z) − z| ≤ 2N₁|x| ≤ η/2.  (9.3)
For any z of the column d(ρ(z)) differs from d(o) + (d(z) − d(o))cos x by at most (N₁ + |d(z) − d(o)|)|x| (the end lines of the column make an angle ≤ η/(8N₁) with n). So d(z) > T₂ + 5 gives d(ρ(z)) > T₂ + 4, and d(z) < −1 gives d(ρ(z)) < 0. The lines of 𝔏 parallel to c carry sites √3 apart. Each is the image of a line of L° at the angle |x| to c, so its preimage has N₁/√3 + O(1) sites in the column. In particular **b = N₁/√3 + O(1)**.

**Choice (i), the bare lattice.** Y₀ := {s ∈ L° in the column : d(s♭) ≥ g}. By (9.3) d ≥ 3η − η/2 on Y₀.

**Choice (ii), a rim structure.** Lay the plane of Lemma X2 so that its wall y = 0 falls on the line at chord depth 2η, e_x on the direction of c, the point (a, 0) beside p, a = a(N₁) from (a) of that lemma. By (b) there, for M = 𝔏 raised by 4η, some P^j, slid along the wall by |r| ≤ √3/2, becomes a set P whose lattice is
  M_P = 𝔏 + (4η + t)n, |t| ≤ η.
P = M_P at chord depths ≥ 2η + T_S + Jh, so at all depths ≥ T₂ − 9. The *cut* is the line at depth T₂ − 1 for 𝔏:
  Y₀ := {z ∈ P in the column : d(z) < T₂ − 1 − 4η − t} ∪ {s ∈ L° in the column : d(s♭) ≥ T₂ − 1}.
Here 4η + t ∈ [3η, 5η]. The first part has d ≥ 2η, the second d ≥ T₂ − 1 − η.
*Distances.* Within P, within L°: ≥ 1. Let z be in the first part and s̃ in the second. If d(z) < T₂ − 3, then |z − s̃| > 1. If not, z = m + (4η + t)n with m ∈ 𝔏 and d(m) < T₂ − 1 ≤ d(s̃♭). So v := m − s̃♭ is a vector of 𝔏 with v·n > 0. If d(s̃) > T₂ + 5, then |z − s̃| > 1. If not, (9.3) gives
  z − s̃ = v + 4ηn + (error of length ≤ η + η/2).
*If |v| = 1,* then v makes one of the angles 30°, 90°, 150° with c, so v·n ≥ ½ and |v + 4ηn|² ≥ 1 + 4η + 16η² ≥ (1 + 2η)². So |z − s̃| ≥ 1 + 2η − 1.5η > 1. *If |v| ≠ 1,* then |v| ≥ √3, |v + 4ηn| ≥ √3 as v·n > 0, and |z − s̃| > 1.

**Which choice, and the strips.** Take choice (i) if C0 + g < c_\*, else choice (ii). Y := Y₀ without its points with d < T₂ + 2 at distance < .55 from the line x = x(p) or x = x(q). These are O(T₂) points. (1), (2) and (3) hold: for (2), a site of L° with T₂ ≤ d(s) ≤ T₂ + 5 has d(s♭) ≥ T₂ − η/2, one with d(s) > T₂ + 5 has d(s♭) > T₂ + 4; both are ≥ T₂ − 1 and ≥ g. In choice (ii) the points of the first part have d < T₂ − 1.

**(4) for choice (i).** Between depth g and d_B, d_B left out, there are j = 2(d_B − g) ≤ 2T₂ + 7 lines of 𝔏, each with N₁/√3 + O(1) preimages in the column. So m(Y) = jN₁/√3 + O(T₂), and the left side of (4) is
  N₁(g + j/2) + (√3/4)N₁ − N₁/4 − jN₁/2 + O(T₂) = (C0 + g)N₁ + O(ηN₁).

**(4) for choice (ii).** Let κ_P be the cost of P over the stretch of the line at chord depth 2η of length N₁ from beside p, with the path on the line of M_P at chord depth d_B − 4η − t. It lies d_B − 6η − t below the wall of P, and carries N₁/√3 + O(1) sites. With m_P := the number of points of P over this stretch and above this line,
  κ_P = N₁(d_B − 6η − t) + (√3/4)(N₁ − b) − (√3/2)m_P + O(T₂).
κ_P is the cost of P^j over a window of N₁ sides up to a shift by ≤ 2, so by Lemmas X2(a) and X1 κ_P ≤ (c_\* + 2η)N₁ + O(T₂). And m(Y) = m_P + O(T₂): the kept points of P are common to both; the sites s of L° with T₂ − 1 ≤ d(s♭) < d_B correspond to the sites s♭ + (4η + t)n of M_P with chord depth in [T₂ − 1 − 4η − t, d_B − 4η − t), and only pairs within 1 of the ends of the column can differ in being counted. So the left side of (4) is κ_P + (6η + t)N₁ + O(T₂) ≤ (c_\* + O(η))N₁.
As choice (ii) is taken only if min(C0 + g, c_\*) = c_\*, (4) holds in both cases. ∎

> **Lemma X4 (walls near 30°, the flat form).** *There is an absolute C_F such that for every η ∈ (0, 1/200) there is δ₁ > 0 with: for 0 < |x| ≤ δ₁ and every unit lattice L° with a row at angle 30° + x to e_x, in any position, there is a 1-separated X ⊂ {y ≤ −2η} that equals L° from some depth on, with limsup_{N→∞} κ(X; [0, N])/N ≤ U(c_\*) + C_Fη. Hence*
>   **limsup_{x→0, x≠0} w(30° + x) ≤ U(c_\*).**

*Proof.* Take T₂, N₁ from Lemma X3, δ₁ := η/(4N₁). Cut y = 0 into the segments c_β from (βN₁, 0) to ((β + 1)N₁, 0), β ∈ ℤ. Lemma X3 applies to each, with ℓ = N₁; the angle of L° to c_β is 30° + x for all β, and g_β, Y_β are the g and Y of that block. X := ⋃_β Y_β.

*X is a wall.* All points have depth ≥ 2η. At depths ≥ T₂ + 2, X = L°. Let z ∈ Y_β, z′ ∈ Y_{β′}, β < β′. If both have depth < T₂ + 2, their abscissas differ by ≥ 1.1. If both are sites of L°, |z − z′| ≥ 1. Else one of them has depth ≥ T₂ + 2 and the other, no site of L°, depth < T₂ − ½. So X is 1-separated.

*Its cost.* The sites s of L° over c_β with s♭ at depth d_B (of that block) lie on one line of L°, √3 apart. Join them in their order, and join the last one of c_β to the first one of c_{β+1} by a segment. The two sites joined lie on different sides of the common end line, at depths in [T₂ + 3 − η, T₂ + 7/2 + η], and are ≥ 1 and ≤ 5 apart; so the segment makes an angle < 45° with e_x and holds ≤ 6 sites. This gives a path B at depths where X = L°. Over c_β the region above B has area ≤ N₁d_B + ηN₁ + C, by (9.3); it holds at least m(Y_β) − C points of X off B; and B has at least b sites there. By (4) the block adds at most (min(C0 + g_β, c_\*) + C_Xη)N₁ + ηN₁ + C to the cost. As N₁ ≥ 1/η, over B₁ blocks
  κ(X; [0, B₁N₁]) ≤ Σ_{β<B₁} min(C0 + g_β, c_\*)N₁ + CηB₁N₁ + C(T₂ + 1).  (9.4)

*The mean over the gap.* Let n\* be the unit normal, pointing up, of the lines of L° that make the angle |x| with e_x; they are ½ apart. For real s let g(s) ∈ [0, ½) be the distance along n\* from z = (s, 0) down to the nearest of these lines at or below it. Let z lie in c_β. ρ takes these lines to the lines of 𝔏 parallel to c_β, and |ρ(z) − z| ≤ η/2 by (9.3). So the distance from z to a line of the family equals that from ρ(z) to its image, and
  g(s) ≡ g_β + r modulo ½, with some |r| ≤ η.  (9.5)
Define f on [0, ½): f(γ) := min(C0 + γ, c_\*) for 4η ≤ γ ≤ ½ − 4η, and f(γ) := c_\* else. Then **min(C0 + g_β, c_\*) ≤ f(g(s)) + η for every s with (s, 0) in c_β:** clear if f(g(s)) = c_\*; else g(s) − r lies in [3η, ½ − 3η] ⊂ [3η, 3η + ½), as g_β does, and both agree modulo ½, so g_β = g(s) − r. The mean f̄ of f is ≤ U(c_\*) + 2·8η·(c_\* − C0) ≤ U(c_\*) + 3η, by c_\* − C0 < .134.
Hence the sum in (9.4) is ≤ ∫₀^{B₁N₁} f(g(s))ds + ηB₁N₁. For z = (s, 0) the number n\*·z is linear in s with slope ± sin|x| ≠ 0, so g(s) runs through [0, ½) with constant speed again and again, and the integral is (f̄ + o(1))B₁N₁ as B₁ → ∞. So the limsup of κ/N is ≤ U(c_\*) + Cη. (Windows whose length is no multiple of N₁ change κ by O_η(1).)
The last claim: w(30° + x) ≤ U(c_\*) + C_Fη for 0 < |x| ≤ δ₁(η), and η was arbitrary. ∎

*Where x ≠ 0 is used:* at x = 0 the gap g(s) stands still and the wall costs min(C0 + g, c_\*) at its one gap g; nothing is averaged.

Self-check of 9.1. Units: κ is an area, one point is worth √3/2. Exists: *P^0, T_S, 𝒩* (X2): c_\* is an infimum of lower limits; *j ≤ J*: √3 is irrational; *N₁* (X3): 𝒩 is infinite; *the site o*: any one if several; *the lines at depths g and d_B*: the lines are ½ apart. Cases at a boundary: C0 + g_β = c_\* exactly (choice (ii); both cost c_\*); g_β ≥ ½ (then C0 + g_β > c_\*, choice (ii)); x = 0 (left out; the gain needs x ≠ 0).

(Sections 9.1.2 to 9.1.4, 9.2 and 9.3 of the second version, with its Theorems 9.1 and 9.2, Lemmas X5 to X7 and formulas (9.6) to (9.10), are gone. Sections 9.4 to 9.11 take their place; these numbers aren't used again.)

## 9.4 Boxes

Source of 9.4 to 9.10: the draft `data/erdos-99/hoop/gainreview/frozen/GAIN30.md` with the repairs of its reader (`gainreview/REVIEW_SK293.md`; `GAINR:BOX`, `GAINR:CSTAR`, `GAINR:RIM`, `GAINR:END`), written out anew.

**The aim** is Theorem G in 9.9: over a lattice at a tilt *near* 30° the *bent* rim of a hoop costs at least c_\* − ε per unit of length. By the definition of c_\* this is true for a straight row over a lattice at *exactly* 30°. The method is that of 6.7, a shortest bad piece. It is used twice: first for boxes inside a set (Proposition B), then for runs of the rim (Section 9.9). In a box the row is replaced by its lattice: at the top of the box lies a lattice of direction 0, at the bottom one of direction 30° + x, and the boundary between the two may run as it likes.

**Constants.** Let ι ∈ (0, 1/100], **ϑ := ιb/16**, η ∈ (0, 1/100) and **η₂ := c₁ιη**. Here c₁ is the absolute constant of 6.1; we take it, there and here, also ≤ σ_a (Theorem D5) and so small as step (e) of 9.8 asks. So η₂ ≤ c₁/10⁴.

**Boxes.** Let Y be a finite 1-separated set in the plane with a Delaunay triangulation, and let x be a real number, |x| ≤ 1/100. A *box* of length ℓ in an orthonormal frame is a set

 B = [a, a + ℓ) × [c, c′) in the coordinates of this frame, with 4ιℓ ≤ c′ − c ≤ 200ℓ.

The directions of lattices are read in the frame: the first axis has the direction 0. The *collars* B⁺ and B⁻ are the parts of B of height ιℓ at its top and at its bottom. e(B) := Σ ex(T) over the triangles T with centroid in B. The box is **good for (η, x)** if
- (G1) the triangles that meet the 10-neighbourhood of B are admissible, and they cover it;
- (G2) the triangles with centroid in B⁺ have total excess ≤ ϑℓ, and so have those with centroid in B⁻;
- (G3) a unit lattice L⁺ with a direction within 4η/ℓ of 0 fits Y on B⁺ up to η₂ with misfit ≤ η₂ι²ℓ², and a unit lattice L⁻ with a direction within 4η/ℓ of 30° + x fits Y on B⁻ up to η₂ with misfit ≤ η₂ι²ℓ².

> ◇ **Proposition B.** *Let ι ∈ (0, 1/100] and ε, η ∈ (0, 1/100). There are N₀ and x_B ∈ (0, 1/100], depending on ι, ε, η only, such that e(B) > (c_\* − ε)ℓ for every Y, every x with |x| ≤ x_B and every box B in Y of length ℓ ≥ N₀ that is good for (η, x).*

ι, ε, η are fixed from here to the end of 9.8. A good box with e(B) ≤ (c_\* − ε)ℓ is called **bad**.

## 9.5 Limits of good boxes

**Setting.** Let ℓ_n → ∞, |x_n| ≤ 1/100, and let B_n be a box of length ℓ_n in a set Y_n, good for (η, x_n), with e(B_n) ≤ ℓ_n. Take the frame of B_n with its lower left corner at 0. So B_n = [0, ℓ_n) × [0, H̄_nℓ_n) with 4ι ≤ H̄_n ≤ 200, and for a subsequence H̄_n → H̄. Put G := (0, 1) × (0, H̄) and B̄ := [0, 1] × [0, H̄]. Lengths are scaled by 1/ℓ_n unless they are called unscaled.

Section 2.1 applies with H_n = ℓ_n, this frame, and M = 1: for a compact set K ⊂ G and large n the triangles that meet ℓ_nK are admissible and cover it by (G1), and their centroids, which are within 2 of ℓ_nK, lie in B_n. So along a subsequence we have the measure m on G, the classes of Proposition 2.1, J, and all of 2.2 to 2.4 and Proposition 3.10. (G is a Lipschitz domain.) Pass to a further subsequence for which the measures (1/ℓ_n)Σ ex(T)·(unit mass at the scaled centroid of T), summed over the triangles with centroid in B_n, converge weakly to a measure m̂ on B̄. Then m̂ = m on G, and

 m̂(B̄) = lim e(B_n)/ℓ_n.  (9.11)

Pass to a further subsequence for which, for every class E, the numbers ℓ_n·d(θ_E^n, 0) and ℓ_n·d(θ_E^n, 30° + x_n) have limits in [0, ∞]. **E_P** := the class for which the first limit is finite, **E_L** := the class for which the second one is. By Proposition 2.1 (a) there is at most one of each, and E_P ≠ E_L because 30° + x_n stays away from 0 mod 60°. (E_P belongs to the upper lattice, E_L to the lower one.) Let 𝒞⁺ := (0, 1) × (H̄ − ι, H̄) and 𝒞⁻ := (0, 1) × (0, ι) be the open collars of G. They have area ι, and 𝒞⁺ lies above 𝒞⁻.

**(a)** *E_P exists and fills 𝒞⁺ but for an area ≤ ι/16; E_L exists and fills 𝒞⁻ but for an area ≤ ι/16.*
By Proposition 2.1 (b) and Vitali's theorem there are finitely many disjoint closed disks B(y_l, s_l) ⊂ 𝒞⁺ with rational data that cover 𝒞⁺ but for an area ι/100, each of them as in Proposition 2.1 (b) for a point z of density 1 of a class E(l), |z − y_l| ≤ s_l/4, and filled by E(l) but for a share 1/100. For large n the lattice L_n(B(y_l, s_l)) fits Y_n there up to σ₁ ≤ σ_a with share 1/1000, and its direction is within C_l/ℓ_n of θ_{E(l)}^n. For large n the disks lie, unscaled, in the collar B_n⁺, where L⁺ = L_n⁺ fits up to η₂ with misfit ≤ η₂ι²ℓ_n². So the disks on which its misfit is > (s_lℓ_n)²/100, for the points or for the sites, have Σs_l² ≤ 200η₂ι² and total area ≤ 200πη₂ι² ≤ ι/100. As there are finitely many disks, these exceptional ones are the same for all n of a subsequence. On the others Theorem D5 says that the directions of L_n⁺ and of L_n(B(y_l, s_l)) differ by ≤ C/(s_lℓ_n). So θ_{E(l)}^n is within C_l′/ℓ_n of 0, and E(l) = E_P. What E_P leaves out of 𝒞⁺ has area ≤ 3ι/100. In the same way for 𝒞⁻, with L_n⁻ and 30° + x_n.

**(b)** *H¹(J ∩ 𝒞⁺) ≤ ι/16 and H¹(J ∩ 𝒞⁻) ≤ ι/16.* By (G2) m(K) ≤ ϑ for every compact K ⊂ 𝒞⁺: it lies in the interior of a larger one, whose triangles have, for large n, their centroids in B_n⁺. So m(𝒞⁺) ≤ ϑ, and Proposition 3.10 gives H¹(J ∩ 𝒞⁺) ≤ ϑ/b = ι/16. The same for 𝒞⁻.

**(c) Slices.** For 0 < s < 1 let V_s := {s} × (0, H̄). *For almost every s there are finitely many points on V_s, the* crossings, *that cut it into open intervals, each of which lies in one class up to length 0, neighbouring ones in different classes. Each crossing q is a point of J at which Lemma 2.2 (a) holds with the two classes of its neighbours; the normal of J at q has ν_y ≠ 0, and if it points into the class of the upper neighbour, ν_y > 0. If a property holds at H¹-almost every point of J, then for almost every s it holds at every crossing on V_s.*
By the theorem on slices of sets of finite perimeter the following holds for each class E_i and almost every s: E_i ∩ V_s is, up to length 0, a finite union of intervals with disjoint closures; their ends in V_s are exactly the points of ∂\*E_i on V_s; there the normal ν that points into E_i has ν_y ≠ 0, and E_i lies above the end on V_s if ν_y > 0, below it if ν_y < 0; and the integral over s of the number of these ends is ≤ Per(E_i; G). The sum of these integrals over i is finite by Proposition 2.1 (c). So for almost every s all the classes together have finitely many ends on V_s; and each class has, on each of the open intervals into which these points cut V_s, full length or length 0. For almost every s the countably many classes fill V_s up to length 0 (Fubini). So exactly one class has full length on each interval, and at an end of E_i the class changes. The projection to the x-axis doesn't increase lengths, so a subset of J of length 0 meets V_s for almost no s.
*The same holds for almost every horizontal line {y = const} in G.*

**(d)** *For almost every s, V_s meets E_P in 𝒞⁺, and E_L in 𝒞⁻, in positive length.* Suppose that for the s of a set S of positive measure V_s ∩ 𝒞⁺ ∩ E_P has length 0. By (a) the levels y ∈ (H̄ − ι, H̄) on which E_P has length 0 have measure ≤ ι/16. On almost every other level E_P has positive length, and so has its complement, as almost all of the level over S lies in it (Fubini). By (c) for horizontal lines such a level meets J. So the projection of J ∩ 𝒞⁺ to the y-axis has measure ≥ 15ι/16, against (b). The same for E_L and 𝒞⁻.

**(e) Direct and indirect lines.** Let s be as in (c) and (d). From the top down V_s has an interval of E_P and, below it, one of E_L. Among all such pairs (an interval of E_P and one of E_L below it) take one with the fewest intervals between them. If there is none between them, s is called *direct*; the common end q of the two is a crossing with E_P above and E_L below. Otherwise s is called *indirect*, and V_s has at least two crossings. At a crossing with E_P above and E_L below we take for ν the normal that points into E_P; so ν_y > 0. The *slope* at a crossing is |ν_x|/|ν_y|, the slope of the tangent of J.

**(f) Small boxes.** For q = (s, y) ∈ G and small ρ > 0 put

 b_ρ(q) := [s − ρ/2, s + ρ/2] × [y − 60ρ, y + 60ρ].

*At almost every q ∈ J: m(b_ρ(q)) ≥ (b·min(1/|ν_y|, 120) − o(1))ρ as ρ → 0.* For J has a tangent and density 1 at q, and the tangent has in b_ρ(q) the length ρ/|ν_y| if its slope is ≤ 120, and more than 120ρ if it is steeper; now use Proposition 3.10. So the box round a crossing has m ≥ (b − o(1))ρ; and if the slope is > 100, m ≥ (100b − o(1))ρ, which is more than 20ρ for small ρ.

**(g) Small boxes are good.** *At almost every q ∈ J at which E_P and E_L meet, E_P above, with slope ≤ 100, the following holds. For all small ρ and all n ≥ n(q, ρ) the box ℓ_nb_ρ(q), without its right and its upper side, is good for (η, x_n) in Y_n.* (Its length is ρℓ_n, its frame that of B_n.)
Its height is 120ρℓ_n, which is between 4ιρℓ_n and 200ρℓ_n. (G1) holds as b_ρ(q) is a compact part of G for small ρ. *Its collars are off the tangent.* They lie over |x − s| ≤ ρ/2 at heights ≥ (60 − ι)ρ above q, resp. below it. Over |x − s| ≤ ρ/2 the tangent stays within 50ρ of the height of q, and ν_y ≥ 1/√10001 > .0099. So the points z of the upper collar have ⟨z − q, ν⟩ ≥ 9.99ρ·.0099 > .09ρ. So they lie in

 S′(q, ρ) := {z : |z − q| ≤ 61ρ, ⟨z − q, ν⟩ ≥ .03ρ},

and the points of the lower collar in S″(q, ρ), the same set with −ν for ν.
*Lemma 2.3 holds for S′(q, ρ) and S″(q, ρ) in the place of the two collars S(q, ρ).* Its proof uses only this of the sets S(x, ρ): they are copies of one closed convex set, scaled by ρ and placed by the directions ν^⊥, ν at x; they lie in a disk of radius Cρ round x and outside a fixed cone round the tangent; so for small ρ the class on their side fills all but a small share of them; and for ρ/2 ≤ ρ′ ≤ ρ the sets for ρ and ρ′ have a disk of radius ≥ cρ in common. All this is true of S′(q, ρ): it lies outside the cone |⟨z − q, ν⟩| < (.03/61)|z − q|, the class E_P has density 1 in the half disk on the side of ν, and S′(q, ρ) and S′(q, ρ′) have in common the disk of radius 10ρ round q + 20ρν. *(The collars of the small boxes themselves don't overlap from one scale to the next. That is why the larger sets S′ are taken.)*
So m(S′(q, ρ)) = o(ρ); for small ρ and n ≥ n(q, ρ) a unit lattice fits Y_n on ℓ_nS′(q, ρ) up to σ(ρ) with misfit ≤ σ(ρ)(ρℓ_n)², with σ(ρ) → 0; and its direction is within (K(q, ρ) + 1)/ℓ_n of θ_{E_P}^n, with ρK(q, ρ) → 0. By the choice of E_P θ_{E_P}^n is within K₁/ℓ_n of 0, K₁ a number that doesn't depend on q and ρ. The same holds for S″(q, ρ), E_L and 30° + x_n. So if ρ is so small that m(S′(q, ρ)) and m(S″(q, ρ)) are ≤ ϑρ/2, σ(ρ) ≤ η₂ι² and ρ(K(q, ρ) + 1 + K₁) ≤ 4η, then (G2) and (G3) hold for the length ρℓ_n if n ≥ n(q, ρ).

**(h) Stacks.** For a point s and small ρ a *stack* of s of width ρ is the union of the boxes b_ρ(q) round some of the crossings q on V_s, one or two; ρ is taken so small that they are disjoint and lie in G. Stacks over disjoint intervals [s − ρ/2, s + ρ/2] are disjoint. *Vitali's theorem on the line:* let S ⊂ (0, 1) be any set, |S| its outer measure, and let every s ∈ S be the middle of intervals [s − ρ/2, s + ρ/2] of a given family with ρ arbitrarily small. Then for every δ′ > 0 finitely many disjoint intervals of the family cover S up to outer measure δ′. So their total length is ≥ |S| − δ′. In particular

 if almost every s has, for all small ρ, a stack with m ≥ pρ, then m(G) ≥ p.  (9.12)

## 9.6 Exactly 30°

> ◇ **Lemma A.** *In the setting of 9.5 suppose that the numbers ℓ_nx_n are bounded. Then for almost every direct s, with its crossing q,* liminf_{ρ→0} m(b_ρ(q))/ρ ≥ c_\*.

The idea: near q a stretch of the boundary between E_P and E_L is, up to small errors, a boundary between a lattice of direction 0 and one of direction exactly 30°. Its mirror image is one too. From copies of the two a zigzag can be built that runs horizontally in the mean, with the row's lattice above it. This is a rim structure at exactly 30°, so its cost is ≥ c_\*.

*Proof.* If the slope at q is > 100, use (f): 20 > c_\*. Let J_d be the set of the points of J at which E_P and E_L meet, E_P above, with slope ≤ 100, and ν the normal that points into E_P. So ν_y ≥ 1/√10001 > 1/101 on J_d. We shall show:

 at almost every q ∈ J_d the price of m (see (2.4)) is ≥ c_\*ν_y.  (9.13)

This is enough. By (2.4) m(X) ≥ c_\*∫_{X∩J_d}ν_y dH¹ for every Borel set X. At almost every q ∈ J_d the set J_d has density 1 and the tangent of J, and ν_y is approximately continuous along J_d. The tangent has length ρ/ν_y in b_ρ(q), as its slope is ≤ 100. So m(b_ρ(q)) ≥ (c_\* − o(1))ρ.

*Proof of (9.13).* C denotes absolute constants. Let η′ > 0 be small, η′ ≤ σ_\* (Lemma 3.9), and h_c the largest 1/j ≤ η′, j ≥ 8 an integer.

**The window.** Let q ∈ J_d be a point as in Lemma 2.3 for all these h_c. Let ρ′ > 0 be small and n ≥ n(q, ρ′, η′); put ℓ := ρ′ℓ_n and, unscaled,

 W := {z : |⟨z − ℓ_nq, ν^⊥⟩| ≤ ℓ/2, |⟨z − ℓ_nq, ν⟩| ≤ 4h_cℓ}.

By Lemma 2.3 a unit lattice L₁ fits Y_n up to η′ with misfit ≤ η′h_cℓ² on the part h_cℓ ≤ ⟨z − ℓ_nq, ν⟩ ≤ 4h_cℓ of W, prolonged by 10 beyond its two lateral ends, and a unit lattice L₂ does on the opposite part −4h_cℓ ≤ ⟨z − ℓ_nq, ν⟩ ≤ −h_cℓ, prolonged in the same way. Their directions are within (K(q, ρ′) + 1 + K₁)/ℓ_n of 0, resp. of 30° + x_n. As ℓ_nx_n is bounded, the direction of L₂ is within (K(q, ρ′) + K₂)/ℓ_n of 30°, K₂ independent of ρ′. As ρ′K(q, ρ′) → 0, for small ρ′ *both are within η′/ℓ of 0, resp. of exactly 30°*. By (G1) the triangles that meet the 10-neighbourhood of W are admissible and cover it. e(W) := Σ ex(T) over the triangles of Y_n with centroid in W.

**The mirror image.** The map (x, y) ↦ (−x, y) turns a direction φ into −φ, so mod 60° it keeps 0 and it keeps 30°. It keeps distances, Delaunay triangulations, admissibility and the excess. So the mirror image W\* of W, with the mirror image of Y_n, has all the properties of W just listed, with ν\* := (−ν_x, ν_y) in the place of ν and with the same excess e(W). And ν + ν\* = 2ν_ye_y.

**The zigzag.** Put d := (ν_y, −ν_x) and d\* := (ν_y, ν_x), that is ν and ν\* turned by −90°; d + d\* = 2ν_ye_x. Let M₀ be large against ℓ, and Z the periodic broken line with the sides M₀d and M₀d\* in turn. It is the graph of a function of x with slopes ≤ 100, and one period advances by 2ν_yM₀. We place it in y < 0 with its highest points at depth 10h_cℓ. The angle < 180° between the two sides at a corner is ψ := 180° − 2arctan(|ν_x|/ν_y) ≥ 1.1°. If ν = e_y, then Z is a straight line and ψ = 180°; what is said below of corners is then true and not needed.
Let P be the unit lattice that contains the row ℤ × {0}, and Θ₀ a unit lattice with rows at exactly 30°, 90° and 150° to e_x.

**The copies.** Let R₂ = R₂(η′) ≥ 1 be the number found under *Moves*. We take n so large that h_cℓ ≥ R₂/η′². Put δ := C₂√η′ with a large absolute C₂, η′ so small that δ ≤ 1/10. Along each side of Z of direction d lay translates of W (with its points) with their middle line on Z, one in the middle of each slot of length ℓ + 2R₂ + 20; along the sides of direction d\* translates of W\*. On each side of a corner a piece of Z of length s₀ := R₂ + (8h_cℓ + R₂ + 2)/tan(ψ/4) is left without slots, and so is what remains of a side when it is shorter than a slot.
In each copy choose a good level in each of its two collars by Lemma 3.9: in the upper one with the direction −ν for n and the lattice L₁, in the lower one with ν for n and L₂. In both, err ≤ 2η′ℓ + 1. Let V be the set of the points of the copy in the column |⟨z − middle, ν^⊥⟩| ≤ ℓ/2 that belong to the set V⁺ of Lemma 3.9 for both lines: the points between the two lines and more than 3 from each, and of the points within 3 of a line, *on either side of it*, those with a partner site strictly on the inner side. (For the copies of W\* read ν\* for ν, here and below.)

**Moves.** Each copy is moved by a further vector v, |v| ≤ R₂, for which there are isometries g₁ of P onto the moved L₁ and g₂ of Θ₀ onto the moved L₂ with

 |g₁(w) − w + δν| ≤ C₃η′ and |g₂(w) − w − δν| ≤ C₃η′ for all sites w within 2ℓ of the middle of the copy,  (9.14)

C₃ absolute. So the copy's upper lattice lies lower than P by δ, its lower lattice higher than Θ₀ by δ: both cuts are opened.
*Such v exist.* The directions of L₁ and P, and those of L₂ and Θ₀, differ by ≤ η′/ℓ, which costs ≤ 2η′ over the length 2ℓ. So it is enough that v brings a given site of L₁ to within η′ of a prescribed position modulo the group Λ_P of the vectors of P, and at the same time a given site of L₂ to within η′ of a prescribed position modulo the group Λ_Θ of the vectors of Θ₀. The map v ↦ (v, v) of ℝ² into the product of the two tori ℝ²/Λ_P and ℝ²/Λ_Θ has a dense image. Otherwise some character of the product, not the trivial one, is 1 on the closure of the image; so there are vectors a, a′ of the dual lattices of Λ_P and Λ_Θ, not both 0, with a + a′ = 0. The dual lattice of a unit lattice is that lattice turned by 90° and scaled by q₀. So Λ_P and Λ_Θ would have a common vector ≠ 0. In complex numbers Λ_P = ℤ[ω], ω = e^{iπ/3}, and Λ_Θ = e^{iπ/6}ℤ[ω]; so e^{iπ/6} would lie in ℚ(ω), a field of degree 2 over ℚ. But e^{iπ/6} has degree 4. So the image is dense, and by compactness there is a number R₂(η′) such that every pair of positions is reached up to η′ by some v with |v| ≤ R₂(η′).

**The set X.** The *rectangle* of a copy is W, resp. W\*, moved like the copy, and its two cut lines are moved with it. X consists of
- the moved sets V of all copies;
- the sites w of P that lie above Z and not above the wall y = 0, at distance ≥ ½ from Z, except: in the rectangle of a copy those for which g₁(w) isn't on or beyond the upper cut line (as seen from the middle of the copy); outside all rectangles those at distance < 1 from a point of a copy;
- the sites w of Θ₀ below Z at distance ≥ ½ from Z, except: in the rectangle of a copy those for which g₂(w) isn't on or beyond the lower cut line; outside all rectangles those at distance < 1 from a point of a copy.

(In the rectangles the sites are sorted by their partners g₁(w), g₂(w), not by their own level.)

**X is 1-separated.** Two points of one copy are points of one 1-separated set. *Two copies on one side of Z:* by the slots their columns are ≥ 20 apart in the direction of this side. *Two copies on the two sides of a corner:* seen from the corner, a point of a copy is at distance ≥ s₀ − R₂ from it in the direction of its side, and at distance ≤ 4h_cℓ + R₂ ≤ (s₀ − R₂)tan(ψ/4) from the line of this side; so it is seen within the angle ψ/4 of the side. Two points, one for each side, are seen at an angle between ψ/2 and 3ψ/2 ≤ 270°, and both are at distance ≥ s₀ − R₂ from the corner. So they are at least (s₀ − R₂)sin(ψ/2) ≥ 2sin(ψ/2)/tan(ψ/4) = 4cos²(ψ/4) ≥ 2 apart. *Two copies on sides without a common corner:* a whole side of Z lies between them, so their abscissas differ by ≥ M₀/101 − C(ℓ + R₂) ≥ 2. All this holds for all points of the rectangles, not only for those of the copies. *Two sites of P, or two of Θ₀:* ≥ 1. *A site of P and one of Θ₀:* they lie on different sides of Z, each at distance ≥ ½ from Z. *A point of a copy and a site in the rectangle of another copy:* ≥ 2, as for two copies. *A point of a copy and a site outside all rectangles:* ≥ 1 by the last rule.
*A point p of a copy and a site w of P in its rectangle.* a := g₁(w) lies on or beyond the upper cut line. If p is more than 3 from this line on the inner side, then |p − w| ≥ |p − a| − δ − C₃η′ > 1. Else p has a partner a′ in the moved L₁ strictly on the inner side, |p − a′| ≤ η′. So u := a′ − a ≠ 0, |u| ≥ 1, ⟨u, −ν⟩ > 0, and by (9.14) p − w = (p − a′) + u + (g₁(w) − w) = u − δν + e with |e| ≤ (1 + C₃)η′. As |u − δν|² ≥ |u|² + δ² ≥ 1 + δ², |p − w| ≥ 1 + δ²/3 − (1 + C₃)η′ ≥ 1, if C₂² ≥ 3(1 + C₃). *A point p of a copy and a site w of Θ₀ in its rectangle:* the same with g₂ and the lower line; now ⟨u, ν⟩ > 0 and p − w = u + δν + e.

**X is a rim structure at exactly 30°.** All points of the copies are within 4h_cℓ + 2R₂ < 10h_cℓ − 2 of Z. So X lies in y ≤ 0, no site of the row ℤ × {0} is left out, and below some depth T, which depends on M₀, X is Θ₀. So **cost(X) ≥ c_\*** by the definition of c_\*.

**Its cost from above.** Let Π be a path of unit edges of Θ₀ at depths in [T, T + 3] over a long stretch of length N, with b(Π) sites, and G(Π) the region above it, as in 9.1.0. Let 𝓜 be the set of all unit triangles of P that lie above Z in G(Π), and of all those of Θ₀ that lie below Z in G(Π), whose three corners are sites put into X by the second, resp. the third item of the list above. (Such a site is at distance ≥ 1 from every point of a copy, so it is none.) An edge of length 1 with both ends on one side of Z and at distances ≥ ½ from Z doesn't cross Z: it would meet Z in two points, and only its midpoint is at distance ≥ ½ from both ends. So the triangles of 𝓜 have disjoint interiors. For p ∈ X let ang(p) be the sum of the angles at p of the triangles of 𝓜. The area of each triangle is h/2 and its angles add up to π, so ∪𝓜 has the area (h/2π)Σ_pang(p). For a point of the row ang(p) ≤ π, for all others ang(p) ≤ 2π, and over the sites of Π the sum of the angles above Π is ≤ π(b(Π) + 1). Insert this in the definition of κ_Π(X), in which a point not on Π counts −h and (√3/4)(N − b(Π)) = (h/2)(N − b(Π)). The row cancels (h/2)N, the sites of Π cancel −(h/2)b(Π), and

 κ_Π(X) ≤ area(G(Π) ∖ ∪𝓜) − h·Σ′_p(1 − ang(p)/2π) + C(T + 1),  (9.15)

Σ′ the sum over the points of X in G(Π) that lie neither on the row nor on Π. No term of Σ′ is negative. What ∪𝓜 leaves out are three kinds of places.
- *The copies.* Let Π₁, Π₂ be the paths of Lemma 3.9 for the two cut lines, in the unmoved copy, b₁, b₂ the numbers of their sites in the column, U_W the region between them in the column. In the rectangle of the copy the sites of P in X are those whose partner is on or beyond the upper line. Each moved cut line stays on its own side of Z, more than 10 from it: by Lemma 3.9 it was ≥ h_cℓ + 20 from the middle line, which is Z, and |v| ≤ R₂ ≤ η′²h_cℓ. So 𝓜 ends there at the path g₁^{−1}(Π₁), and below at g₂^{−1}(Π₂); by (9.14) the region between these is that between the moved Π₁ and Π₂, widened by δ at both cuts, up to C₃η′. So its area is ≤ |U_W| + 2δℓ + Cη′ℓ + C(h_cℓ + 1), the last term for the two lateral ends. In Σ′ each point of V has ang(p) = 0, and the sites on the two paths have angles that add up to ≤ π(b₁ + b₂) + C, so they give ≥ (b₁ + b₂)/2 − C. So the share of the copy in (9.15) is ≤ |U_W| − h|V| − (h/2)(b₁ + b₂) + C(δ + η′ + h_c)ℓ + C. *It is at most e(W) + C√η′ℓ + C.* For let 𝒯_W be the set of the triangles of Y_n with a corner in V and centroid in W. Their number is 1/π times the sum of their angles. A point of V counts ≤ 2π. By Lemma 3.9 (c) the points near the two lines that aren't in V count ≤ π(b₁ + b₂) + C·err, and those beside the two lateral ends of the column ≤ C(h_cℓ + 1). So |𝒯_W| ≤ 2|V| + b₁ + b₂ + C(err + h_cℓ + 1). By Lemma 3.9 (d), and because the triangles cover W, their union has area ≥ |U_W| − C(err + h_cℓ + 1). So e(W) ≥ Σ_{𝒯_W}ex(T) ≥ |U_W| − h|V| − (h/2)(b₁ + b₂) − C(η′ℓ + h_cℓ + 1), as ex ≥ 0 and err ≤ 2η′ℓ + 1. And δ = C₂√η′, h_c ≤ η′.
- *The gaps between neighbouring copies.* There X lacks only sites within ½ of Z and sites within 1 of a copy. So ∪𝓜 leaves out a strip of width ≤ C along Z, of length ≤ 4R₂ + 20, and strips of width ≤ C along the lateral ends of the copies: area ≤ C(R₂ + h_cℓ + 1) ≤ Cη′ℓ for each copy, as R₂ ≤ η′²h_cℓ and h_cℓ ≥ 1/η′².
- *The corners, and the rest of each side that is shorter than a slot:* a strip of width ≤ C along Z, of length ≤ 2s₀ + 2(ℓ + 2R₂ + 20): area ≤ C′ for each corner, C′ independent of M₀.

One period has two sides, on each at most M₀/ℓ copies, and it advances by 2ν_yM₀. So

 c_\* ≤ cost(X) ≤ (1/ν_y)(e(W)/ℓ + C√η′) + C′/(ν_yM₀).

This holds for all large M₀, with q, η′, ρ′, n fixed. Let M₀ → ∞: **e(W) ≥ (c_\*ν_y − C√η′)ℓ.**

**The end.** W, scaled, lies in the closed disk of radius (½ + 4h_c)ρ′ round q. Let n → ∞: m of this disk is ≥ (c_\*ν_y − C√η′)ρ′. This holds for all small ρ′. So the price of m at q is ≥ (c_\*ν_y − C√η′)/(1 + 8h_c). Let η′ → 0: (9.13), and with it the lemma. ∎

*Compared with Lemma 6.4.* The construction is the same, for two mirror images. There the length of a window had to be ≤ η√D_n/(1 + B), to keep its two directions near those of the wall, and a tilt τ ∈ 𝒢 was chosen for the wall. Here the wall's lattices have the directions 0 and 30° exactly, and h_cℓ ≥ R₂/η′² is all that is asked of ℓ. 30° isn't in 𝒢, as √3e_x is a vector of Θ₀ along the wall; this does no harm, since the moves v are in two dimensions.
*Why no calibration is needed.* At a general tilt the least price of a boundary isn't symmetric in ν_x, and the vector of 6.6 has a horizontal part, in which third classes must share. At 30° the mirror image removes it, and it is enough to add up along vertical lines.

## 9.7 Short boxes, and the lower bound for c_\*

> ◇ **Lemma S1 (short boxes).** *There is N₀, depending on ι, ε, η only, such that no good box (for (η, x), |x| ≤ 1/100) of a length ℓ with ℓ ≥ N₀ and ℓ|x| ≤ η is bad.*

*Proof.* Otherwise there are bad boxes B_n, in sets Y_n, good for (η, x_n), with ℓ_n → ∞ and ℓ_n|x_n| ≤ η. As e(B_n) ≤ (c_\* − ε)ℓ_n ≤ ℓ_n, Section 9.5 applies. For almost every s and all small ρ there is a stack of width ρ with m ≥ (c_\* − ε/4)ρ: if s is direct, the box round its crossing, by Lemma A; if s is indirect, the boxes round two crossings, by 9.5 (f), as 2b = .4088 > c_\* by (9.2). So m(G) ≥ c_\* − ε/4 by (9.12). But m(G) ≤ m̂(B̄) ≤ c_\* − ε by (9.11). ∎

> ◇ **Lemma S2.** c_\* ≥ b.

*Proof.* Let P be a rim structure at exactly 30°, with the lattice M from depth T ≥ 1 on. We show cost(P) ≥ b, and may suppose cost(P) < 1.

*Filling.* Let P′ ⊃ P be a maximal 1-separated subset of {y ≤ 0}. The new points lie at depths < T + 1, since a point of depth ≥ T + 1 is within 1/√3 of a site of M of depth > T. So P′ is a rim structure too, with the lattice M from depth T + 1 on. Over each stretch, with the same path at depths ≥ T + 1, each new point lowers κ by √3/2, and by Lemma X1 cost(P) doesn't depend on the depth of the paths; so cost(P′) ≤ cost(P). We write P for P′ and T for T + 1. Now every point of {y ≤ 0} is at distance < 1 from P.

*Rows on top.* Let Y be the union of P and the points (m + j/2, jh), m ∈ ℤ, j ≥ 1. By the claim in the proof of Lemma X2 the points of the row j = 1 are at distance ≥ 1 from P, and the rows j ≥ 2 are at heights ≥ 2h > 1. So Y is 1-separated, and it contains, with the row ℤ × {0}, all sites at heights ≥ 0 of one unit lattice of direction 0. Every point of the plane is within 1 of Y. *In a finite 1-separated set every pair p, p′ with |p − p′| = 1 is an edge of every Delaunay triangulation:* a point z of the closed disk with the diameter pp′ has |z − p|² + |z − p′|² ≤ 1, so it isn't in the set unless it is p or p′. So three points of the set at mutual distance 1 are the corners of a triangle of the triangulation, as no point of the set lies inside theirs (it would be within 1/√3 of a corner).

*Long boxes.* By the definition of cost(P) there are integers a_n and ℓ_n → ∞, and paths Π_n of unit edges of M at depths in [T, T + 3], with κ_{Π_n}(P; [a_n, a_n + ℓ_n])/ℓ_n → cost(P). (Moving the ends of a stretch to integers changes κ by O(T + 1); such paths exist by 9.1.0.) Let B_n := [a_n, a_n + ℓ_n) × [−ℓ_n, ℓ_n), and Y_n the finite set of the points of Y within 4ℓ_n of B_n, with a Delaunay triangulation. *(G1):* let z be a point of the 10-neighbourhood of B_n. Every point within 2 of z is within 1 of Y_n. So z is in the convex hull of Y_n; and if a triangle that contains z had a circumradius > 1, its open circumdisk would contain a closed disk of radius > 1 with centre within 2 of z, and that would hold a point of Y_n. So the triangles that meet the neighbourhood are admissible, and they cover it. The triangles with centroid in B_n are unit triangles above the row and below Π_n; so by (9.0) e(B_n) = κ_{Π_n}(P; [a_n, a_n + ℓ_n]) + O(T + 1), and e(B_n)/ℓ_n → cost(P) < 1. *B_n is good for (η, 0)* if n is large: in the collars all triangles are unit triangles, and the two lattices fit exactly, with the directions 0 and 30°.
So 9.5 applies with x_n = 0. By 9.5 (e) almost every V_s has a crossing, and by (f) the box round it has m ≥ (b − o(1))ρ. So by (9.12), with every p < b, m(G) ≥ b, and cost(P) = m̂(B̄) ≥ b. ∎

(Used are 9.5, (9.0) and the claim in the proof of X2, not (9.1), Lemma A or Lemma S1.) With (9.2):

 b = .2044 ≤ c_\* < .3170 < 2b − .09 = .3188.  (9.16)

## 9.8 Proof of Proposition B

Let N₀ be the number of Lemma S1. Suppose that no x_B serves with this N₀. Then there are x_n → 0 and sets Y_n, each with its Delaunay triangulation, in which there are bad boxes of lengths ≥ N₀, good for (η, x_n). For each n fix the directions of the frame of one of them, and let λ_n ≥ N₀ be the infimum of the lengths ≥ N₀ of the bad boxes in Y_n, for this x_n, whose frame has these directions. Let B_n be one of them of length **ℓ_n ≤ 1.01λ_n.** By Lemma S1 ℓ_n|x_n| > η; so ℓ_n → ∞. Take 9.5 for these boxes, with all its letters. As B_n is bad, (9.11) gives

 m̂(B̄) ≤ c_\* − ε.  (9.17)

**(a) Prices.** *At almost every q ∈ J at which E_P and E_L meet, E_P above, with slope ≤ 100: m(b_ρ(q)) ≥ (c_\* − ε)ρ for all small ρ.* By 9.5 (g) the box ℓ_nb_ρ(q) is good for (η, x_n) if ρ is small and n ≥ n(q, ρ). Its frame has the directions of that of B_n. Its length ρℓ_n is ≥ N₀ for large n, and < λ_n as ρ ≤ .9. So it isn't bad, and its excess is > (c_\* − ε)ρℓ_n. Let n → ∞.

Call s *simple* if V_s has exactly one crossing, and this is one of E_P above and E_L below, with slope ≤ 100. *Almost every s that isn't simple has, for all small ρ, a stack of width ρ with m ≥ (c_\* − ε + .09)ρ.* If s is indirect, two crossings give (2b − o(1))ρ, and 2b > c_\* + .09 by (9.16). If s is direct and the slope at its crossing is > 100, the box there gives more than 20ρ. If s is direct with slope ≤ 100 and V_s has another crossing, the two give (c_\* − ε + b − o(1))ρ, and b > .09.

**(b)** *Almost every s is simple.* Let t be the outer measure of the set S₂ of the others, and suppose t > 0. Let 0 < δ′ < t. By Vitali's theorem (9.5 (h)) choose first finitely many disjoint intervals round points of S₂, with stacks as just described, that cover S₂ up to δ′; their total length is ≥ t − δ′. Then choose finitely many further intervals round points of what is left of (0, 1), disjoint from each other and from the first ones, with stacks with m ≥ (c_\* − ε)ρ, so that all of them together have length ≥ 1 − δ′. So m(G) ≥ (c_\* − ε)(1 − δ′) + .09(t − δ′). For small δ′ this is > c_\* − ε, against (9.17).
So up to area 0 there are no classes but E_P and E_L, and with g(s) := the length of V_s ∩ E_L, a measurable function,

 E_P = {(x, y) ∈ G : y > g(x)}, E_L = {(x, y) ∈ G : y < g(x)} up to area 0.

**(c)** *Let g₋ ≤ g₊ be the essential bounds of g. Then g₊ − g₋ < 1.56, g₊ ≤ H̄ − 13ι/16 and g₋ ≥ 13ι/16.* On almost every level y between g₋ and g₊ both classes have positive length, E_L where g > y and E_P where g < y. So the level meets J (9.5 (c)), and g₊ − g₋ ≤ H¹(J) ≤ m(G)/b < .3170/.2044 < 1.56. In 𝒞⁺ the part below the graph isn't in E_P, so by 9.5 (a) its area is ≤ ι/16. If g were ≥ H̄ − 7ι/8 almost everywhere, this area would be ≥ ι/8. So g < H̄ − 7ι/8 on a set of positive measure. If now g₊ > H̄ − 7ι/8, then as before almost every level between H̄ − 7ι/8 and g₊ meets J, within 𝒞⁺, and 9.5 (b) gives g₊ ≤ H̄ − 7ι/8 + ι/16. The same below.

**(d)** *m̂ vanishes on B̄ outside [0, 1] × [g₋, g₊].* Let K ⊂ B̄ be compact and at distance r > 0 from [0, 1] × [g₋, g₊]. By (b) the crossing on V_s is (s, g(s)), for almost every s, and the box round it with ρ ≤ r/200 lies within 61ρ < r of the rectangle, so it misses K. By (a) and Vitali's theorem, with such ρ only, m̂(B̄) ≥ m̂(K) + (c_\* − ε)(1 − δ′) for every δ′ > 0. So m̂(K) = 0 by (9.17). *(K may contain points of all four sides of B̄.)*

**(e) Halving.** For i = 0, 1 put, unscaled,

 B_n^i := [iℓ_n/2, (i + 1)ℓ_n/2) × [u_nℓ_n, w_nℓ_n), u_n := max(0, g₋ − 1), w_n := min(H̄_n, g₊ + 1).

These are two disjoint parts of B_n. *They are boxes of length ℓ_n/2:* their height is (w_n − u_n)ℓ_n, and w_n − u_n < 1.56 + 2 < 200·½. And w_n − u_n ≥ 4ι·½: it is H̄_n ≥ 4ι if u_n = 0 and w_n = H̄_n, and otherwise ≥ 1, for large n, by (c).
*For large n they are good for (η, x_n).*
(G1): their 10-neighbourhoods lie in that of B_n.
(G2): their collars have the scaled height ι/2. The upper ones lie at scaled heights ≥ w_n − ι/2 ≥ g₊ + 5ι/16 − o(1), as g₊ ≤ H̄ − 13ι/16 and ι/2 < 1. By (d) m̂ vanishes on [0, 1] × [g₊ + ι/4, H̄]. So the excess in these collars is o(ℓ_n). The same for the lower ones.
(G3): let U := [0, 1] × [g₊ + ι/16, H̄]. This rectangle has height ≥ 3ι/4, and m̂(U) = 0 by (d). So Corollary D3′ gives, for large n, one unit lattice L_n¹ that fits Y_n on all of ℓ_nU ∩ B_n up to o(1) with misfit o(ℓ_n²): take a chain of disks in the *interior* of U that leaves out as small a share of U as we like (for large n the triangles that meet these disks have their centroids in B_n, so m̂(U) = 0 bounds their excess); the points and sites in what is left out, and in the thin strip between the heights H̄ and H̄_n, count as misfit. So L_n¹ fits Y_n on the upper collars of B_n^0 and B_n^1 as (G3) asks. *Its direction.* The height of U in 𝒞⁺ is ≥ 3ι/4 too, so U ∩ 𝒞⁺ contains a disk of radius ι/3. On this disk the lattice L⁺ of B_n fits as well, up to η₂ and with a share ≤ η₂ι²/(ι/3)² = 9η₂ ≤ 1/100. By Theorem D5 the directions of L_n¹ and L⁺ differ by ≤ C·η₂/(ιℓ_n/3) = 3Cc₁η/ℓ_n, C the constant of D5. We take **c₁ ≤ 1/(3C)**. Then the direction of L_n¹ is within 4η/ℓ_n + η/ℓ_n of 0, and 5η/ℓ_n < 4η/(ℓ_n/2). In the same way below g₋, with 30° + x_n in the place of 0.
*The end.* So B_n^0 and B_n^1 are good for (η, x_n); their frames have the directions of that of B_n, and their length ℓ_n/2 is ≥ N₀ for large n and < λ_n. So they aren't bad, and e(B_n) ≥ e(B_n^0) + e(B_n^1) > 2(c_\* − ε)ℓ_n/2, as ex ≥ 0 on the triangles that meet B_n. So B_n isn't bad: a contradiction. ∎ (Proposition B)

*Nothing is lost from scale to scale:* the threshold (c_\* − ε)ℓ is the same at all lengths, and it is additive. The halving is done once, on a nearly shortest bad box; nothing is iterated.
*Where the 30° enters:* in Lemma A (the mirror image, and that 30° is no coincidence angle), and in (9.16), which (a) needs with .0018 to spare.

Self-check of 9.4 to 9.8. *Units:* e(B)/ℓ and m̂ are excess per unit of length. *Order:* ι, ε, η; then N₀ (Lemma S1); then x_B. In 9.5 the point q, then ρ, then n; in Lemma A q, η′, ρ′, n, then M₀. *Optimality* isn't used.
Exists: "E_P, E_L" (9.5 (a)); "a crossing": (c), (d); "a pair with the fewest intervals between": finitely many intervals; "a good level": Lemma 3.9; "the vector v": density in the product of two tori; "a maximal 1-separated P′" (S2): add points of a countable dense set one after the other, then take limits, or Zorn's lemma; "λ_n": there are bad boxes, by assumption; "B_n": an infimum; "g": almost every V_s has exactly one crossing; "the disk of radius ι/3": g₊ ≤ H̄ − 13ι/16.
Cases at a boundary: H̄ = 4ι (the collars are still disjoint); a slope of exactly 100 (both estimates serve); ν = e_y (Z is straight); s where a class touches V_s in one point (no crossing); x_n = 0 (Lemmas A, S1, S2); g₋ = g₊ (a straight boundary); u_n = 0 or w_n = H̄_n (an old end is kept); infinitely many classes in G (9.5 (c)); a stack that isn't measurable in s (Vitali's theorem is used for arbitrary sets).

## 9.9 The rim near tilt 30°

> ◇ **Theorem G.** *For every ε > 0 there is x₀ > 0 such that for the hoops of Section 2.5* a(α) ≥ c_\* − ε *at almost every α with d(τ(α), 30°) ≤ x₀.*

The proof takes the rest of 9.9. It is that of 6.7, a shortest bad run, with Proposition B in the place of Lemma 6.2 and Proposition 6.3. We may suppose ε < 1/100.

**Constants, in this order:** ε; ι := 1/100; η, any number in (0, 1/100), and η₂ = c₁ιη as in 9.4; N₀ and x_B, the numbers of Proposition B for ι, η and **ε/4** in the place of ε; **x₀ := x_B/4**; δ ∈ (0, 1/50) with 3δ ≤ ε/16; ϑ₁ := the smaller of ιb/32 and the number ϑ of (6.1) for ι and η/2; N₁, at least the number N₀ of (6.1) for ι and η/2, at least 2N₀, **8η/x_B** and 1000/ε, and as large as case (F) asks in terms of ι and η. Then come α₀, then ρ₀ ≤ min(x₀/8, 1/60), then n.

**The point.** Suppose the theorem is false for this x₀. Then a(α) < c_\* − ε on a set of α of positive length with d(τ(α), 30°) ≤ x₀. It contains α₀ such that, with ξ₀ := e(α₀) and E the class with the trace at ξ₀: μ(B̄(ξ₀, r))/(2r) → a(α₀) and μ(B(ξ₀, r) ∩ 𝔹) = o(r) as r → 0, and Lemma 2.3 holds at ξ₀ for h_c = ι. (Almost every α has these properties.)

**Runs.** Runs Q, col(Q), depth and cost(Q) are as in 6.1, with ι = 1/100. *Clean* now means clean with the constant ϑ₁. We use (6.1) with η/2 for η: for a clean run Q with N₁ ≤ |Q| ≤ D/100 the lattice L_Q fits A up to η₂/2 with misfit ≤ ½η₂ι²|Q|² on the part of col(Q) at depths in [ι|Q|, 2ι|Q|] and at distance ≥ 10 from the two end radii; and any two unit lattices that do have directions within η/(4|Q|) of each other.

*The first run.* Q₀ = Q₀ⁿ := the run of the sides over the arc I of scaled length ρ₀ round ξ₀. As in 6.7, for small ρ₀ and n ≥ n(ρ₀) it is clean, |Q₀| = (ρ₀ + o(1))R ≤ D/100, and dir L_{Q₀} is within ρ₀ of θ_E. *And* cost(Q₀) ≤ (a(α₀) + ε/2)|Q₀|. (In 6.7 ι is small against ε. Here it isn't, so this needs an argument.) The scaled centroids of the triangles counted in cost(Q₀) lie, up to o(1), in the closed sector over I down to depth 3ιρ₀; so limsup_n cost(Q₀)/R is at most μ of this sector. Its part on the circle is I ⊂ B̄(ξ₀, ρ₀/2), of mass ≤ (a(α₀) + o(1))ρ₀ as ρ₀ → 0. Its part in 𝔹 lies in B(ξ₀, ρ₀), of mass o(ρ₀) in 𝔹. So the claim holds for small ρ₀ and n ≥ n(ρ₀). θ_ref := dir L_{Q₀}.

*The runs considered.* 𝒬 := the set of the clean runs Q ⊂ Q₀ with |Q| ≥ N₁ and |dir L_Q − θ_ref| ≤ 4η/|Q|. As in 6.7: *(6.9) if Q ∈ 𝒬, Q′ ⊂ Q is clean, N₁ ≤ |Q′| ≤ ¾|Q| and |dir L_{Q′} − dir L_Q| ≤ η/|Q′|, then Q′ ∈ 𝒬.*

*Bad runs.* Q ∈ 𝒬 is **bad** if cost(Q) ≤ (c_\* − ε/2)|Q|. Q₀ is bad, as a(α₀) + ε/2 < c_\* − ε/2. There are finitely many runs. **Let Q\* = Q\*_n be a shortest bad run,** N := |Q\*|. Pass to a subsequence for which N/√D_n has a limit λ ∈ [0, ∞]. *We show in each case that Q\* isn't bad for large n.*

**The tilt.** *Let Q ∈ 𝒬, and let t be the direction of a side of F that is in Q₀ or at most 20 sides away from it, or of the chord of a run of such sides. Then for large n*

 t − dir L_Q = 30° + x mod 60° with |x| ≤ x_B.  (9.18)

For t is within ρ₀/2 + o(1) of α₀ + 90° (C5, C6), dir L_{Q₀} within ρ₀ of θ_E, τ_E(α₀) = α₀ + 90° − θ_E within x₀ of 30°, and dir L_Q within 4η/N₁ ≤ x_B/2 of dir L_{Q₀}. The sum of these is ≤ x₀ + 2ρ₀ + x_B/2 + o(1) ≤ (13/16)x_B + o(1).

**Room below the rim.** *For large n the following holds. If g ∈ ∂F and u is a unit vector within .1 of an outward normal of F at g, then g − tu ∈ F for 0 ≤ t ≤ R/2.*  (9.19)
By C5 g/|g| is within .11 of u and |g| = (1 + o(1))R. So |g − (R/2)u|² ≤ (1 + ¼ − cos .11 + o(1))R² < .36R². So g − (R/2)u lies in F, which contains the disk of radius (1 − o(1))R; and F is convex.

**Rows over the rim.** Let Q be a run of N consecutive sides (any N ≥ 1 in this paragraph), Q⁺ the run Q with 20 more sides at each end, N⁺ := N + 40 ≤ D/50, and suppose that **the rim over Q⁺ stays within δ² of its chord.** Take the frame in which this chord runs from 0 along the positive x-axis and F lies below the rim over Q⁺. So F ⊂ {y ≤ δ²}: over Q⁺ by assumption, and beside it F lies below the lines of the first and the last side of Q⁺, which fall outwards from y = 0 or are level. Let v_0 = 0, v_1, …, v_{N⁺} be the vertices of Q⁺ from left to right.
*The vertices follow a unit row:* |v_i − (i, 0)| ≤ 1.1δ². For the rim over Q⁺ is a concave graph between 0 and δ². If the j-th side from the left end has a positive slope, the first j sides rise at least as steeply, by ≤ δ² in all; so its slope is ≤ 1.01δ²/j. In the same way a negative slope of the j-th side from the right end is ≥ −1.01δ²/j. So 1 − cos of the slope angle, added over all sides, is ≤ Σ_j(1.01δ²/j)² ≤ 2δ⁴, however large N is.
*The rows.* Row 1 consists of the points p_i := (i − ½, h + δ), 1 ≤ i ≤ N⁺, one over each side of Q⁺. Row j, for 2 ≤ j ≤ J₀ := ⌈2ιN/h⌉ + 20, consists of the points (m + j/2, jh + δ), m ∈ ℤ, with abscissa in [0, N⁺]. All rows lie in one unit lattice U⁺ of direction 0. **Y := A ∪ (all rows).**
(i) *Y is 1-separated.* The rows j ≥ 2 are more than 1 above F. Let a_i be the apex, outside F, of the equilateral triangle over the side v_{i−1}v_i. By the claim in the proof of Lemma X2 every point z of A is at distance ≥ 1 from a_i: that proof uses only the two ends of the side, and that A lies on one side of its line. a_i is within 2.2δ² of (i − ½, h), as it is v_{i−1} plus v_i − v_{i−1} turned by 60°, so it is ≥ h − 3.2δ² higher than z. So |z − a_i − δe_y|² ≥ 1 + 2δ(h − 3.2δ²), and |z − p_i| ≥ 1 + .8δ − 2.2δ² > 1 + δ/2.
(ii) *The triangles of A stay.* Let 𝒯 be the fixed Delaunay triangulation of A and B′ the closed circumdisk of one of its triangles. It has radius ≤ 1 and its centre in F (C3). Let z ∈ B′ lie outside F. The segment from the centre to z leaves F through a side of F; the line of this side meets B′ in a chord which lies in the side, as no end of the side is inside B′. The centre isn't on this chord: it would be a diameter of B′, which is ≥ 2/√3 long, and the side has length 1. So z lies in the smaller part which the chord cuts off from B′, and so within ½ of F. But the rows are at distance ≥ h + δ − δ² > ½ from F. So the closed circumdisks of 𝒯 contain no point of the rows, and there is a Delaunay triangulation 𝒯_Y of Y that contains 𝒯. We take it.
(iii) *Between the rim and row 1.* The triangles v_{i−1}v_ip_i (1 ≤ i ≤ N⁺) and p_ip_{i+1}v_i (1 ≤ i < N⁺) have sides between 1 and 1 + 2δ and circumradii < .6. Their closed circumdisks contain no other point of Y: other points of the rows are further than .6 from the centres; the part of the first disk on F's side of the line v_{i−1}v_i is the smaller one, cut off by a chord of length 1, so its points other than v_{i−1}, v_i are at distance < 1 from one of these; and the part of the second disk below y = δ² lies within 2δ of v_i. So they are triangles of 𝒯_Y. They are admissible, and each has excess ≤ δ.
(iv) *Above row 1* all unit triangles of U⁺ with corners in the rows are triangles of 𝒯_Y, as every pair at distance 1 is an edge (proof of Lemma S2).
So the following holds, with N⁺ and J₀ as above:

 every triangle of 𝒯_Y that contains a point z with 2 ≤ x(z) ≤ N⁺ − 2 that lies in F, or on or above the rim over Q⁺ with y(z) ≤ J₀h, is a triangle of 𝒯, or one of two triangles for each side of Q⁺ with excess ≤ δ each, or a unit triangle; so it is admissible; and these triangles cover all such points.  (9.20)

**A box on the rim.** Keep Q, Y and the frame, and let moreover 300 ≤ N ≤ C_N√D_n with a number C_N that doesn't depend on n. By C5 (b) and C7 the end radii of col(Q) make angles ≤ 4D^{−1/4} with e_y for large n. So with κ₁ := 21 + D^{−1/4}N and ℓ := N − 2κ₁ the box

 B := [20 + κ₁, 20 + κ₁ + ℓ) × [−2ιℓ, 2ιℓ)

has its part in F inside col(Q), at distance ≥ 20 from the two end radii. It has the least height allowed, 4ιℓ. A point z of its 10-neighbourhood has 2 ≤ x(z) ≤ N⁺ − 2 and |y(z)| ≤ 2ιℓ + 10 ≤ J₀h; and if it isn't above the rim, it lies in F by (9.19), with u = e_y. So (9.20) gives (G1). If ιℓ ≥ 3, the triangles with centroid in the upper collar B⁺ are unit triangles, and all sites of U⁺ in B⁺ belong to Y; so (G2) and (G3) hold at the top, with L⁺ = U⁺ of direction 0. And of the triangles of 𝒯_Y with centroid in B all but those of 𝒯 have together an excess ≤ δ(2ℓ + 4) ≤ 3δN. So

 e(B) ≤ Σ{ex(T) : T a triangle of A with centroid in B ∩ F} + 3δN; and, if ιℓ ≥ 3 and |x| ≤ 1/100, B is good for (η, x) as soon as its lower collar satisfies (G2) and (G3).  (9.21)

**(F) λ = 0.** Here Q = Q\*. By C7 the run made of Q\* and N more sides at each end turns by ≤ (6N + 4.6√D + 4)/D, and N times this tends to 0, as N = o(√D). So the rim over this longer run lies within o(1) of the line of the chord of Q\*⁺; in particular rows can be laid, and (9.21) holds. For a point z of the lower half of B the nearest point of ∂F is at distance ≤ 2ιℓ + 1 < N/2, so by (9.19) it is on the rim over the longer run, and the depth of z is −y(z) + o(1).
*The lower collar.* Its points have depths in [ιℓ − o(1), 2ιℓ + o(1)] ⊂ [ιN/2, 3ιN]. As Q\* is clean, (G2) holds: ϑ₁N ≤ (ιb/32)·2ℓ = ϑℓ, with the ϑ = ιb/16 of 9.4. L⁻ := L_{Q\*} fits A up to η₂/2 with misfit ≤ ½η₂ι²N² at the depths in [ιN, 2ιN]. What the lower collar has at depths < ιN is a strip of height ≤ ι(N − ℓ) + 1 ≤ 2D^{−1/4}N + 2. It holds ≤ C(N + D^{−1/4}N²) points and sites, which is ≤ ¼η₂ι²N² as N ≥ N₁ and n is large. As N² ≤ (4/3)ℓ², L⁻ fits with misfit ≤ η₂ι²ℓ². Its direction in this frame is 30° + x, |x| ≤ x_B, by (9.18). (The sign of x doesn't matter: −(30° + x) ≡ 30° − x mod 60°.)
So B is good for (η, x), and ℓ ≥ N/2 ≥ N₀. The triangles of A in (9.21) have their centroids in col(Q\*) at depths ≤ 3ιN, so they are counted in cost(Q\*). By Proposition B, for ε/4,

 cost(Q\*) ≥ e(B) − 3δN > (c_\* − ε/4)ℓ − 3δN ≥ (c_\* − ε/2)N,

as N − ℓ ≤ 42 + o(N) ≤ .05εN and 3δ ≤ ε/16. So Q\* isn't bad.

**(H) 0 < λ < ∞.** Take the block of 6.3 for Q_n = Q\*: H_n = √D_n; the frame in which e_x is the direction p_n of the middle side of Q\*, e_y its outer normal, and the left end of Q\* is at 0; G = (0, λ) × (−3ιλ, 0), 𝓡 = (0, λ) × {0}; m, m̄, J and the classes. As there E_p is the class with √D_n·d(θ_E^n, p_n) bounded, if there is one, and E_θ the class with √D_n·d(θ_E^n, Θ_n) bounded, Θ_n := dir L_{Q\*}. (6.3 asks for this that Q\* is clean, that cost(Q\*) ≤ N, and that the tilt p_n − Θ_n stays away from 0 mod 60°; the last by (9.18).) A triangle whose scaled centroid is in a compact part of G ∪ 𝓡 is counted in cost(Q\*) for large n. As Q\* is bad,

 m̄(G ∪ 𝓡) ≤ (c_\* − ε/2)λ.  (9.22)

*The strip.* Let 𝒮 := (0, λ) × (−2ιλ, −ιλ). As in 9.5 (a), with L_{Q\*} for L⁺: E_θ exists and fills 𝒮 but for an area ≤ |𝒮|/16. As Q\* is clean, m(𝒮) ≤ ϑ₁λ, so H¹(J ∩ 𝒮) ≤ ϑ₁λ/b ≤ ιλ/32 by Proposition 3.10. So as in 9.5 (d), with 𝒮 for the collar: for almost every s ∈ (0, λ) the line V_s := {s} × (−3ιλ, 0) meets E_θ in 𝒮 in positive length. (Otherwise the levels that meet J would fill ≥ 15/16 of the height ιλ.) 9.5 (c) and (f) hold for this block too, as their proofs use only Proposition 2.1 (c), Lemma 2.2 and Proposition 3.10.
*The uppermost interval.* *For almost every s the uppermost of the intervals of V_s lies in the class with the trace at (s, 0).* Let S_ij be the set of the s for which {s} × (−1/j, 0) lies in E_i up to length 0. By 9.5 (c) these countably many measurable sets cover almost every s. Let s₀ be a density point of S_ij. For r < 1/j the part of G within r of (s₀, 0) that isn't in E_i has area ≤ r·|(s₀ − r, s₀ + r) ∖ S_ij| = o(r²). So E_i has the trace at (s₀, 0).
We show that *for almost every s ∈ (0, λ) and all small ρ there is a compact set K_ρ(s) ⊂ [s − ρ/2, s + ρ/2] × (−3ιλ, 0] with* m̄(K_ρ(s)) ≥ (c_\* − ε/4 − 3δ)ρ. For s with the properties above and x := (s, 0) as in Lemma 2.3 for h_c = ι and in Proposition 3.11 there are three cases.
 1. *The trace at x is E_θ.* Let ρ be small and Q_ρ the run of the ⌊ρ√D_n⌋ sides round the place s√D_n. Together with 20 more sides at each end it turns by ≤ (2ρ√D + 4.6√D + 100)/D, so for small ρ and large n the rim over Q_ρ⁺ stays within ρ(2ρ + 5) ≤ δ² of its chord. So (9.21) holds for Q = Q_ρ. The scaled lower collar of the box B lies within o(1) of [s − ρ/2, s + ρ/2] × [−2ιρ, −ιρ], so for large n in the collar S(x, ρ) of 2.4 for h_c = ι. By Lemma 2.3 m(S(x, ρ)) = o(ρ), and L_{x,ρ} fits A there up to σ(ρ) with misfit ≤ σ(ρ)(ρ√D_n)², with a direction within (K(x, ρ) + 1)/√D_n of θ_{E_θ}^n, so within (K(x, ρ) + K₁)/√D_n of Θ_n, K₁ independent of ρ, and ρK(x, ρ) → 0. In the frame of B Θ_n is 30° + x′ with |x′| ≤ x_B, by (9.18) and the remark on the sign in (F). So for small ρ and n ≥ n(s, ρ) the lower collar satisfies (G2) and (G3) with L⁻ = L_{x,ρ}, for (η, x′). By Proposition B e(B) > (c_\* − ε/4)ℓ, ℓ = (1 − o(1))ρ√D_n. With (9.21) the triangles of A with centroid in B have excess ≥ (c_\* − ε/4 − 3δ − o(1))ρ√D_n. Their scaled centroids lie within o(1) of K_ρ(s) := [s − ρ/2, s + ρ/2] × [−2ιρ, 0].
 2. *The trace at x is E_p.* From the top down V_s has an interval of E_p, the uppermost, and below it one of E_θ. Choose a pair with the fewest intervals between them, as in 9.5 (e). *If they are neighbours,* let q be their common end. If the slope there is > 100, m(b_ρ(q)) ≥ 20ρ. If it is ≤ 100, then for almost every such s the box √D_n·b_ρ(q) is good for (η, x′), x′ as before, for small ρ and n ≥ n(q, ρ), in the frame of the block: the proof of 9.5 (g) uses of the two classes only that √D_n times the distance of θ_{E_p}^n from the direction 0 of this frame, and of θ_{E_θ}^n from Θ_n, is bounded. So Proposition B gives m(b_ρ(q)) ≥ (c_\* − ε/4)ρ. *If they aren't neighbours,* V_s has two crossings, and their boxes have together m ≥ (2b − o(1))ρ, 2b > c_\*. K_ρ(s) is the box, or the union of the two.
 3. *The trace at x is another class E′.* Then √D_n·d(θ_{E′}^n, p_n) → ∞, and the sides over the block have directions within C(λ)/√D_n of p_n. So by Lemma 2.3 (ii) hypothesis (3.9) of Proposition 3.11 holds at x, as in 6.6, and the disk B̄(x, ρ/2) has m̄ ≥ (b − o(1))ρ. Below the uppermost interval, which is in E′, V_s meets E_θ. So it has a crossing, whose box has m ≥ (b − o(1))ρ. K_ρ(s) is the union of this box and the part of the disk in G ∪ 𝓡; together ≥ (2b − o(1))ρ.

By Vitali's theorem on (0, λ), as in (9.12), m̄(G ∪ 𝓡) ≥ (c_\* − ε/4 − 3δ)λ ≥ (c_\* − (5/16)ε)λ, against (9.22).

**(T) λ = ∞.** Here the proof of case (T) in 6.7 applies, from its beginning to (6.11), with N₁ for N₀. It uses of Q\* and 𝒬 only these properties, all of which we have:
- Q\* ⊂ Q₀ and |Q₀| = (ρ₀ + o(1))R with ρ₀ ≤ 1/60; and cost(Q\*) ≤ |Q\*|, as Q\* is bad. (For the block G over an arc 𝓡 of length 1 of a circle, with M = 1.)
- |Q\*|/√D_n → ∞. (For (T1), with C6 and Proposition 3.11: m̄ has density ≥ b at almost every point of the rim.)
- Q\* is clean with a constant < bι/2, and L_{Q\*} fits its strip. (For the class E_θ, which fills the strip but for a share ≤ 1/16 as in (H), and for (T2): below almost every rim point without the trace E_θ the radial segment meets J, since otherwise m of the strip would be ≥ bι/2.)
- (6.1) and (6.9), and that a run in 𝒬 shorter than Q\* isn't bad. (For (T3): for almost every rim point x with the trace E_θ the runs of small scaled length round x are, for large n, in 𝒬 and shorter than Q\*.)

So with 𝒦₀ := the set of the rim points with the trace E_θ and 𝒦₀^c the rest we have (6.11): for every δ′ > 0 there are finitely many disjoint runs Q′_j ⊂ Q\*, of any prescribed smallness of their scaled lengths ρ_j, that cover 𝒦₀ up to length δ′ and meet 𝒦₀^c in length ≤ δ′, such that

 cost(Q\*)/|Q\*| ≥ Σ_jcost(Q′_j)/|Q\*| + (2 − ι)b(|𝒦₀^c| − δ′) − o(1), and cost(Q′_j) > (c_\* − ε/2)|Q′_j| for every j and every large n.

Both are used at the same n. The rest is as in 6.7, with c_\* − ε/2 for g₀ − 2ε and without exceptional sides. Let m̂ be the weak limit, on the closed block, of 1/|Q\*| times the excess counted in cost(Q\*).
*Case 1: |𝒦₀^c| > 0.* (2 − ι)b ≥ .4067 > c_\* + .05 by (9.2). So cost(Q\*)/|Q\*| ≥ (c_\* − ε/2)(1 − 2δ′) + .05(|𝒦₀^c| − δ′) − o(1). For small δ′ and large n this is > c_\* − ε/2.
*Case 2: |𝒦₀^c| = 0 and m₁ := m̂(closed block ∖ closed rim) > 0.* Choose all ρ_j so small that the part of the block at depths > 4ι·max ρ_j has m̂-mass ≥ m₁/2. This part is relatively open in the closed block. For each n its excess is counted in cost(Q\*) and in no cost(Q′_j), and by weak convergence for this part alone it is ≥ (m₁/2 − o(1))|Q\*|. Add it, at the same n, to the inequalities of the Q′_j: cost(Q\*)/|Q\*| ≥ (c_\* − ε/2)(1 − δ′) + m₁/2 − o(1). For small δ′ and large n this is > c_\* − ε/2.
*Case 3: m̂ is carried by the closed rim.* Then the triangles with centroid at depths in [ι/8, 3ι]·|Q\*| have excess o(|Q\*|). Cut Q\* into two halves Q′, Q″, of lengths ≤ ¾|Q\*| (for odd |Q\*| see the remark in 6.7). For large n both are clean. By Corollary D3′, for a chain of disks at depths in [ι/2, 2ι]·|Q\*| over Q\*, one unit lattice fits the strips of Q\*, Q′ and Q″ together up to o(1); so by (6.1) dir L_{Q′} and dir L_{Q\*} differ by ≤ η/(4|Q′|) + η/(4|Q\*|) ≤ η/|Q′|, and the same for Q″. By (6.9) both are in 𝒬; both are shorter than Q\*, so not bad; and cost(Q\*) ≥ cost(Q′) + cost(Q″) > (c_\* − ε/2)|Q\*|.
In every case Q\* isn't bad, a contradiction. ∎ (Theorem G)

*Why 6.2 to 6.6 aren't needed here.* At a general tilt the rim over its own lattice is compared with a wall, w, and the boundary between E_p and E_θ with a calibration. Near 30° both are boxes with a row's lattice on top, and Proposition B prices them at once.

## 9.10 Proof of Theorem 0.1

Suppose that there are bare hoops of arbitrarily large diameter that are minimal optima. Take a sequence of them with D_n → ∞ and the subsequence of Section 2.5. By Theorem 8.1 one class E fills the open unit disk up to area 0, and K_E is the whole circle up to length 0.

Put γ := ½(c_\* − C0)². By (9.1) γ > 0. U(c_\*) = c_\* − 2γ. By Lemma X4 there is x₂ ∈ (0, 1/100) with

 w(30° + x) ≤ c_\* − γ for 0 < |x| ≤ x₂,

and by Theorem G with ε = γ/2 we may take x₂ so small that also a(α) ≥ c_\* − γ/2 at almost every α with d(τ(α), 30°) ≤ x₂.

Let S := {α ∈ [0, 2π) : d(τ_E(α), 30°) < x₂} and K := K_E ∖ S. S has length 12x₂ > 0. K is a measurable subset of K_E, and [0, 2π) ∖ K is S up to length 0. By (7.1) and Theorem 5.1

 ∫_0^{2π}a(α)dα ≤ μ(closed disk) ≤ ∫_K a(α)dα + ∫_S w(τ_E(α))dα.

∫_Ka is finite. So ∫_S a(α)dα ≤ ∫_S w(τ_E(α))dα. But at almost every α ∈ S we have τ(α) = τ_E(α) ≠ 30°, so a(α) ≥ c_\* − γ/2 and w(τ_E(α)) ≤ c_\* − γ. So (c_\* − γ/2)·12x₂ ≤ (c_\* − γ)·12x₂, a contradiction.

So there is D₀ such that no bare hoop of diameter ≥ D₀ is a minimal optimum. By Corollary 1.2 there is n₂ such that for every n ≥ n₂ every optimum of size n contains three points at mutual distance 1. ∎

Self-check of 9.9 and 9.10. *Units:* cost(Q)/|Q| is an excess per side, m̄ in units of H_n, a and w per unit of length. *Order:* Section 9.11. *Where minimal optimality enters:* C3 (admissible triangles that cover F, their centres in F), C5 (b), C6, C7, and Sections 1 to 8.
Exists: "the point α₀": a set of positive length and properties that hold almost everywhere; "20 more sides": F has ≥ 3D sides; "the side through which the segment leaves F" (ii): as in C1; "a triangulation 𝒯_Y that contains 𝒯": the closed circumdisks of 𝒯 hold no point of the rows; "a shortest bad run": finitely many runs, Q₀ is one; "L_Q": (6.1), one is chosen; "the class with the trace": Lemma 2.2 (b); "a crossing below the uppermost interval": E_θ in 𝒮. Cases at a boundary: |Q\*| = N₁ (case (F)); λ = 0 with |Q\*| → ∞ (case (F)); E_p missing (cases 1 and 3 only); Q\* at an end of Q₀ ((9.18) allows 20 more sides); a point of A at the apex distance exactly 1 (then ≥ 1 + δ/2 after the shift); 𝒦₀ of length 0 (case 1, no short runs); τ_E(α) = 30° (six values of α, left out); x₂ in Theorem G and in Lemma X4 is one number, the smaller; D₀ isn't explicit.

## 9.11 The order of the constants in Sections 5, 6 and 9

In each line a constant depends only on those before it and on absolute constants (C, c, c₁, σ_a, σ_\*, b, c_\*, C0). "x" is a point of the rim or of J, "n" means: n large, after everything before. The lists in 5.2, 6.7 and 9.9 say the same in more detail.

| where | the order |
|---|---|
| Theorem 5.1 (Section 5.2) | ε → δ = 4√ε, h_c → for each τ ∈ 𝒢 the wall W(τ), with T(τ), S(τ), then N(τ) → the finitely many intervals I_i → the finitely many windows: x_l, S(x_l), then ρ_l → n |
| Lemma 6.2 | η, τ₀ → r, R₁ → the run Q, h_c, L, τ |
| Lemma 6.4 | η, τ₀ → h_c, δ, R₂, L₀ → r, with r(R₂ + 2) ≤ cη → B and the runs Q_n → φ (for a subsequence of n) → ν₁, ν₂, λ₁, λ₂ → ε′ → n → the windows W_i with ℓ_i, and τ → M₀ |
| Proposition 6.3 | ι → η₀(ι) → η → R₂ (Lemma 6.4) → r, ϑ (they depend on ι, η, τ₀, not on λ, B) → λ, B → a point x → ρ → n |
| Theorem 6.1 (Section 6.7) | ε → α₀, and with it τ₀, g₀ → ι → η → r, R₁ → ϑ, then N₀ (of 6.7) → ρ₀ → n → the runs Q₀, Q\* → a subsequence and its limit λ; in (T) δ′, then the runs Q′_j with ρ_j, then n |
| Lemmas X2, X3, X4 | η → P^0, with T_S and 𝒩; J → T₂ → N₁ (of X3) → δ₁ |
| Proposition B | ι, ε, η → ϑ = ιb/16, η₂ = c₁ιη → N₀ (Lemma S1) → x_B |
| in 9.5 (g) | a point q of J → ρ → n |
| Lemma A | q, η′ → h_c, δ = C₂√η′, R₂ → ρ′ → n, with ℓ = ρ′ℓ_n → M₀. Then M₀ → ∞, n → ∞, ρ′ → 0, η′ → 0, in this order |
| Theorem G (Section 9.9) | ε → ι = 1/100, η, η₂ → N₀, x_B (Proposition B for ε/4) → x₀ = x_B/4 → δ → ϑ₁ → N₁ (of 9.9) → α₀ → ρ₀ → n → Q₀, Q\*, λ; in (H) s, then ρ, then n; in (T) as in 6.7 |
| Section 9.10 | c_\* → γ → x₂ → n |

*No circle.* N₀ (Lemma S1) doesn't depend on x: the lemma speaks of all |x| ≤ η/ℓ. x_B depends on ε, ι, η, which 9.9 chooses before it, and on N₀, not the other way. N₁ of 9.9 depends on x_B. ε, ι, η mean in Section 9 other numbers than in 6.7: Theorem G is applied after Theorem 8.1, and only the statement of Theorem 8.1 is used, not its constants. Many letters have more than one value, each fixed where it stands, for example ε, ι, η, ϑ, δ, N₀, N₁, r, R₂, h_c, m̂ and K₁. Where two values of one letter meet (as those of r in 6.3 and those of ε, η, ϑ and N₀ in 9.9), the place says which is meant.

---

# Appendix A. The certificates

Everything that a computer decided. "Exact" means integers or rational numbers throughout; "interval" means floating point with proved or stated bounds on every rounding. None of it is checked in Lean. Paths are under `data/erdos-99/hoop/`, commands are run in the folder of the program unless a path is given.

| certificate | used in | statement | data file | programs (authors) | arithmetic | re-run for the first version of this text (program II of A.1 again since then) |
|---|---|---|---|---|---|---|
| A.1 `FLOOR2:CERT21` | Theorem 3.5, so b = .2044 | Φ_R, Φ_A satisfy (C) | `floor2/coef/R21b.txt`, `A21b.txt` | `floor2review/own/own.cpp`, `own_tune.cpp`; `../codexcore/certificate/cert2_safe.cpp`; `floorsreview/own/third.cpp` (3 authors) | interval; the sums over the waves in double precision with charged errors (in programs II and III, and in the search over the positions of program I) | I, and II in its first version, all parts closed; II in its present version and III closed both tables once |
| A.4 flat walls | Lemma 4.8, so f°, F₁, η, η₂ | 568 lists, 7 families | `chain/h5/cert_small.json`, `wallgap/walls.json` | lists: 4 programs by 4 authors (three below, and `chain/r3/check_walls.py`); families: 2 programs by 2 authors | exact integers | all, 0 lists refused |
| A.6 numbers | (4.10), Lemma 4.11, κ | means of f°, final inequalities | A.4 | `chain/h5/final_numbers.py`; `chain/r3/check_walls.py` | exact | all pass |

(A.2, A.3 and A.5 of the second version belonged to its Appendix E, which this version doesn't need; their numbers aren't used again.)

What each kind of certificate rests on besides its program: A.1 on IEEE arithmetic, and for `own.cpp` on libm's sin, cos (error ≤ 3·10⁻¹⁶) and acos (error ≤ 10⁻¹⁵) and libquadmath, for `third.cpp` on the same with larger errors allowed (A.1, *Trusted*); `cert2_safe.cpp` uses in its proof part no library sine or cosine, and acos only for guesses that it checks.

**A.6, details.** `python -X utf8 -B data/erdos-99/hoop/chain/r3/check_walls.py data/erdos-99/hoop/chain/h5/cert_small.json data/erdos-99/hoop/wallgap/walls.json` (from the workspace root, 42 s): greatest f° .3930583, mean of f° .3654507, mean of (f° − .3540)⁺ .0127134, mean of (f° − .3750)⁺ .0021032, κ = .15465648; eight lowered numbers are refused.

## A.1 The two wave certificates (Theorem 3.5)

**What is checked.** Condition (C) of section 3.1.2 for the functions Φ_R and Φ_A: F(T) ≤ ex(T) for every admissible triangle T (sides ≥ 1, circumradius ≤ 1), at every turn and position. Method, variables, box tests and rounding: sections 3.2.1 to 3.2.4. Interval arithmetic, not exact arithmetic: only the coefficients, the mirror and the zero shapes are exact.

**Files** (under `data/erdos-99/hoop/`):

| what | file | sha256 |
|---|---|---|
| Table R | `floor2/coef/R21b.txt` | d0efb5f7b69eb63d99356ae02cc88e1bbbb25b093d23af24757a3986f883daf7 |
| Table A | `floor2/coef/A21b.txt` | da278d3f8dc8d16f6109ca48b8378da67ccf47b0a7c9140e07840fe8e8df42c8 |
| program I (first author) | `floor2review/own/own.cpp` | 3002f6649cd62d9e03ae1ad2a5707e019ae3dd64e31310f2b2e030c9f7accc49 |
| program I with three options for choosing starting boxes | `floor2review/own/own_tune.cpp` | 4fae5b04672ee01e817b2e1443fef9a5228728a54d8f03ca2780b6affead9a0f |
| program II (second author; one test made sharper by a reader, then five places of the code repaired, see below) | `../codexcore/certificate/cert2_safe.cpp` | 7ed1c5f697719258c994626bd03eb849cde378de7c63b396a048d45c67f7f622 |
| program II, the parent, without these five repairs | `wholereview2/certs/cert2_tight.cpp` | 0ad5febf6376ece7fcc9ea8b2a64bac87cc1fd946fda96705e26974ca1f7fc86 |
| program II, first version | `floor2/cert2.cpp` | 2ee10e070aea3a333b51e5649ea88e0f960960a0069bdd6c0a3a8dcc3b71279d |
| program III (third author) | `floorsreview/own/third.cpp` | c814f4cfc2a5c26491098e33bc7afd8f61942438066dcd37a2acac0719a3aab3 |

*File format.* First line: number of waves K = 21, J = 3, denominator 2²⁰, direction of the mirror line in degrees. Then for each wave p, q and the pairs (real part, imaginary part) of c, α₀ (always 0), α₁, α₂, α₃, β₁, β₂, β₃. Tables R and A of section 3.2 were copied from these files by a script (`chain/h4/mktable.py`), which also prints the constants of Theorem 3.5.

**Commands** (Linux, g++; all files in one folder; `<n>` = number of cores):

```
g++ -O3 -march=native -fopenmp -ffp-contract=off -fno-fast-math -DKM=24 -o cert2_safe cert2_safe.cpp
./cert2_safe R21b.txt 1024 0 64 64 <n>
./cert2_safe A21b.txt 1024 0 64 64 <n>

# self-test with the compiler's checks for undefined behaviour
g++ -O1 -g -march=native -fopenmp -ffp-contract=off -fno-fast-math -DKM=24 -fsanitize=undefined,bounds -fno-sanitize-recover=all -o cert2_ubsan cert2_safe.cpp
./cert2_ubsan <file> 1024 selftest 1 200

g++ -O3 -march=native -ffp-contract=off -fopenmp -DNL=32 own.cpp -o own32 -lquadmath
./own32 R21b.txt 1 1 <n>                                  # all shapes

g++ -O3 -march=native -ffp-contract=off -fopenmp -DNL=32 own_tune.cpp -o part32 -lquadmath
MIRROR=1 PART=<i>/6 ./part32 <file> 1 1 <n>               # i = 0, ..., 5: half the shapes in six parts

g++ -O3 -march=native -fopenmp -ffp-contract=off -fno-fast-math -o third third.cpp -lquadmath
./third <file> 1024 <n>
```

A run proves its part if its last line begins with "CLOSED".

**Results.** Every run at C = 1.

| program, table, shapes | boxes | time on file | re-run for the first version of this text | outcome |
|---|---|---|---|---|
| II, R, half by the mirror | 20,081,346 | 439 s on 5 cores | not repeated | CLOSED |
| II, A, half by the mirror | 18,064,677 | 450 s on 5 cores | not repeated | CLOSED |
| II, the parent, R, half by the mirror | 20,081,346 | 760 s on 2 cores | not repeated | CLOSED |
| II, the parent, A, half by the mirror | 18,064,677 | 701 s on 2 cores | not repeated | CLOSED |
| II, first version, R, half by the mirror | 20,081,346 | 418 s on 6 cores | the same, 334 s on 6 cores | CLOSED |
| II, first version, A, half by the mirror | 18,064,677 | 390 s on 6 cores | the same, 270 s on 6 cores | CLOSED |
| III, R, half by the mirror | 359,643,610 | 2410 s on 10 cores | not repeated | CLOSED |
| III, A, half by the mirror | 358,917,444 | 2518 s on 10 cores | not repeated | CLOSED |
| I (`own.cpp`), R, all shapes | 209,676,824 | 5388 s on 6 cores | not repeated; replaced by the next line | CLOSED |
| I (`own_tune.cpp`), R, half by the mirror, six parts | 144,917,477 | none | new, 2885 s on 6 cores | CLOSED |
| I (`own_tune.cpp`), A, half by the mirror, six parts | 127,079,915 | 4339 s on 5 and 6 cores | the same in every part, 2302 s on 4 and 6 cores | CLOSED |

"The same": the number of boxes and all other printed counts (boxes closed by (V), at a zero shape, moved to a face, dropped) are equal to the saved output's. Logs of program II: `../codexcore/certificate/safe_R.log`, `safe_A.log`, of its self-tests `ubsan_R.log`, `ubsan_A.log`, of the whole run `safe_run.log` (script `run_safe.sh`); of its parent: `wholereview2/certs/tight.log`; of program III: `floorsreview/own/job6.log`. Logs of the re-runs: `chain/h4/rerun/rerun_cert2.log` (first version), `rerun_own_R.log`, `rerun_own_A0.log`, `rerun_own_A15.log` (parts 3 to 5 also in `rerun_own_A345.log`),`rerun_own_controls.log`. Saved outputs: `floor2/cert2_R21b_A21b_out.txt`, `floor2/cert2_controls21_out.txt`, `floor2review/own/run21.log`, `partA2.log`, `partB.log`.

**Program II and its parent.** `../codexcore/certificate/mk_safe.py` makes `cert2_safe.cpp` from `cert2_tight.cpp` by five changes, which repair coding points that OpenAI Codex named (`CODEX_REPLY.md` there). (1), (2) At two places the entrywise maximum of two tables was taken with one pointer that ran on from row to row of an array, which C++ leaves undefined; now there are loops over the rows. (3), (4) The range of the two guesses that come from the library's arccosine is checked; the program stops if one is out of range. (5) The rule at the zero shapes holds in charts 1 and 2 only. Nothing is loosened. On both tables all printed counts are those of the parent, the number of boxes closed at a zero shape too; so the parent never used this rule in chart 3. The self-tests of the present version, compiled with the checks for undefined behaviour and for the bounds of arrays, ran clean (171 and 169 random boxes, no sampled value above its bound).

**Two programs by two authors agree** on both files. They share the statement and the coefficient files. The mirror is used by program II, and by the runs of program I marked "half"; the full run of program I on Table R is without it.

**A third program,** `floorsreview/own/third.cpp`, by a third author, in the half angles of Lemma 3.7 and without face steps, closed both tables at C = 1 (359,643,610 and 358,917,444 boxes, half the shapes by the mirror). In *Rounding*: its bounds of the derivatives on a box are intervals; the values and derivatives at the centre are in double precision, with fixed charges for their errors; the reasons for its charges stand in its author's review (`floorsreview/REVIEW_SK287.md`), not here. So Theorem 3.5 rests on programs I and II; program III is a further check.

**Controls** (the claim F ≤ (965/1024)·ex, 965/1024 = .9424, is false: the largest F/ex found is .97546 for Table R, at a triangle with sides 1, 1.0834, 1.0955, and .95144 for Table A, at one with sides 1, 1.0395, 1.0840; found by float searches, each point evaluated again in 60-digit decimals from (3.1) and (3.3) (`chain/own/peaks_0_3_out.txt`, `spikes_out.txt`); lower bounds of the true suprema). Program II, in its first version, does not close at 965/1024 on either file, and neither does program I. (This control wasn't repeated with the later versions: the sharper test only sends more boxes to be halved, and the five repairs loosen nothing.) Program I stops where F/ex is about .937 and .931 (floats): its cells of positions are too coarse there for so small a margin, so its control shows a resolution limit, not a violation found.

**Trusted:** g++, IEEE double precision; for program I also libm's sin and cos to within 3·10⁻¹⁶, acos to within 10⁻¹⁵, and libquadmath (program III too uses libquadmath, and libm's sin and cos to within 10⁻¹⁵, acos to within 2·10⁻¹⁵). Not checked in Lean.

## A.4 The certificates of section 4 (Lemma 4.8)

Two data files and one computation. Lengths in the files are integers in units of 2⁻⁴⁰, written u. A pair (i, j) is the site i(1, 0) + j(1/2, h) of L₀.

**A.4.1 The list file, Lemma 4.8 (a).** `cert_small.json`, sha256 30ae1232a1d33f3ea364e679bc58d9259b512a6d7d3117a79f1db3445aa5bbf9, 0.90 MB.

*Format.* `templates` is a list of pairs {R, A}: R the sites of Z as pairs (i, j), A the points as pairs (x, y) in u. `cells` is a list of {m0, m1, w}: the cell [m0, m1]·(π/28800) and its windows [index of the template, lo, hi], lo and hi in u. There are 568 cells, no two with a common inner point, of 1, 2, 4, 8, 16, 32, 64 unit cells (14, 19, 119, 359, 42, 10, 5 of them); 1390 windows; 1335 templates, with 22699 points and 20609 sites in all, at most 52 points and gain 1 to 5 each. The longest list has 16 windows, 421 of the 568 have one or two.

*What is checked, for each cell Φ = [φ₀, φ₁].*

1. (T): |a − a′|² ≥ 2⁸⁰ for the integer coordinates; g(T) = |A| − |Z| ≥ 1; the sites of Z are different.
2. The sets E(T) and K(T₁, T₂). For a point d = (x, y) (a point of A, or a difference of two) and a site (i, j) the number |d − (i, j)|² − 1 is p − q√3 with rational p, q; its sign is read off p² and 3q². Only sites in a block of rows and columns round d can be at distance < 1, so the sets are found completely.
3. (W1) and (W2) for all φ ∈ Φ. For a fixed vector v the function φ ↦ ⟨v, n(φ)⟩ = |v| cos(φ − φ_v) has on Φ its maximum at an end of Φ, unless its derivative ⟨v, (cos φ, −sin φ)⟩ is positive at φ₀ and negative at φ₁; in that case |v| is an upper bound. The same with −v for the minimum. The ends sin(mπ/28800), cos(mπ/28800) are enclosed between rationals (π by Machin's formula, then Taylor's series with its remainder), and every comparison is made with the unfavourable end.

*Programs.* Three, by three authors, none using another's code. The second and the third read only unit cells: `unit_cells.py` repeats each list for the unit cells it covers (4712 of them, 10032 windows; sha256 of that file b841b65c26aef4ccf4d60ac58f911e655ff382a4a64f32f3780a9a468d4a52e8).

| program | command (from `data/erdos-99/hoop/`) | arithmetic | time | result |
|---|---|---|---|---|
| `e77review/b_ver/verify.py` | `verify.py chain/h5/cert_small.json` | integers, wide cells as they are | 5 s, PC | FAILED CHECKS: 0 |
| `ownreview/own267.py` | `own267.py cert_small_unit.json --procs 5` | integers, exact sets E and K | 19 s, 5 processes | FAILED CHECKS: 0; 2581288 vectors of K |
| `e77review/check_sk263.py` | `run_parts.py 20 check_sk263.py cert_small_unit.json {i} {n}` | integers; larger sets than E and K; first-order enclosure round the middle of the cell | 5 s, 5 processes | 20 parts, 0 failures |

`verify.py` and `own267.py` find the same sum over unit cells Σ Σ g(hi − lo) = 351099067313989/2⁴⁰ and the same number 15255 of gains.

*Controls (damaged lists must be refused).* `controls_small.py`, with `verify.py`: in each of 6 cells the highest point raised by 2⁻²⁰, hi raised by 2⁻²⁰, lo lowered by 2⁻²⁰, one site not taken out, the cell made one unit cell wider at both ends: all 30 refused, the 6 undamaged lists accepted. The control options of `own267.py`: longhi, longlo, dropsite, double, dupcell refused; `move` accepted, rightly: it raises the point with the largest second coordinate by .001, which in the cell it takes has .2408 of room. With the highest point raised by .001 instead, all three programs refuse (`move_control.py`).

**A.4.2 The family file, Lemma 4.8 (b).** `wallgap/walls.json`, sha256 0ca4d543217147e7490f9e6d684d2a5a0e62b12ff8316c3c1bf3fa73b4349d7e.

*Format.* A list of seven entries {v, X, windows}: v = [a, b]; X in units 10⁻⁶; each window has k, A, EL (= E), ER (= the list F₁, …, F_R), lo, hi, points and window ends in u. In all 21 windows and 958 points.

*Why finitely many checks settle (A1) to (A5) for all q.* P = kv is parallel to the wall direction t, so all heights are unchanged by a shift by P.

- *(A1)*: the pairs to test are two points of E, or of F_r; a and a′ + jP, j ≥ 0; e and a + jP, j ≥ 0; e and f + jP, j ≥ 0; a and f + jP, j ≥ 1 (e ∈ E, a, a′ ∈ A, f ∈ F_r). When |jP| ≥ 1 + the distance of the two unshifted points nothing more can fail, so finitely many j remain. Each test is a sign of p + q√3, exact.
- *(A2)*: finitely many heights.
- *(A3)*: let N_E, N_A, N_F be the sets of sites of level ≤ 0 knocked out by E, A, F_r. A shift by P keeps levels, so run(q, r) knocks out N_E ∪ ⋃_{0≤j<q}(N_A + jP) ∪ (N_F + qP). Sort the sites into classes modulo P and number the sites of a class by an integer index that a shift by P raises by 1. Let s be an integer such that in every class the indices that occur in N_E ∪ N_A ∪ N_F lie in some interval [μ, μ + s]. *Claim: for q ≥ s + 1, raising q by 1 raises the number of sites knocked out by the number of classes that meet N_A.* In a class that doesn't meet N_A the indices are those of N_E and those of N_F raised by q, two disjoint sets of fixed sizes. In a class that meets N_A, let α be an index of N_A. The indices ≤ μ + s that occur come from N_E and from N_A + j, j ≤ s ≤ q − 1; they don't depend on q. Those ≥ μ + q come from N_F + q and N_A + j with q − s ≤ j ≤ q − 1; lowered by q they don't depend on q. All indices strictly between occur, because they lie in [α, α + q − 1]; their number is q − s − 1. This proves the claim. So the count of (A3) is linear in q from q = s + 1 on, and it is enough to compute it for q = 0, …, s + 3 and to see that these values are linear with a slope G ≥ 1.
- *(A4)*: put w_r = the largest of the numbers ⟨e, t⟩, ⟨f, t⟩, ⟨a, t⟩ − kℓ minus the least of ⟨e, t⟩, ⟨f, t⟩, ⟨a, t⟩; this holds for all q at once. D is the largest height minus the least.
- *(A5)*: finitely many inequalities; tan X, cos X, ℓ, √3 are replaced by rational bounds on the unfavourable side.
- *c′*: max{qG + e_r : w_r + qkℓ ≤ Λ} is a step function of Λ, and between its steps GΛ/(kℓ) increases; so the supremum is approached just below a step. When Λ grows by kℓ, both terms grow by G. So the steps in (w, w + kℓ] decide.

*Programs.* Two, by two authors, no common code: `check` in `wallgap/check_walls.py` (rational bounds of width 2⁻²⁰⁰) and `family` in `wallgapreview/sk280_exact.py` (interval arithmetic with 300 bits; the sites knocked out are counted anew for each q). `check_families.py walls.json` runs both and compares F₀, C₀ and X with the table of Lemma 4.8: 5 s, PC, both agree on all seven. *Controls* on file with the two programs (not repeated here): damage to (A1), (A2), (A3) and (A5) is refused; (A4) isn't a condition that can fail, its numbers are measured. The original commands, which read the 4800-cell file too, were also run once: `check_walls.py walls.json cert_v6m.json` (2 s), `sk280_exact.py walls.json cert_v6m.json` (5 s); outputs identical to those on file.

**A.4.3 The numbers, Lemma 4.8 (c).** `final_numbers.py cert_small.json .375 1.0`, 2 s, PC, exact fractions, √3 and π in brackets of width 10⁻³⁵ or less. For each unit cell it takes the least of the values named in the lemma. The angle of v = (a, b) is arctan(√3·b/(2a + b)), enclosed by the arctangent series; the greatest distance x is taken from the far end of the unit cell. Result: greatest value .393059 (unit cell 2719), least value ≥ .3415, mean ≤ .365451, mean of (f° − .3540)⁺ ≤ .0127134, mean of (f° − .3750)⁺ ≤ .0021032. The families are used on 83 unit cells (16, 4, 13, 3, 32, 8, 7 in the order of the table). It also checks the arithmetic of Lemma 4.6 (cost ≤ .386139) and of Lemma 4.11.

`chain/r3/check_walls.py`, by another author, gives the same values (A.6, details). A floating-point program (`pick.py`) gives the same values to all six printed digits; and on the file of 4796 unit cells `final_numbers.py` gives .0085272 where the older exact program `seam/l4_table.py` gives .0084985 with .3640 in place of .3870 on the last six unit cells: the difference is 6·.0230/4800 = .0000287, as it must be.

**A.4.4 The finer file (only for the remark at the end of 4.6).** `e77review/b_sel/cert_v6m.json`, sha256 d0ba4eeca829785602d3be661fdabb6fef9d2b2cdfdb9b93aeedb9e87752258d, 9.3 MB, 4796 unit cells, 14182 windows, 14180 templates. Run once more with the three programs of A.4.1 (7 s, 96 s, 11 s with 5 processes): 0 failures, outputs identical to those on file.

# Appendix B. Sources and credits

## B.1 Where each part comes from

"Row" = an entry of the registry `data/erdos-99/CONFIRMED.md`. Every row in the table is confirmed by review there, some with a repair; a review is a prose reading, not a machine check. The text above is self-contained: the rows are named for comparison, not as references.

| section | rows and files |
|---|---|
| 1 | `BAREHOOP`-side reduction from the outside draft `data/erdos-99/hoopreview/outside/erdos99.tex`; `HOOPRED:HR-LEX` |
| 2 | `GLUE:FINE`, `FLOOR30:GRAIN`, `HOOPSTAB:CONV`, `CURVE:TWOLAT` |
| 3 | `FLOOR:MW`, `FLOOR:HALF`, `FLOOR2:CERT21`, `FLOOR2:NET`, `COUNTR:RIMNET21` |
| 4 | `WALLGAP:LEMMA-W`, `WALLGAP:ALLTILTS`, `WALLGAPR:WCAP`, `E77REV:OWN`, `COUNTR:WALL30` |
| 5 | `RELAYR:UP`, `GLUE:INPLACE` |
| 6 | `GLUE:RIMPRICE` in the form `CALREV2:UNIFORM` (`calreview2/L9_SHORT.md`) |
| 7, 8 | `RELAYR:COUNT`, `SEAM:LEMD`, `SEAM:THM-B` |
| 9.1 | `FIXR:X1` (Lemma X1), `CURVE:FREEWALL` (Lemmas X2 to X4), `FLOOR30:GAIN` (the flat form of X4), `CURVE:ROWS` (the claim on added rows in Lemma X2) |
| 9.4 to 9.11 | `GAINR:BOX` (Proposition B, Lemmas A and S1), `GAINR:CSTAR` (Lemma S2), `GAINR:RIM` (Theorem G), `GAINR:END` (the last step): the draft `gainreview/frozen/GAIN30.md`, written by a helper of the project's scoping run "Lean scoping 4", with the repairs of its reader (`gainreview/REVIEW_SK293.md`) |
| C | `HOOPSYN:CD-CIRC`, `SCOPE_G3o:L5`, `BAREHOOP:LEM-G0`, `BH:E4`, `BH:E5`, `BH:E6`, `BH:ANGLES`, `HOOPSIZE:HS-EVEN`, `HOOPSYN:CC-EVEN`, `HOOPSYN:CC-TILT`, `HOOPSYN:CC-FLATRUN` |
| D | `HOOPSYN:WAVE` (the wave and its sums round unit triangles, not its number), `HOOPSTAB:THM-U`, `HOOPSTAB:URIG`, `HOOPSTAB:CONV`, `HOOPSTAB:STAB`, `CURVE:TWOLAT` |

*Another last step.* `SEAM:THM-A` with `WALLGAP2:CELLS` (w ≤ F at almost every tilt, F the stronger floor of the full form of Section 6) gives λ = 0 from (8.1)'s argument alone, without Lemma 8.3 and Theorem 5.1 for K ≠ ∅: κ ≤ .194158 < .2044. It needs that stronger form of Theorem 6.1, which isn't proved here. After that the last step is the same, 9.10, and it uses Theorem 5.1 for K ≠ ∅.

*The earlier end.* The second version (`chainfix/CHAIN2.md`) ended in another way. Its Appendix E proved, with three more certificates, that a rim row over a lattice near 30° costs at least about min(c_\*, .300) per side, and an exchange under one short stretch of the rim did the rest (`CURVE:LB30-BENT`, `CURVE:EXCH30`, `CURVE:DISK30`, `CURVE:TRACE30` and the rows they rest on). Both readers of the whole first version confirmed that end with repairs; a gap found later in its gluing lemma is closed in `fixreview/REVIEW_SK292.md`. Nothing here uses it.

*Two remarks, not used in the text.* `TRACER:LB3016` gives c_\* ≥ .2124023, more than the .2044 of (9.1). `UPPERR:LAST` is one more last step, without an exchange near 30°; it rests on `FLOOR30:C30`, and so on a certificate of the earlier end. Both rows are confirmed by review.

## B.1a What is new in this text (marked ◇ at its head)

A ◇ means: the statement, or its proof, was written or reorganized for this text and differs from the source named at the head of its section. Unmarked statements follow a reviewed source, step by step, with its repairs folded in. The marked statements of the first version have since been read by the two readers of that version. What is new or changed since the second version only the authors and their helpers have read in its present form.

- *Section 1:* 1.20, 1.23, 1.27, 1.29, 1.32 (other proofs or wordings than the outside draft's).
- *Section 2 and 3.3:* everything: 2.1, 2.2, 2.3, 3.9 to 3.12 (proved from D2, D3′, D5 and Theorem 3.5, for the hoop with C1 and C3 to C5, at a general scale). *3.1, 3.2:* 3.3 (all 12 images at once), full proofs of 3.7, 3.8; the two paragraphs on face steps in 3.2.3 and 3.2.4 (the gap was found by referee sk287, whose `FLOORSR:FACE`, NOT REVIEWED, has the first proof; derived again here, chart 1 of program II in another way).
- *Section 4:* 4.1, 4.6 (a wall by hand in place of a computed one), 4.8 (a smaller certificate), 4.10 (κ by hand), 4.11.
- *Section 5:* one theorem for two rows; the slide (Lemma 5.3); the count (Lemma 5.4 and Section 5.5); the check of distances (Lemmas 5.5 and 5.6).
- *Section 6:* the wording throughout, with the constants of Section 2 and the exceptional sides of 6.7.
- *Section 9:* X1, X3; everything from 9.4 to 9.11 (Proposition B, Lemmas A, S1 and S2, Theorem G, the last step, the table of the constants). There the statements and the scheme are those of the draft `gainreview/frozen/GAIN30.md`, written out anew, with the nine repairs of its reader (`gainreview/REVIEW_SK293.md`: A1, S1, B1, G1, G2, G3, E1, E2, C1).
- *Second version:* the passages changed after the two readings of the whole first version, listed in `chainfix/CHANGES.md`. The largest that are left are Lemma 2.3 (i), Lemma 6.2 and Lemma 6.4 (distances). A third reader has read them all (`fixreview/REVIEW_SK292.md`).
- *Third version:* the replacements of that third reader (`fixreview/own/repairs.py`), but for those in the former Appendix E; the repairs Codex asked for (B.2); a few small precisions; and Section 9 from 9.4 on. The list is `chain3/CHANGES3.md`. The largest in the older parts are Lemma 3.9 (which triangles are meant), (6.11) with the cases after it, the count in Lemma 6.4, and step 5 of the proof of Theorem D2; and four choices that were made but not written down: r in 6.3, the shares in (6.3), ϑ in Corollary D3′, H in the last paragraph of D5.
- *Appendices:* C5 (another proof); D3′, D5.

## B.2 Outside work

- **Section 1** follows the draft "Unit triangles in planar sets of least diameter" by Anonymous, December 2026, licence CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode.en), rewritten, shortened and changed; the paragraph "Credit" at the end of Section 1 says what is taken.
- **Section 3**: `FLOOR2:NET`, one of its sources, follows the proof of `PF:NETWORK` by OpenAI Codex, which gave every boundary between two lattice directions a price, with a smaller constant. The coordinates of Lemma 3.8 and, in program II, the three charts and the face steps follow Codex's program for `PF:CELL` (`data/erdos-99/codexcore/hoop/phasefloor/`).
- **Section 4.4** uses the format of templates in windows of depth of the outside logs E-74 and E-77 of the Factory (point sets of given diameter; the Factory's Lean files are under Apache-2.0, a licence of the logs isn't on file with us); the lists were found by our own search.
- **Section 5**: sliding a wall over a lattice was used before in the outside note INCREMENT, section 4, and comparing a hull's own rim with the best wall at one tilt in the note SURFACE, both in the archive of C. Davis and contributors (github.com/1337isnot1337/erdos-99; no review of them is known to us; `data/erdos-99/FIELD_2026-12-22.md`).
- **Section 6**: paired calibrations are a method of Lawlor and Morgan.
- **Codex** (OpenAI's coding agent, asked by the owner of this project) read most of the second version, one piece at a time (`data/erdos-99/codexcore/`: the files `CODEX_REPLY.md` in `section1`, `gluelemma`, `gluesteps`, `section6`, `foundations` and `certificate`; before that, in `count`, the count of Section 8 in an abstract form). It found the following, all of it repaired here or gone with Appendix E:
  - Lemma 3.9: nothing asked that the triangles of 𝒯⁺ be admissible, and without that (a) and (c) are false;
  - (6.11) and the cases after it: lower limits were taken term by term, where the sum at one n is needed;
  - Theorem D2, step 5: a mean over a thin lens need not be small; the integral is, and that is enough;
  - Lemma 6.4, *The cost*: the count of triangles holds for centroids in the window only, and the loss at its lateral ends has to be charged;
  - 5.4: the points near a bisector have to be left out on both of its sides; 5.5 (c): the comparison with the wall holds away from the ends only, with an error O(T_i + 10);
  - 4.1: another rule for the paths must offer one for every stretch; (4.6) needs a depth ≥ 0; a sign in the proof of Theorem 4.9;
  - 1.5, *Limits*: the rule holds for positive measures only; (1.34): one-sided derivatives; 3.2: the wording on naive bounds;
  - program II of A.1: a maximum taken across the rows of a table (undefined behaviour in C++), a test at the zero shapes that was too wide, two range checks; it also counted this program's rounding errors by itself, and found the charges 2.4 to 5 times as large as the errors;
  - in the former Appendix E, as a reader of the project did independently, a condition missing in the gluing lemma.
- **Appendix C, C1**: the argument on circumcentres stands first in the logs E-49 and E-50 of the Factory, there for polygons with unit sides.
- **Appendix D, D2**: for comparison, not used: the log E-78 of the Factory (Lemmas R1, R2) proves by hand that a disc of radius ρ whose total excess is ≤ 1/(900(ρ + 4)) is a lattice patch. D2 allows excess up to ϑρ, and gives no number.
- **Textbook theorems used:** Farkas' lemma, Carathéodory's theorem, Gershgorin's theorem, the matrix-tree theorem, Cauchy–Binet, Euler's and Pick's formulas, the isodiametric inequality, Cauchy's formula for the perimeter, Oler's inequality, Weyl's theorem on uniform distribution for linear flows on a torus, closed subgroups of the torus, Vitali's covering theorem, the density theorems of Lebesgue and for Radon measures, the Radon–Nikodym theorem, weak compactness of measures, the isoperimetric inequality, Blaschke's selection theorem, Steiner's formula, the Jordan curve theorem, the theorem of Arzelà and Ascoli, the contraction principle, Parseval's identity (C5), De Giorgi's structure theorem, Gauss–Green and slicing for sets of finite perimeter, the lower semicontinuity of the perimeter, extension by zero from a Lipschitz domain, the theorems of Fubini, of Fatou and on dominated convergence, continuity of translation in L¹, Jensen's inequality, Poisson summation.

# Appendix C. Facts on one hoop

Source: rows `HOOPSYN:CD-CIRC` (C1), `SCOPE_G3o:L5` (C2), `SCOPE_G3o:L5(a)` and `BAREHOOP:LEM-G0` (C3), `BH:E4` and `BH:E5` (C4), `BH:E6` and `BH:ANGLES` (C5, proved here by Hurwitz's Fourier identity instead of Bonnesen's inequality), `HOOPSIZE:HS-EVEN`, `HOOPSYN:CC-EVEN` and `HOOPSYN:CC-TILT` (C6), `HOOPSYN:CC-FLATRUN` (C7).

Everywhere in this appendix n ≥ 2, and **D₁ := 10¹²**. For a bare hoop A we use D, R, F, k as in Section 0.2. The *pool* is the set of the points of A that aren't vertices of F. In addition:

- p(θ) = max over x ∈ F of ⟨x, e(θ)⟩, the *support function* of F, and w(θ) = p(θ) + p(θ + π), the *width* of F in direction θ.
- For a vertex v of F, N(v) = the closed arc of all directions θ with ⟨v, e(θ)⟩ = p(θ), its *normal arc*. Its two ends are the outward normals of the two sides at v. In counterclockwise order of the vertices the arcs N(v) cover the circle, and neighbouring arcs share exactly one end, the normal of the common side.
- A *partner* of a vertex v is a point v′ ∈ A with |v − v′| = D. Every vertex has one, by the definition of a bare hoop.
- For an interval I of directions, |I| is its length and ν(I) the number of sides of F with outward normal in I. We only use |I| ≤ 2π.

Two facts used again and again:

**(P1)** *If v′ is a partner of the vertex v, then the direction of v − v′ lies in the interior of N(v), and v′ is a vertex of F.* Indeed F lies in the closed disk of radius D about v′, and this disk has v on its boundary; its tangent line at v touches it at v only. So v is the only point of F where ⟨·, v − v′⟩ is largest, which says that the direction of v − v′ is in N(v) and is not the normal of a side. The same argument with v and v′ exchanged shows that v′ is the only point of F furthest in the direction v′ − v, so v′ is an extreme point of F.

**(P2)** *Walk along ∂F counterclockwise from a boundary point x to a boundary point y, along sides or parts of sides with outward normals r and lengths l_r. Then for every direction ψ*
 ⟨y − x, e(ψ)⟩ = Σ_r l_r sin(ψ − r).
A side with outward normal r is run in the direction e(r + π/2), and ⟨e(r + π/2), e(ψ)⟩ = cos(r + π/2 − ψ) = sin(ψ − r).

---

## C1. Delaunay triangles near a boundary with short sides

**C1.** *Let F be a convex polygon all of whose sides have length ≤ 1. Let Y ⊂ F be finite and 1-separated and contain the vertices of F, and let every point of F be at distance ≤ 1 from Y. Then every triangle T of a Delaunay triangulation of Y is admissible (sides ≥ 1, circumradius ≤ 1, hence sides ≤ 2 and angles in [30°, 120°]), has area ≥ √3/4, and its circumcentre lies in F.*

*Proof.* T ⊂ F, as Y ⊂ F. Let c be the circumcentre of T, ρ its circumradius and B its open circumdisk; B holds no point of Y.

*Step 1: c ∈ F.* Suppose not. Write F as the set where the linear functions ℓ_1, …, ℓ_m are ≥ 0, one for each side, ℓ_i = 0 on the line of side i. Take x in the interior of T. Then ℓ_i(x) > 0 for all i, and x ∈ B. Let y be the last point of F on the segment from x to c. As c ∉ F, y ≠ c, and just beyond y some ℓ_i is negative; ℓ_i is linear along the segment, ≥ 0 up to y, so ℓ_i(y) = 0 and ℓ_i(c) < 0. So y lies in F on the line of side i, that is, on side i =: [u, u′]. As x and c are in B and B is convex, y ∈ B.

The line of side i meets B in an open chord Q that contains y. The points u, u′ are in Y, so not in B; as y lies between them, Q lies inside [u, u′]. So Q has length λ ≤ 1.

T lies in F, so in {ℓ_i ≥ 0}, and in the closure of B; and c is strictly on the other side of the line. So T lies in the closed circular segment G cut off by Q on the side away from the centre, a segment smaller than a half disk. G lies in the closed disk B′ with diameter Q, and it meets the circle ∂B′ in the two ends of Q only: a point g of G other than the ends of Q sees Q under an angle > 90°, as the arc of ∂B on G's side of Q is less than a half circle. Two points of B′ are at distance ≤ λ, with equality only if they are opposite points of ∂B′. So two points of G at distance ≥ 1 ≥ λ are the two ends of Q. The three corners of T lie in G at mutual distances ≥ 1: they would be three different points among the two ends of Q. Contradiction.

*Step 2.* So c ∈ F, and some point of Y is at distance ≤ 1 from c. It is not in B, so ρ ≤ 1. The sides of T are ≥ 1, as Y is 1-separated, and ≤ 2ρ ≤ 2. A side equals 2ρ times the sine of the opposite angle, so every angle has sine ≥ 1/2 and is ≥ 30°; so none exceeds 180° − 60° = 120°. The largest angle γ is in [60°, 120°], and its two sides are ≥ 1: area(T) ≥ ½ sin γ ≥ √3/4. ∎

*Remark.* A side of F of length exactly 1 is allowed, and so are cocircular points: the proof uses one given triangulation and only that open circumdisks are empty.

---

## C2. No exchange

**C2.** *(a) Let A be a minimal optimum of size n and diameter D. Let S′ ⊂ A contain a point that lies in a unit pair of A. Then there is no finite set P with |P| ≥ |S′| such that all distances within P and all distances from P to A ∖ S′ are > 1 and diam((A ∖ S′) ∪ P) ≤ D.*
*(b) Let A be any optimum of size n and diameter D. There is no set P of at least n points with all mutual distances > 1 and diam P ≤ D. In particular every optimum has a unit pair.*

*Proof.* (b) *Here the diameter drops.* Suppose P is such a set. Leave out points until |P| = n. Let m > 1 be the least distance in P. The set P/m = {x/m : x ∈ P} has n points and least distance 1, and diam(P/m) = diam(P)/m ≤ D/m < D (D > 0 as n ≥ 2). This contradicts that D is the least diameter of a 1-separated set of n points. If an optimum A had no unit pair, P = A would be such a set.

(a) *Here the diameter stays, no unit triangle appears, and the number of unit pairs drops.* Suppose P is such a set. No point of P is in A ∖ S′, since distances from P to A ∖ S′ are > 1. Leave out points of P until |P| = |S′|; the hypotheses stay true. Put A′ = (A ∖ S′) ∪ P. Then:
1. A′ has n points.
2. All distances in A′ are ≥ 1: within A ∖ S′ they are distances of A, all others are > 1. So A′ is 1-separated.
3. diam A′ ≤ D. As D is the least diameter of a 1-separated set of n points, diam A′ = D, and A′ is an optimum.
4. A pair of A′ at distance exactly 1 has both points in A ∖ S′. So every unit pair of A′ is a unit pair of A.
5. So three points of A′ at mutual distance 1 would be three points of A at mutual distance 1. There are none, as A is triangle-free. So A′ is triangle-free.
6. By hypothesis some point of S′ lies in a unit pair of A. This pair isn't in A′. With 4, A′ has fewer unit pairs than A.

By 3, 5 and 6, A′ is a triangle-free optimum of size n with fewer unit pairs than A: A isn't a minimal optimum. ∎

*Remarks.* 1. S′ = A is allowed in (a): by (b) A has a unit pair. 2. In (a) P needn't lie in conv A. 3. The strict inequality "> 1" is used in 4 and in the scaling of (b).

---

## C3. A hoop covers its hull

**C3.** *Let A be a bare hoop that is a minimal optimum. Then every point of F is at distance ≤ 1 from A; even at distance ≤ 1 from A ∖ {v}, for each vertex v of F. So every triangle of a Delaunay triangulation of A is admissible, with its circumcentre in F, and Ex(A) ≥ 0.*

*Proof.* Let v be a vertex of F and x ∈ F with |x − a| > 1 for all a ∈ A ∖ {v}. Take S′ = {v} and P = {x}. The vertex v lies in a unit pair, a rim side. The set (A ∖ {v}) ∪ {x} lies in F, so its diameter is ≤ diam F = D (the diameter of a convex polygon is the largest distance between two of its vertices). This contradicts C2(a). So C1 applies with Y = A: its hypotheses hold as F has unit sides and A contains its vertices. Each triangle has area ≥ √3/4, so ex ≥ 0 and Ex(A) ≥ 0. ∎

*Equality is allowed:* C2 excludes only a point x at distance > 1 from A ∖ {v}. A point of F whose distance to A is exactly 1 isn't excluded here, and with it A would stay 1-separated. So we have proved that A *covers* F, not that A is *saturated*.

---

## C4. Count and perimeter

**C4.** *Let A be a bare hoop, D > 1.*
*(a) √(D² − 1) ≤ w(θ) ≤ D for every direction θ.*
*(b) π√(D² − 1) ≤ k ≤ πD. So 0 ≤ πD − k ≤ π/D.*
*(c) If A is an optimum, then |A| ≥ πD²/(2√3) and, by Oler's inequality, area(F) ≥ πD²/4 − (√3/4)(k + 2).*
*(d) If A is a minimal optimum, then 0 ≤ Ex(A) ≤ (√3/4)(k + 2).*

*Proof.* (a) w(θ) = ⟨x − y, e(θ)⟩ for some x, y ∈ F, so w ≤ D. For the lower bound let 𝒟 be the set of unit vectors (v − v′)/D, v a vertex and v′ a partner of v. 𝒟 is finite, not empty, and with d it contains −d (P1: a partner is a vertex, and the relation is symmetric). By (P1), if d = (v − v′)/D, then d is in the interior of N(v) and −d is in the interior of N(v′). Conversely every N(v) contains an element of 𝒟 in its interior.

If e(θ) ∈ 𝒟, then w(θ) = D. Otherwise let d₁, d₂ be the elements of 𝒟 next to e(θ) clockwise and counterclockwise, and α the length of the arc from d₁ counterclockwise to d₂, the arc on which e(θ) lies. As 𝒟 = −𝒟 has at least two elements, 0 < α ≤ π. Write d_j = (x_j − y_j)/D with x_j, y_j vertices, so d_j ∈ int N(x_j) and −d_j ∈ int N(y_j). Going counterclockwise from d₁ to d₂ we pass from N(x₁) to N(x₂) through the normal arcs of the vertices between x₁ and x₂ in counterclockwise order. If there were a vertex v strictly between them, N(v) would lie strictly inside the arc from d₁ to d₂, and it contains an element of 𝒟: contradiction. So x₂ = x₁ or x₂ is the next vertex, and |x₂ − x₁| ≤ 1. The same for −d₁, −d₂ gives |y₂ − y₁| ≤ 1. So
 2D sin(α/2) = D|d₂ − d₁| = |(x₂ − x₁) − (y₂ − y₁)| ≤ 2,
 sin(α/2) ≤ 1/D.
(As D > 1, α = π doesn't occur.) e(θ) is at an angle ≤ α/2 ≤ π/2 from d₁ or from d₂, say from d₁. Then w(θ) ≥ ⟨x₁ − y₁, e(θ)⟩ ≥ D cos(α/2) ≥ √(D² − 1).

(b) By Cauchy's formula the perimeter of a convex set is the integral of its width over the directions in [0, π). F has perimeter k. So (a) gives the bounds. Then (πD − k)(πD + k) ≤ π²D² − π²(D² − 1) = π², and k ≥ 0.

(c) Let 0 < D′ < D and let B′ be an open disk of radius D′/2. The mean number of points of a unit lattice in B′ + t, over all translations t, is area(B′)/(√3/2) = πD′²/(2√3), as a unit lattice has one point per area √3/2. So for some t the disk B′ + t contains m ≥ πD′²/(2√3) points of the lattice. They are 1-separated and their diameter is ≤ D′ < D. If |A| ≤ m, then |A| of them would be a 1-separated set of |A| points of diameter < D, against optimality. So |A| > m ≥ πD′²/(2√3) for every D′ < D, and |A| ≥ πD²/(2√3).
Oler's inequality: a 1-separated set in a compact convex set K has at most (2/√3) area(K) + ½ per(K) + 1 points. For K = F: (2/√3) area(F) ≥ |A| − k/2 − 1 ≥ πD²/(2√3) − k/2 − 1. Multiply by √3/2.

(d) A triangulation of F with vertex set A has 2|A| − k − 2 triangles: k points of A are corners of F, the other |A| − k are inside F, no point of A lies on ∂F except the corners, and the angles add up to 2π(|A| − k) + π(k − 2). So Ex(A) = area(F) − (√3/4)(2|A| − k − 2). It is ≥ 0 by C3. By the isoperimetric inequality and (b), area(F) ≤ k²/(4π) ≤ πD²/4, and (√3/4)·2|A| ≥ πD²/4 by (c). So Ex(A) ≤ (√3/4)(k + 2). ∎

*Remark.* For a minimal optimum (c)'s bound for the area needs no Oler: it is Ex(A) ≥ 0 together with |A| ≥ πD²/(2√3).

---

## C5. ◇ The hull is nearly a disk

**C5.** *Let A be a bare hoop that is an optimum, D ≥ 100. There is exactly one point o, "the centre", such that after moving o to 0 the support function p of F has ∫₀^{2π} p(θ)e(θ) dθ = 0. With o = 0:*
*(a) |p(θ) − D/2| ≤ .82√D for every θ. So F contains the disk of radius D/2 − .82√D about 0 and lies in the disk of radius D/2 + .82√D about 0.*
*(b) If x ∈ ∂F and θ is an outward normal of F at x (that is ⟨x, e(θ)⟩ = p(θ)), then the angle between e(θ) and x is at most 3D^{−1/4}. In particular the turn of F at every vertex is ≤ 6D^{−1/4}.*

*Proof.* Moving F by a vector t changes p(θ) by ⟨t, e(θ)⟩, that is, it changes only the terms cos θ, sin θ of the Fourier series of p, and by any prescribed amount. So there is exactly one such o. Put it at 0. Then
 p(θ) = c₀ + Σ_{m ≥ 2} (a_m cos mθ + b_m sin mθ).
p is Lipschitz, so p′ is square integrable, Σ m²(a_m² + b_m²) < ∞, and the series converges absolutely and uniformly. Put c_m² = a_m² + b_m².

For the polygon F, in the sense of measures, p″ + p = Σ over the sides of (length of the side)·(unit mass at its normal): between two normals p is x ↦ ⟨v, e(θ)⟩ for a vertex v, which solves p″ + p = 0, and at the normal of a side from v to v₊ (counterclockwise) p′ jumps by ⟨v₊ − v, e(θ + π/2)⟩ = its length. Integrate this over the circle: per(F) = ∫₀^{2π} p dθ = 2πc₀. Multiply it by p, integrate, and integrate by parts once: area(F) = ½ Σ (length)·p(normal) = ½ ∫₀^{2π} (p² − p′²) dθ = πc₀² − (π/2) Σ_{m ≥ 2} (m² − 1)c_m². So
 per(F)² − 4π area(F) = 2π² Σ_{m ≥ 2} (m² − 1)c_m².  (1)
By Cauchy–Schwarz and Σ_{m ≥ 2} 1/(m² − 1) = ½ Σ_{m ≥ 2} (1/(m − 1) − 1/(m + 1)) = 3/4,
 |p(θ) − c₀| ≤ Σ_{m ≥ 2} c_m ≤ (Σ (m² − 1)c_m²)^{1/2} (3/4)^{1/2} = (3(per² − 4π area)/(8π²))^{1/2}.  (2)

By C4(b), (c): per(F)² − 4π area(F) ≤ π²D² − 4π(πD²/4 − (√3/4)(k + 2)) = √3π(k + 2) ≤ √3π²D + 2√3π. So the right side of (2) is at most (3√3D/8 + 3√3/(4π))^{1/2} ≤ (.6496D + .4136)^{1/2} ≤ .8086√D for D ≥ 100. And c₀ = k/(2π) lies between ½√(D² − 1) ≥ D/2 − 1/(2D) and D/2; 1/(2D) ≤ .0005√D. This is (a), the last sentence because a compact convex set contains the disk of radius ρ about 0 if its support function is ≥ ρ, and lies in it if its support function is ≤ ρ.

(b) Write |x| = r and ξ for the angle between x and e(θ). r cos ξ = p(θ) ≥ D/2 − .82√D > 0, so ξ < π/2, and r ≤ D/2 + .82√D. So 1 − cos ξ ≤ 1.64√D/(D/2 + .82√D) ≤ 3.28/√D. On [0, π/2], 1 − cos ξ = 2 sin²(ξ/2) ≥ 4ξ²/π² (as sin t ≥ (2√2/π)t on [0, π/4]). So ξ ≤ (π/2)(3.28)^{1/2}D^{−1/4} < 2.85D^{−1/4}. At a vertex v both ends of N(v) are outward normals at v, so they differ by ≤ 6D^{−1/4}. ∎

---

## C6. Opposite arcs carry equally many sides; the directions are evenly spread

In C6 and C7 A is a **bare hoop that is a minimal optimum with D ≥ D₁ = 10¹²**. The centre of C5 is at 0.

**Lemma C6.1** (every bare hoop with D > 1). *For every interval I of directions with |I| < π:*
 (D − 1/D)|I| − 2 ≤ ν(I) + ν(I + π) ≤ D|I| + 2.
*In particular ν(I) ≤ D|I| + 2.*
*Proof.* First let I = [α, β] be closed. By the formula for p″ + p in C5 (all lengths are 1; optimality isn't used there), p′(β+) − p′(α−) = ν(I) − ∫_I p, with one-sided derivatives. Add the same for I + π: ν(I) + ν(I + π) = ∫_I w + w′(β+) − w′(α−). A one-sided derivative of w at θ is ⟨x − y, e(θ + π/2)⟩ with vertices x, y of F for which w(θ) = ⟨x − y, e(θ)⟩ (x and y end points of the faces of F furthest in the directions θ and θ + π). So w² + w′² = |x − y|² ≤ D², and by C4(a) |w′| ≤ (D² − (D² − 1))^{1/2} = 1. With C4(a) and √(D² − 1) ≥ D − 1/D the claim follows. For other I take closed intervals I_j ⊂ I growing to I: for large j they contain all normals counted by ν(I) and ν(I + π). ∎

**Proposition C6.2.** *For every interval I of directions with |I| ≤ π/2:* |ν(I) − ν(I + π)| ≤ 4.6√D.

The idea: put a new row of points outside the sides over I, one above each side at the height of an equilateral triangle, and take away the vertices that are now too far from it. These lie on the opposite arc, and there can't be more of them than C2 allows, which bounds how many more sides I can have than I + π.

*Proof.* It is enough to show ν(I) − ν(I + π) ≤ 4.6√D for closed I = [α, β]: the other sign follows with I + π in place of I, and for I not closed (and ν(I) > 0) take the smallest closed interval I° that contains the normals counted by ν(I); then ν(I°) = ν(I) and ν(I° + π) ≤ ν(I + π).

*Constants.* η := 10⁻⁵. Let every pool point be at distance ≥ h + ε₁ from ∂F, ε₁ > 0; step 4 shows that this is possible. Fix ε with 0 < ε ≤ min(ε₁, 10⁻⁵), h′ := h + ε, h″ := h′/(1 − η) < .86605. Let s := ⌈(2Dh″/3)^{1/2}⌉, so 1 ≤ s ≤ .7599√D + 1.

If ν(I) ≤ 2s, then ν(I) − ν(I + π) ≤ 1.52√D + 2 < 4.6√D. So let N := ν(I) > 2s. Let the sides with normals in I be σ_1, …, σ_N in counterclockwise order, with normals θ_1 < … < θ_N in [α, β]. For s < i ≤ N − s let c_i be the midpoint of σ_i and
 z_i := c_i + h′e(θ_i).
Z := {z_i : s < i ≤ N − s}, |Z| = N − 2s. R* := {y ∈ A : |y − z_i| > D for some such i}.

1. *Every distance from Z to A is > 1.* Let q ∈ A. In the frame with origin c_i, first axis along σ_i, second axis −e(θ_i), q = (x, y) with y ≥ 0, as F lies on one side of σ_i's line, and z_i = (0, −h′). If |q − z_i| ≤ 1, then x² + (h′ + y)² ≤ 1, so y ≤ 1 − h < .134 and x² ≤ 1 − h² = 1/4. So q is within (1/4 + .018)^{1/2} < 1 of the nearer end of σ_i. Both are in A, so q is that end. But the ends are at distance (1/4 + h′²)^{1/2} > 1 from z_i. Contradiction.

2. *Distances within Z are > 1.* Neighbours: let t, t₊ be the unit vectors along σ_i and σ_{i+1} (counterclockwise) and τ the turn between them, 0 < τ ≤ |I| ≤ π/2. c_{i+1} − c_i = ½(t + t₊) has length cos(τ/2), and e(θ_{i+1}) − e(θ_i) has the same direction (that of the tangent half way between) and length 2 sin(τ/2). So |z_{i+1} − z_i| = cos(τ/2) + 2h′ sin(τ/2), which is > 1 exactly if tan(τ/4) < 2h′; this holds, as tan(τ/4) < 1. If |i − j| ≥ 2: the nearest-point map onto F doesn't increase distances and maps z_i to c_i. The walk from c_i to c_j consists of two half sides and at least one whole side between them, all with directions in an interval of length ≤ π/2; its projection on the middle direction is ≥ (½ + 1 + ½)cos 45° = √2. So |z_i − z_j| ≥ |c_i − c_j| ≥ √2.

3. *Distances within Z are ≤ D.* By C5 |c_i| ≤ ρ := D/2 + .82√D, and the angle between c_i and e(θ_i) is ≤ 3D^{−1/4} ≤ .003. So the angle between c_i and c_j is ≤ φ := π/2 + .006. Two points in the disk of radius ρ about 0 at an angle ≤ φ, π/2 ≤ φ ≤ π, are at distance ≤ 2ρ sin(φ/2) < .72D. So |z_i − z_j| ≤ .72D + 2h′ < D.

4. *R\* contains only vertices.* Let y be a pool point and f a point of ∂F nearest to y. The disk about y through f lies in F, so f isn't a corner of F; it lies inside a side, within ½ of an end t of that side, and the segment from y to f is perpendicular to the side. |y − t| > 1, since only rim sides are unit pairs. So |y − f|² > 1 − 1/4 = 3/4: every pool point is at distance > h from ∂F, and as there are finitely many, the ε₁ above exists. The closed disk of radius h′ about y lies in F. So y − h′e(θ_i) ∈ F and |y − z_i| = |(y − h′e(θ_i)) − c_i| ≤ D.

5. *R\* contains a vertex.* Take any i with s < i ≤ N − s, an end t of σ_i and a partner y of t. By (P1) u := (t − y)/D has its direction in N(t). By C5(b) N(t) has length ≤ .006, and θ_i is one of its ends. So the angle x between u and e(θ_i) is ≤ .006, and ⟨z_i − y, u⟩ = D + ⟨z_i − t, u⟩ ≥ D + h′cos x − ½ sin x > D. So y ∈ R\*, and y is a vertex by 4.

6. |R\*| ≥ |Z| + 1. Otherwise take S′ = R\*, P = Z in C2(a): R\* contains a vertex (5), and vertices lie in unit pairs; |Z| ≥ |R\*|; distances within Z and from Z to A are > 1 (1, 2); the diameter of (A ∖ R\*) ∪ Z is ≤ D by 3 and by the definition of R\*. Contradiction to C2(a).

7. *An upper bound for |R\*|.* Let y ∈ R\*, |y − z_i| > D, and let ψ be the direction of z_i − y. Put
 a := p(ψ) − ⟨c_i, e(ψ)⟩ ≥ 0, b := p(ψ + π) + ⟨y, e(ψ)⟩ ≥ 0.
Then D < ⟨z_i − y, e(ψ)⟩ = p(ψ) − a + p(ψ + π) − b + h′cos(ψ − θ_i) ≤ D − a − b + h′. So **a + b < h′ < 1**.

*(7a) All the angles are small.* Let q ∈ ∂F with p(ψ) − ⟨q, e(ψ)⟩ < 1 and let θ be an outward normal at q. By C5(a) ⟨q, e(ψ)⟩ > D/2 − .82√D − 1 and |q| ≤ D/2 + .82√D, so the angle ξ between q and e(ψ) has 1 − cos ξ ≤ (1.64√D + 1)/(D/2 + .82√D) ≤ 3.28/√D + 2/D ≤ 3.281·10⁻⁶, and as in C5(b) ξ ≤ (π/2)(3.281·10⁻⁶)^{1/2} < .0029. The angle between q and e(θ) is < .0029 as well. So θ is within .006 of ψ. We use this for q = c_i with ψ, and for q = y with ψ + π in place of ψ (b < 1). So θ_i is within .006 of ψ, and all of N(y) is within .006 of ψ + π. Read all directions near I + π as real numbers near [α + π, β + π], so that comparisons between them make sense; everything below happens within .012 of this interval. For 0 ≤ x ≤ .006 we have sin x ≥ (1 − x²/6)x ≥ (1 − η)x; every angle whose sine we take in (7c) is in this range, since it lies between 0 and the angle from ψ to θ_i, or from ψ + π to a normal at y.

*(7b) The vertices over I + π.* Let T := the set of vertices v with N(v) ∩ (I + π) ≠ ∅. The normal arcs are closed, cover the circle in counterclockwise order and share only end points, the normals of sides; so exactly ν(I + π) + 1 of them meet the closed interval I + π (this number is ≤ k, by Lemma C6.1 and C4 (b)), and |T| = ν(I + π) + 1.
Let y ∈ R\* ∖ T. By (7a) N(y) lies within .012 of I + π, so entirely in (β + π, β + π + .012] or entirely in [α + π − .012, α + π). Take the first case. Let r_1 < r_2 < … be the normals of sides in counterclockwise order after β + π. The last vertex of T has the normal arc ending at r_1. So N(y) = [r_j, r_{j+1}] for some j ≥ 1. Different y give different j, so if every such j is ≤ j₀, then at most j₀ of these y lie in the first case.

*(7c) Bounds for j.* By Lemma C6.1 for the interval (χ, r]: *the l-th side after a direction χ ≥ β + π has normal r ≥ χ + (l − 2)/D.*
*If ψ ≤ β:* walk along ∂F counterclockwise from a support point of ψ + π (a point y₀ with ⟨y₀, e(ψ + π)⟩ = p(ψ + π)) to y. The sides passed include the ones with normals r_1, …, r_j. By (P2) and as ⟨y₀ − y, e(ψ + π)⟩ = b, b = Σ sin(r − ψ − π) ≥ (1 − η) Σ_{l=1}^{j} max(0, (l − 2)/D) ≥ (1 − η)(j − 2)²/(2D) if j ≥ 2. So j ≤ 2 + (2Db/(1 − η))^{1/2}.
*If ψ = β + x, x > 0:* x ≤ .006 by (7a), as θ_i ≤ β. Walk counterclockwise from c_i to a support point x₀ of ψ. The sides σ_{N−s+1}, …, σ_N are passed whole, as i ≤ N − s, and have normals ≤ β. By (P2) a = ⟨x₀ − c_i, e(ψ)⟩ ≥ s sin x ≥ (1 − η)sx. Of the j sides with normals r_1, …, r_j at most Dx + 2 have normals in (β + π, ψ + π] by Lemma C6.1. Let j₂ be the number of the others. For them, as before with χ = ψ + π, b ≥ (1 − η)(j₂ − 2)²/(2D) if j₂ ≥ 2. So j ≤ (Dx + 2) + 2 + (2Db/(1 − η))^{1/2}.
In both cases put a′ = a/(1 − η), b′ = b/(1 − η), so a′ + b′ < h″. Then j ≤ 4 + Da′/s + (2Db′)^{1/2}. By the inequality of the two means (2Db′)^{1/2} ≤ Db′/s + s/2. So
 j ≤ 4 + Dh″/s + s/2 =: j₀.
The end α is the mirror image. Hence |R\*| ≤ ν(I + π) + 1 + 2j₀.

8. By 6 and 7, N − 2s + 1 ≤ ν(I + π) + 1 + 8 + 2Dh″/s + s, that is
 ν(I) − ν(I + π) ≤ 8 + 3s + 2Dh″/s.
With s₀ := (2Dh″/3)^{1/2} ≤ s ≤ s₀ + 1 the right side is ≤ 11 + 3s₀ + 2Dh″/s₀ = 11 + 6s₀ = 11 + 2(6h″)^{1/2}√D ≤ 11 + 4.5592√D ≤ 4.6√D for D ≥ 10¹². ∎

**C6 (even).** *Let A be a bare hoop that is a minimal optimum with D ≥ 10¹².*
*(a) For every interval I of directions with |I| ≤ π/2:* |ν(I) − D|I|/2| ≤ 2.3√D + 2, *and the same with k|I|/(2π) in place of D|I|/2. So for every interval I with |I| ≤ 2π:* |ν(I) − k|I|/(2π)| ≤ 9.2√D + 8.
*(b) Number the sides in counterclockwise order i = 1, …, k. There is φ₀ such that side i has outward normal φ₀ + 2πi/k + a_i with* |a_i| ≤ 4.7/√D. *If the boundary turns by at most π/2 from side i to a later side j, then* |a_j − a_i| ≤ (4.6√D + 5)/D.
*(c) The turn of F at each vertex is at most (4.6√D + 4)/D.*

*Proof.* (a) ν(I) is half the sum plus half the difference of ν(I) and ν(I + π). By Lemma C6.1 half the sum is D|I|/2 up to 1 + |I|/(2D), by Proposition C6.2 half the difference is at most 2.3√D in modulus, and |I|/(2D) < 1/D. By C4(b) D|I|/2 − k|I|/(2π) = (πD − k)|I|/(2π) lies between 0 and 1/D. A longer interval (half-open if |I| = 2π) is the union of at most four disjoint ones of length ≤ π/2.

(b) Let φ_1 < φ_2 < … < φ_k < φ_1 + 2π be the normals as real numbers, φ_{i+k} := φ_i + 2π, and b_i := φ_i − 2πi/k, which has period k. We bound |b_j − b_i| for i < j < i + k. Put m = j − i. If φ_j − φ_i ≤ π, then (φ_i, φ_j] contains exactly m normals and is the union of two disjoint intervals of length ≤ π/2, so |m − D(φ_j − φ_i)/2| ≤ 4.6√D + 4 by (a), and |φ_j − φ_i − 2m/D| ≤ (9.2√D + 8)/D. By C4(b), |2πm/k − 2m/D| = 2m(πD − k)/(kD) ≤ 2(πD − k)/D ≤ 2π/D² < 1/D. So |b_j − b_i| ≤ (9.2√D + 9)/D. If φ_j − φ_i > π, then φ_{i+k} − φ_j < π and the same for the pair j, i + k gives the bound for |b_{i+k} − b_j| = |b_i − b_j|. So all b_i lie in one interval of length (9.2√D + 9)/D. Take φ₀ its middle and a_i := b_i − φ₀: |a_i| ≤ (4.6√D + 4.5)/D ≤ 4.7/√D. If φ_j − φ_i ≤ π/2, one interval is enough instead of two: |φ_j − φ_i − 2m/D| ≤ (4.6√D + 4)/D, and so |a_j − a_i| = |b_j − b_i| ≤ (4.6√D + 5)/D.

(c) Between the normals of two neighbouring sides there is no normal: an open interval I with ν(I) = 0. If |I| > π/2, a part of it of length π/2 would by (a) contain more than πD/4 − 2.3√D − 2 > 0 normals. So |I| ≤ π/2, and (a) gives |I| ≤ (4.6√D + 4)/D. ∎

---

## C7. Short runs of sides are flat

**C7.** *Let A be a bare hoop that is a minimal optimum with D ≥ 10¹². Then N ≤ D/4 consecutive sides turn in all by at most (2N + 4.6√D + 4)/D.*

*Proof.* The turning is the length of the closed interval I from the normal of the first of these sides to the normal of the last, and ν(I) = N. If |I| ≤ π/2, C6(a) gives N ≥ D|I|/2 − 2.3√D − 2, which is the claim. If |I| > π/2, a part of I of length π/2 would contain at least πD/4 − 2.3√D − 2 > D/4 ≥ N normals: contradiction. ∎

---

(C8 of the second version, on the room below a window, served only its Section 9.1.3, which is gone; the number isn't used again.)

---

Self-check: every inequality with a constant was recomputed from the stated values (script `data/erdos-99/hoop/chain/h2/check_constants.py`, a check and not a certificate: each holds as printed, some with equality at the least D allowed). Largeness enters through D ≥ 100 in C5 and D ≥ 10¹² in C6 and C7; optimality enters through C2 (C3, C6) and through C4(c) (C5).
Exists: *the circumcentre*: T isn't degenerate; *the last point y of F on [x, c]* (C1): x ∈ F, c ∉ F, F compact; *a partner of a vertex*: definition of a bare hoop; *the elements of 𝒟 next to e(θ)* (C4): 𝒟 is finite and has at least two elements; *the centre* (C5): the first Fourier terms of p move by any prescribed vector under translation; *ε₁* (C6.2, step 4): the pool is finite and each of its points is at distance > h from ∂F (if the pool is empty, ε₁ = 1); *the last vertex of T* (7b): |T| ≥ 1; *a support point*: compactness, and where the furthest face is a side, either end serves.
Boundary instances: C1, a side of length exactly 1 whose chord Q is the whole side (then λ = 1, and its two ends are the only pair in G at distance ≥ 1); C2, S′ = A; C3, a point at distance exactly 1 (allowed); C4, e(θ) ∈ 𝒟 (then w = D) and an even regular polygon, where both ends of the pair step at once (|x₂ − x₁| = |y₂ − y₁| = 1, in opposite directions, so D|d₂ − d₁| = 2); C6.2, ν(I) ≤ 2s, ν(I + π) = 0 (T is then the one vertex whose normal arc contains I + π), α = β; C7, N = 1 (I is one direction, turning 0).

# Appendix D. One lattice on a clean disk

Source: `HOOPSYN:WAVE` (D1), `HOOPSTAB:THM-U`, `HOOPSTAB:URIG`, `HOOPSTAB:CONV`, `HOOPSTAB:STAB` (D2), `CURVE:TWOLAT` (D3), the proof of Corollary 2 in `hoop/curve/PROOF_A_EXCHANGE.md` (D4); D5 and Corollary D3′ are deduced here.

Nothing in this appendix rests on a computation. Of D1, D2 to D5 use only that the sum round a unit triangle is 0 and part (d).

**Facts on one triangle, used throughout.** Let T be admissible: sides ≥ 1, circumradius R ≤ 1. A side is 2R times the sine of the opposite angle, so all sides are ≤ 2 and all angles are in [30°, 150°]; as the angles add to 180°, each is ≤ 120°. The largest angle γ lies in [60°, 120°] and the sides next to it are ≥ 1, so area(T) ≥ ½ sin γ ≥ √3/4. Hence ex(T) = area(T) − √3/4 ≥ 0, with equality only for the sides (1, 1, 1) and (1, 1, √3). A point of T is within R ≤ 1 of a corner of T. A disk of radius r ≥ 1 is met by at most Cr² admissible triangles with disjoint interiors, since they lie in the disk of radius r + 2.

## D1. The wave

Let a be a vector with |a| = q₀ = 2/√3 and V(z) = exp(−2πi⟨a, z⟩). For an ordered pair p, q with |q − p| = 1 let n = −(q − p)^⊥ (the unit normal on the right of pq, which is the outer normal if the region lies on the left), and

Φ₁(pq) = −i⟨a, n⟩ ∫₀¹ (1 + 2cos 2πu) V(p + u(q − p)) du.

For 1 ≤ |q − p| ≤ 2 let Φ(pq) be the mean of Φ₁(pm) + Φ₁(mq) over the two points m with |pm| = |mq| = 1 (they coincide if |q − p| = 2). The *sum round T*, F(T), is the sum of Φ over the three sides of T, each run with T on the left.

> **Theorem D1.** (a) Φ(qp) = −Φ(pq), and Φ = Φ₁ on pairs at distance 1.
> (b) F(T) = 0 if T has sides (1, 1, 1) or (1, 1, √3), in every position.
> (d) If |q − p| = 1 and ⟨a, q − p⟩ ∈ {−1, 0, 1}, then Φ(pq) = −i⟨a, n⟩V(p), and V(q) = V(p).

(The second version had a part (c), a bound for |F(T)| by ex(T) with a computed constant, and Sections D1.1 and D1.2 on it. They served only its Appendix E and are gone; the formula (D1.1) below stays.)

By (a), if G is a finite union of admissible triangles of a triangulation, the sum of Φ over the edges of the boundary of G, run with G on the left, is Σ_{T⊂G}F(T): the inner edges cancel.

*Proof of (a), first half, and (d).* Reversing pq turns u into 1 − u, under which 1 + 2cos 2πu is unchanged, and n into −n. The two points m are the same for pq and qp. So Φ₁ and Φ change sign. In (d), put s = ⟨a, q − p⟩; then ∫₀¹(1 + 2cos 2πu)e^{−2πisu}du = 1 for s = 0 and for s = ±1. So (d) holds for Φ₁, and then for Φ, as Φ = Φ₁ on such a pair by the second half of (a) below, which doesn't use (d).

*Unit triangles.* For a pair at distance 1 with s = ⟨a, q − p⟩ not in {−1, 0, 1},

∫₀¹(1 + 2cos 2πu)e^{−2πisu}du = ((1 − e^{−2πis})/(2πi))·g(s), g(s) = 1/s + 1/(s + 1) + 1/(s − 1) = (3s² − 1)/(s³ − s),

so that, as V(q) = V(p)e^{−2πis},

(D1.1) Φ₁(pq) = −(1/2π)⟨a, n⟩g(s)(V(p) − V(q)).

Let p₁p₂p₃ be a unit triangle run counterclockwise, e_j = p_{j+1} − p_j, s_j = ⟨a, e_j⟩, n_j = −e_j^⊥ (indices mod 3). Then Σe_j = 0 and e_{j+1} − e_{j+2} = √3·e_j^⊥, so ⟨a, n_j⟩ = (s_{j+2} − s_{j+1})/√3. Also Σs_j = 0 and Σs_j² = (3/2)|a|² = 2, hence s₁s₂ + s₂s₃ + s₃s₁ = −1. With Q = s₁s₂s₃ the s_j are the roots of x³ − x − Q. So s_j³ − s_j = Q, and the derivative at a root gives 3s_j² − 1 = (s_j − s_{j+1})(s_j − s_{j+2}). If Q ≠ 0, then no s_j is in {−1, 0, 1} and g(s_j) = (s_j − s_{j+1})(s_j − s_{j+2})/Q. In ΣΦ₁(p_jp_{j+1}) the coefficient of V(p₁) is, by (D1.1), −1/(2π√3Q) times

(s₃ − s₂)(s₁ − s₂)(s₁ − s₃) − (s₂ − s₁)(s₃ − s₁)(s₃ − s₂) = (s₃ − s₂)(s₁ − s₂)[(s₁ − s₃) + (s₃ − s₁)] = 0,

and likewise for V(p₂), V(p₃). So the sum is 0. Q = 0 happens only at finitely many turns of the triangle, and the sum is continuous in the turn. So **the sum of Φ₁ round a unit triangle is 0, in every position**; by the oddness also when it is run clockwise.

*Second half of (a), and (b).* If |pq| = 1, each of the two points m makes a unit triangle pmq, so Φ₁(pm) + Φ₁(mq) = −Φ₁(qp) = Φ₁(pq). Hence Φ = Φ₁ there, and F = 0 on unit triangles. Let T have the sides (1, 1, √3), long side pq, apex m₁. The other point m₂ at distance 1 from p and q makes a rhombus p m₁ q m₂, which is two unit triangles with common side m₁m₂. So the sum of Φ₁ round the rhombus is 0, both paths p, m, q have the same sum, and Φ(pq) = Φ₁(pm₁) + Φ₁(m₁q). Hence F(T) = 0. ∎

## D2. One lattice on a clean disk

**Setting.** Y is a 1-separated set (finite, or locally finite) with a Delaunay triangulation 𝒯, any one if there are several. B(x, s) is the closed disk. For a disk B, the triangles of 𝒯 that meet B are *counted* by B; e(B) is the sum of ex over them. **"𝒯 is clean on B"** means: the triangles that meet B are all admissible, and they cover B. (Covering is a hypothesis. It holds for example if 𝒯 triangulates a convex polygon that contains B. Both parts hold if every point within 4 of B is within 1 of Y, but this isn't used here.) If 𝒯 is clean on B, it is clean on every smaller disk in B. B(x, s) with s ≥ 1 then holds at most Cs² points of Y and meets at most Cs² triangles; every point of Y in B is a corner of a counted triangle.

A unit lattice L *fits Y on B(c, H) up to σ with share ε* if

- all but at most εH² of the points of Y in B(c, H) are within σ of distinct sites of L, and
- all but at most εH² of the sites of L in B(c, H) are within σ of a point of Y.

> **Theorem D2.** For all σ, ε > 0 there is ϑ > 0 such that: if H ≥ 10, 𝒯 is clean on B(c, H) and e(B(c, H)) ≤ ϑH, then some unit lattice fits Y on B(c, H) up to σ with share ε.

The proof takes the rest of D2. It is by contradiction, so ϑ is not explicit. It uses no computation: the wave weight enters only through "the sum round a unit triangle is 0" and through Lipschitz bounds.

**Dual vectors.** For a unit lattice L let a₁, a₂, a₃, counterclockwise with angles 120° between them, a₁ + a₂ + a₃ = 0, |a_i| = q₀, be shortest vectors of the dual lattice {a : ⟨a, v⟩ ∈ ℤ for all differences v of sites}. With the origin at a site put V_i(z) = exp(−2πi⟨a_i, z⟩). Then V_i = 1 on L and V₁V₂V₃ = 1 everywhere; if V₁(z) and V₂(z) are near 1, z is near a site. Let D(Y, x, s) be the least value, over all unit lattices L, of the mean over z ∈ Y ∩ B(x, s) of Σ_i|V_i(z) − 1|². (The least value is attained: the unit lattices form a compact space.)

> **Theorem U.** For every ε > 0 there is η > 0 such that: if s ≥ 1, 𝒯 is clean on B(x, s) and e(B(x, t)) ≤ ηt for all t with 1 ≤ t ≤ s, then D(Y, x, s) ≤ ε.

Steps 1 to 5 prove Theorem U, step 6 deduces Theorem D2. Below, o(1) tends to 0 along the sequence considered, and "share" means share of area or of the number of points.

### Step 1. Good triangles and defects

Fix a small absolute c₁ > 0. An admissible T is *good* if all its sides are ≤ 1 + c₁, else a *defect*.

**(D2.1)** *If 𝒯 is clean on B(x, s), s ≥ 3, at most C·e(B(x, s)) defects meet B(x, s − 2).*
The shapes of admissible triangles form a compact set on which ex is continuous and vanishes only at (1, 1, 1) and (1, 1, √3). So a defect has ex ≥ c, or it is near (1, 1, √3). In the second case let ℓ be its longest side. T lies in B(x, s), so ℓ has all but its ends in the open disk, which is covered: a counted triangle T′ lies across ℓ. The angle of T opposite ℓ is ≥ 120° − small, so by the Delaunay property the angle of T′ opposite ℓ is ≤ 60° + small. As T′ has circumradius ≤ 1, that angle has a sine ≥ |ℓ|/2 ≥ √3/2 − small. So it is within a small error of 60°, and the circumradius of T′ is within a small error of 1. The other two angles β, β′ of T′ are ≥ 30° and add to 120° up to a small error, so sin β sin β′ = ½(cos(β − β′) − cos(β + β′)) ≥ ½ − small, and area(T′) = 2R² sin 60° sin β sin β′ − small ≥ √3/2 − small. So ex(T′) ≥ .4 if c₁ and the neighbourhood of (1, 1, √3) are small. Each T′ serves at most three T. ∎

For good T with sides 1 + δ_j, ex(T) ≥ cΣδ_j, since ex has positive derivatives in the three sides at (1, 1, 1). So the angles of T are within C·ex(T) of 60°. Let the *direction* of T be the direction mod 60° of one of its sides; another side changes it by ≤ C·ex(T). The directions of two good triangles with a common side differ by at most C(ex(T) + ex(T′)).

### Step 2. A weight on edges that vanishes round unit triangles

For an edge pq with 1 ≤ |q − p| ≤ 2 let n = −(q − p)^⊥, of length |q − p|, and

Φ_i(pq) = −i⟨a_i, n⟩∫₀¹(1 + 2cos 2πu)V_i(p + u(q − p))du.

(On unit edges this is Φ₁ of D1 with a = a_i; on longer edges it is another function than D1's Φ.) Φ_i is bounded, odd under reversal, and Lipschitz in p and q, with absolute constants. **By D1, "Unit triangles", the sum of Φ_i round a unit triangle is 0 in every position.** Let s_T be the sum of Φ_i round T, T on the left. For good T there is a unit triangle whose corners are within C·ex(T) of T's. So |s_T| ≤ C·ex(T) for good T, and |s_T| ≤ C for every admissible T.

### Step 3. The averaged law

Let B = B(x, s), s ≥ 20, 𝒯 clean on B, e = e(B), and let L be any unit lattice. Directions are measured against the rows of L.

**Labels.** Two counted good triangles with a common side *straddle* an angle χ* (mod 60°) if χ* lies on the short closed arc between their directions. This arc has length ≤ C(ex(T) + ex(T′)). So the integral over χ* ∈ (20°, 40°) of the number of straddling pairs is ≤ C·e, and some χ* ∈ (20°, 40°) is straddled by at most C·e pairs and is the direction of no triangle. Fix it; "straddling" now refers to it. Give each good T as *label* the representative χ_T ∈ (χ* − 60°, χ*) of its direction. So |χ_T| < 40°, and the labels of non-straddling neighbours differ by at most C(ex(T) + ex(T′)).

For good T let x_T be its centroid and T° the unit triangle with centroid x_T and with one side in the direction of T's chosen side, so that its corners are within C·ex(T) of T's. Turned back by χ_T, T° has sides in the row directions of L: it is an *upward* or a *downward* triangle, the *kind* of T. Non-straddling good neighbours are of opposite kinds (c₁ small).

**Local waves.** Let a_i′ be a_i turned by χ_T, and ξ_i(T) = 2π(a_i′ − a_i). Put P_i(T) = V_i(z)exp(−i⟨ξ_i(T), z − x_T⟩), z a corner of T°. The three corners give the same value, as ⟨a_i′, z − z′⟩ is an integer for two of them. As Σa_i = Σa_i′ = 0, P₁P₂P₃ = 1. For non-straddling good neighbours T, T′

(D2.2) P_i(T′) = P_i(T)exp(i⟨ξ_i(T), x_{T′} − x_T⟩) + O(ex(T) + ex(T′)):

compute both sides with corners of T° and T′° that belong to one common corner of T and T′; these, and ξ_i(T) and ξ_i(T′), differ by O(ex(T) + ex(T′)).

Let Z_i be the function equal to P_i(T) on each counted good T and to 0 on defects.

**Lemma 1.** *For every ψ ∈ C²_c(B(x, s − 10)), real or complex,*
|∫Z_i⟨a_i, ∇ψ⟩| ≤ C[(‖ψ‖_∞ + ‖∇ψ‖_∞)e + ‖∇²ψ‖_∞s²].

*Proof.* All triangles with a non-zero contribution below meet B(x, s − 6) and so lie in B(x, s − 4); defects among them and among their neighbours up to two steps with a common corner number ≤ C·e by (D2.1).

(i) With m_E the midpoint of an edge E, Σ_TΣ_{E⊂∂T}ψ(m_E)Φ_i(E) = 0, as each edge with ψ(m_E) ≠ 0 occurs twice, in opposite senses. So Σ_TΣ_E(ψ(m_E) − ψ(x_T))Φ_i(E) = −Σ_Tψ(x_T)s_T, which is at most C‖ψ‖_∞e by step 2 and (D2.1).

(ii) On the left each defect contributes at most C‖∇ψ‖_∞. For good T replace T by T°, at a cost of C‖∇ψ‖_∞ex(T), and ψ(m_E) − ψ(x_T) by ⟨∇ψ(x_T), m_E − x_T⟩, at a cost of C‖∇²ψ‖_∞ for each of at most Cs² triangles. There remains Σ_{T good}⟨∇ψ(x_T), J_T⟩ with the vector J_T = Σ_E(m_E − x_T)Φ_i(E) over the sides E of T°.

(iii) χ_T and the kind of T fix T° − x_T, and V_i(z)/P_i(T) = exp(i⟨ξ_i(T), z − x_T⟩) at the corners z. So J_T/P_i(T) depends on χ_T and the kind only; write J_T = (√3/4)P_i(T)(−ia_i + h(χ_T)), h a real-analytic vector function, one for each kind. At χ = 0 the numbers ⟨a_i, v⟩ over the sides v are in {−1, 0, 1} and ξ_i = 0. So by D1 (d) Φ_i(E) = −i⟨a_i, n_E⟩P_i(T) on each side, and by the divergence theorem Σ_E(m_E − x_T)⟨a_i, n_E⟩ = ∫_{∂T°}(y − x_T)⟨a_i, n⟩dH¹(y) = |T°|a_i. Hence h(0) = 0.

(iv) *The h-part is small.* Let v₁, v₂, v₃ be the sides of T° as vectors, in counterclockwise order and numbered by the label (v₁ is the side whose direction, turned back by χ_T, is the direction 0° or 180°, by the kind). Put E_k(χ) = exp(−2πi⟨a_i, v_k⟩) − 1. As ⟨a_i′, v_k⟩ is an integer, E_k(χ_T) = exp(i⟨ξ_i(T), v_k⟩) − 1. If all three E_k(χ) are 0, a_i is a shortest dual vector of the unit lattice with a row in direction χ, so χ is a multiple of 60°; for |χ| ≤ 40° this leaves χ = 0. There the derivatives of ⟨a_i, v_k⟩ in χ, ⟨a_i, v_k^⊥⟩, are not all 0. So Σ_l|E_l(χ)|² is χ² times a positive analytic function. As h(0) = 0, the functions h_k = h·conj(E_k)/Σ_l|E_l|² are smooth and bounded on [−40°, 40°], and h = Σ_kh_kE_k.

*Shifts.* The unit triangle {0, v₁, −v₃} is taken to its translate by v₁ by crossing first the side opposite 0 and then, from {v₁, −v₃, v₁ − v₃}, the side from v₁ to v₁ − v₃; both sides contain the corner v₁. In the same way each translate by v_k is reached by crossing two sides at one corner, and the label and the kind say which. For good T let T + v_k denote the triangle of 𝒯 reached from T by crossing the two corresponding sides. Let 𝒢 be the set of good T meeting B(x, s − 6) such that all triangles on these three ways are good and none of the pairs crossed straddles. A good T meeting B(x, s − 6) but not in 𝒢 has a defect or a straddling pair within two steps, so there are at most C·e of them.
For T ∈ 𝒢 the triangle T + v_k has the kind of T, its label is χ_T and its centroid is x_T + v_k, up to O(ex) where "ex" stands here for the sum over the three triangles on the way; and (D2.2), used twice, gives P_i(T)E_k(χ_T) = P_i(T + v_k) − P_i(T) + O(ex). The way back crosses the same sides, which the label and kind of T + v_k determine; so T ↦ T + v_k is injective on 𝒢, and we can write T − v_k.
Put G_k(T) = ⟨∇ψ(x_T), h_k(χ_T)⟩, |G_k| ≤ C‖∇ψ‖_∞. Then
Σ_{T∈𝒢}G_k(T)P_i(T)E_k(χ_T) = Σ_{T∈𝒢}G_k(T)(P_i(T + v_k) − P_i(T)) + O(‖∇ψ‖_∞e) = Σ_T(G_k(T − v_k) − G_k(T))P_i(T) + O(‖∇ψ‖_∞e),
where the last sum runs over the T ∈ 𝒢 with T − v_k ∈ 𝒢: a T with G_k(T) ≠ 0 or G_k(T − v_k) ≠ 0 that is in only one of 𝒢 and 𝒢 + v_k has a defect or a straddling pair within four steps, and there are at most C·e such T. Now |G_k(T − v_k) − G_k(T)| ≤ C‖∇²ψ‖_∞ + C‖∇ψ‖_∞·ex, so the sum is at most C‖∇²ψ‖_∞s² + C‖∇ψ‖_∞e. The good T outside 𝒢 contribute at most C‖∇ψ‖_∞e. So Σ_{T good}P_i(T)⟨∇ψ(x_T), h(χ_T)⟩ is bounded as claimed.

(v) By (i) to (iv), Σ_{T good}(√3/4)P_i(T)⟨a_i, ∇ψ(x_T)⟩ is bounded as claimed. It differs from ∫Z_i⟨a_i, ∇ψ⟩ by at most C‖∇²ψ‖_∞s² + C‖∇ψ‖_∞e, as |T| = √3/4 + ex(T). ∎

### Step 4. Two lemmas on disks with little excess

**Lemma 2.** *There are absolute c₂ > 0, m₀ and C such that: if m ≥ m₀, 𝒯 is clean on B(y, 3m) and e(B(y, 3m)) ≤ e\* ≤ c₂, then there is a unit lattice L_y whose rows have the direction of every triangle that meets B(y, 2m), up to C√e\*, and all but C√e\*·m² points of Y in B(y, m) are within C√e\* of distinct sites of L_y. Moreover all but C√e\*·m² of the triangles of 𝒯 in B(y, m) have their corners within C√e\* of the corners of a unit triangle of L_y, different ones for different triangles, and all but C√e\*·m² + Cm of the unit triangles of L_y in B(y, m) occur in this way.*

*Proof.* Let U° be the open disk of radius 3m − 2 round y. *Directions.* By (D2.1) and c₂ small, all triangles meeting U° are good. Two of them can be joined by a segment in U° between inner points of theirs that avoids the corners; it crosses each triangle at most once, and consecutive triangles share a side. So all their directions agree up to C·e\*: there are unit vectors u₀, …, u₅, u_l at 60°·l from u₀, such that every edge vector of a triangle meeting U° is within C·e\* of some u_l. As all angles are within C·e\* of 60°, six triangles meet at each point of Y in U°, and it has exactly one neighbour N_l(z) with N_l(z) − z near u_l, for each l; the triangles at z are {z, N_l(z), N_{l+1}(z)}.

*The walk.* In the triangle {z, N₀(z), N₁(z)} the edge from N₀(z) to N₁(z) is near u₂, so N₁ = N₂N₀; in {z, N₁(z), N₂(z)} the edge from N₂(z) to N₁(z) is near u₀, so N₁ = N₀N₂. So N₀ and N₂ commute, and N₁, their product, commutes with both (as long as the points stay in U°). Let p₀ ∈ Y be within 1 of y (y lies in an admissible triangle) and z_{jk} = N₀^jN₁^k(p₀) for |j|, |k| ≤ M := ⌈1.25m⌉, negative powers standing for N₃ and N₄. By commutation N₀(z_{jk}) = z_{j+1,k}, N₁(z_{jk}) = z_{j,k+1}, N₂(z_{jk}) = z_{j−1,k+1}, and the triples (j, k), (j + 1, k), (j, k + 1) and (j + 1, k), (j + 1, k + 1), (j, k + 1) go to triangles of 𝒯. The difference of z_{jk} and z_{j′k′} is (j − j′)u₀ + (k − k′)u₁ up to C·e\*(|j − j′| + |k − k′|). For c₂ small and m₀ large this shows: the points z_{jk} are distinct; they lie in B(y, 2.4m) ⊂ U°, since |ju₀ + ku₁| ≤ √3M; the walk never leaves U°.

*The rhombus covers B(y, m).* Let X be the union of the triangles of 𝒯 found from the triples with all indices in [−M, M]. The boundary of the rhombus of indices is mapped to polygonal paths whose distance from y is ≥ (√3/2)M − 1 − Cc₂m − 1 > m for c₂ small, m₀ large. At every other edge or point of X the triangles on all sides belong to X. So X ∩ B(y, m) is closed and open in B(y, m), and not empty: X ⊃ B(y, m). As a triangle of 𝒯 contains no point of Y but its corners, all points of Y in B(y, m) are among the z_{jk}, and all triangles of 𝒯 in B(y, m) come from triples.

*Fine rows.* A *row* is a set of the z_{jk} with k fixed, with j fixed, or with j + k fixed. A row is *fine* if the triangles of X with a corner on it have total excess ≤ √e\*/m. (If e\* = 0 all rows are fine and exact; let e\* > 0.) A triangle has corners on two rows of each of the three families, so at most 2e\*/(√e\*/m) = 2√e\*·m rows of each family are not fine. Along a fine row the lengths of the steps differ from 1, and the angles between consecutive steps from 0, by amounts with sum ≤ C√e\*/m (the turn at a point of the row is 180° less the sum of three angles beside it). So all steps are within C√e\*/m of one unit vector, and as a row has ≤ Cm steps:

(D2.3) *along a fine row the points are p + iu + O(√e\*), i the number of steps, u a unit vector.*

*The lattice.* Let K be the set of k for which the row k is fine. Take fine rows j = j₀ and j = j₁ with j₀, j₁ within C√e\*m + 1 of −M, M. By (D2.3) z_{j₀k} and z_{j₁k} are affine in k up to O(√e\*), and for k ∈ K z_{jk} is affine in j up to O(√e\*). So there are vectors α, β, γ, δ with

z_{jk} = α + jβ + kγ + jkδ + O(√e\*) for k ∈ K, |j| ≤ M.

Take a fine row j + k = q with |q| ≤ C√e\*m + 1 and on it three points with k ∈ K and j within C√e\*m + 2 of −M, 0 and M. On this row z is affine in j up to O(√e\*), so j(q − j)δ is so at these three places, which gives |δ|m² ≤ C√e\*. So the term jkδ is O(√e\*) and can be dropped:

(D2.4) z_{jk} = α + jβ + kγ + O(√e\*) for k ∈ K, |j| ≤ M.

A fine row k near 0, the fine row j = j₀ and the fine row j + k = q have ≥ m steps, so (D2.3) gives |β|, |γ|, |β − γ| = 1 + O(√e\*/m); and β, γ are within C√e\* of u₀, u₁. So β and γ can be replaced by unit vectors at exactly 60°, each moved by O(√e\*/m), without harm to (D2.4). L_y := {α + jβ + kγ : j, k ∈ ℤ}. The z_{jk} with k ∉ K number ≤ C√e\*m·(2M + 1) ≤ C√e\*m². The triples with a row outside K are as few, up to a constant, and a unit triangle of L_y in B(y, m) has indices in [−M, M] or is one of at most Cm. This gives all claims. ∎

**Lemma 3 (bounded radius).** *For all S ≥ 1 and ε > 0 there is e₀ > 0 such that: if 1 ≤ s ≤ S, 𝒯 is clean on B(x, s) and e(B(x, s)) ≤ e₀, then for some unit lattice L all points of Y in B(x, s) are within ε of distinct sites of L, and every site of L in B(x, s) is within ε of a point of Y. Also D(Y, x, s) ≤ ε if e₀ is small enough.*

*Proof.* Else there are counterexamples (Y_n, s_n) with x = 0 and e → 0. The counted triangles are at most CS² in number, so along a subsequence s_n converges, the counted triangles have a fixed combinatorial pattern, and all their corners converge. A limit triangle has sides ≥ 1, circumradius ≤ 1 and area √3/4: its sides are (1, 1, 1) or (1, 1, √3).
If two counted triangles share a side, the limit of this side is 1. Else it is √3, both limit triangles have an angle of 120° opposite it, and 240° > 180° contradicts the Delaunay property, which passes to the limit.
Any two counted triangles are joined by a chain of counted triangles in which neighbours share a side: for triangles that meet the open disk follow a segment in it that avoids the corners. A triangle T that meets the closed disk only in a point p of the circle: if p is inside a side of T, the triangle on the other side of it meets the open disk; if p is a corner of T, the triangles at p follow each other round p with common sides, all are counted, and one of them meets the open disk.
Two points at distance 1 lie in exactly one common unit lattice, and both kinds of limit triangle have all corners in the lattice of any of their sides of length 1. So all limit corners lie in one unit lattice L. The points of Y_n in the disk are corners of counted triangles, so for large n they are within ε of sites, distinct ones as limits of distinct points have distance ≥ 1. Let q be a site of L in B(0, s_n) for infinitely many n. Along a subsequence it lies in the counted triangle of one fixed place in the pattern, so in its limit. A triangle of either kind with corners in L contains no site but its corners, so q is the limit of a point of Y_n. There are finitely many such q. So for large n L has all the properties claimed: a contradiction. ∎

### Step 5. Proof of Theorem U

**Proposition.** *There is an absolute ε₀ > 0 such that: let η_n → 0, s_n → ∞, let 𝒯_n be clean on B(x_n, s_n) with e(B(x_n, s_n)) ≤ η_ns_n, and let L_n be a unit lattice for which the mean over Y_n ∩ B(x_n, s_n/1.02) of Σ_i|V_i − 1|² is at most ε₀. Then D(Y_n, x_n, s_n) → 0.*

**Theorem U follows.** Let P(η, s) be the statement: D(Y, x, s) ≤ ε₀ whenever 𝒯 is clean on B(x, s) and e(B(x, t)) ≤ ηt for 1 ≤ t ≤ s. For such data the hypotheses hold also with any smaller s ≥ 1.
*(A) For some η₀ > 0, P(η₀, s) holds for all s ≥ 1.* Else there are η_n → 0 such that P(η_n, s) fails for some s ≥ 1; let s\*_n be the infimum of these s, and take a counterexample (Y_n, x_n, s_n) with s_n ≤ 1.01s\*_n. By Lemma 3, s_n → ∞ (if s_n ≤ S for infinitely many n, then e ≤ η_nS → 0). So s_n/1.02 ≥ 1 for large n, and s_n/1.02 < s\*_n, so P(η_n, s_n/1.02) holds. Applied to Y_n and x_n it gives L_n as in the Proposition. So D(Y_n, x_n, s_n) → 0, against D > ε₀.
*(B)* If Theorem U failed for some ε, there would be counterexamples (Y_n, x_n, s_n) with η_n → 0. By Lemma 3, s_n → ∞. By (A), once η_n ≤ η₀, P(η₀, s_n/1.02) gives L_n. The Proposition contradicts D > ε. ∎

**Proof of the Proposition.** We drop the index n; replacing η by max(η, 1/s) we may take η > 0. V_i, the labels, P_i, Z_i belong to L = L_n and B = B(x, s).

**Scales.** Let κ = min(η^{−1/8}, s^{1/8}), m = κ√s, e\* = η^{1/4}. Then κ → ∞, m → ∞, m/s ≤ s^{−3/8} → 0, s/m² = κ^{−2} → 0, ηκ² ≤ η^{3/4}.
Let ρ = q ∗ q with q ≥ 0 smooth, radial, supported in the disk of radius ½ round 0, ∫q = 1. Let F(|ζ|) = ∫ρ(u)e^{i⟨ζ, u⟩}du, the square of the transform of q. So 0 ≤ F ≤ 1, F(0) = 1, and F(r) → 0 as r → ∞, faster than any power. Let ρ_m(u) = m^{−2}ρ(u/m) and W_i = Z_i ∗ ρ_m on B(x, s − 4m). |W_i| ≤ 1.

**The law at scale m.** Let g be smooth, |g| ≤ 1, supported in B(x, s − 4m). Then ψ = g ∗ ρ_m has ‖ψ‖ ≤ 1, ‖∇ψ‖ ≤ C/m, ‖∇²ψ‖ ≤ C/m² and its support in B(x, s − 3m) ⊂ B(x, s − 10). As ∫g⟨a_i, ∇W_i⟩ = −∫Z_i⟨a_i, ∇ψ⟩, Lemma 1 gives

(D2.5) ∫_{B(x, s−4m)}|⟨a_i, ∇W_i⟩| ≤ C(ηs + s²/m²) = Cs(η + κ^{−2}) = o(s).

So the integral of |W_i(y + ta_i) − W_i(y)| over the y ∈ B(x, s − 4m) for which the segment stays in this disk is o(s²), uniformly for |t| ≤ 2s. *(So the change is o(1) in mean over every set of such y of area ≥ cs², c > 0 fixed. When the segments are nearly as long as the diameter these y fill a thin lens only, and nothing is said of the mean over it.)*

**Typical centres.** y ∈ B(x, s − 4m) is *typical* if e(B(y, 3m)) ≤ e\* and no straddling pair has a triangle that meets B(y, 3m). A triangle meets B(y, 3m) for y in a set of area ≤ Cm². So the integral of e(B(y, 3m)) over y is ≤ Cm²ηs, and as there are at most Cηs straddling pairs, the share of atypical y is at most C(m²ηs/e\* + ηs·m²)/s² ≤ Cηκ²/e\* ≤ Cη^{1/2} → 0.
Let y be typical. For large n Lemma 2 gives L_y. The triangles that meet B(y, 2m) are joined by chains in B(y, 3m), none straddles, so all their labels are within C√e\* of one representative χ_y of the direction of L_y's rows, |χ_y| ≤ 40° + o(1). Let a_i′ be a_i turned by χ_y, a shortest dual vector of L_y, and ξ_i(y) = 2π(a_i′ − a_i). On the sites z of L_y, V_i(z) = exp(−2πi⟨a_i′, z⟩)exp(i⟨ξ_i(y), z⟩), and the first factor is constant there. So on the sites of L_y V_i equals the plane wave w_y^i(z) = g_i(y)exp(i⟨ξ_i(y), z − y⟩) with a number g_i(y) of modulus 1. As V₁V₂V₃ = 1 and Σξ_i = 0, **g₁g₂g₃ = 1.** The number r(y) := |ξ_i(y)| = 4πq₀|sin(χ_y/2)| is the same for i = 1, 2, 3. Put f(y) = F(m·r(y)). At the other y of B(x, s − 4m), a share o(1), put f(y) = 0.

(D2.6) *Uniformly over typical y: W_i(y) = f(y)g_i(y) + o(1), and (√3/2)Σ_{z∈Y}V_i(z)ρ_m(y − z) = f(y)g_i(y) + o(1); also (√3/2)Σ_{z∈Y}ρ_m(y − z) = 1 + o(1).*
Proof. By Lemma 2, for all but o(m²) triangles T in B(y, m) the corners are within o(1) of a unit triangle of L_y with centroid X_T, and P_i(T) = w_y^i(X_T) + o(1); these X_T run through the centroids of all unit triangles of L_y in B(y, m) but o(m²). As ρ_m ≤ Cm^{−2} and |∇ρ_m| ≤ Cm^{−3}, W_i(y) = (√3/4)Σ_Xw_y^i(X)ρ_m(y − X) + o(1), X over all centroids. They form two translates of L_y. By Poisson summation (L_y has 2/√3 sites per unit area) each translate gives ½F(m·r(y))g_i(y) plus terms bounded by F(m|ξ_i(y) − 2πb|), b ≠ 0 in the dual lattice of L_y. Now |ξ_i(y) − 2πb| = 2π|a_i − (a_i′ − b)|, and a_i′ − b is a dual vector other than a_i′. If it is one of the other five shortest ones, it makes an angle ≥ 20° − o(1) with a_i and is at distance ≥ 2q₀sin 10° − o(1) > .4 from it. If it is 0 the distance is q₀, and all others have length ≥ √3q₀ = 2, hence distance ≥ 2 − q₀ > .8. So the terms with b ≠ 0 have a sum o(1), as m → ∞. The second sum runs over sites instead of centroids, and the third has V_i replaced by 1; they are treated in the same way. ∎

**(a) f is nearly constant.** By (D2.6), f = |W₁| + o(1) = |W₂| + o(1) off a share o(1). By (D2.5) the integral of |f(y + ta_i) − f(y)|, i = 1, 2, over the y for which the segment stays in B(x, s − 4m) is o(s²), uniformly for |t| ≤ 2s. Two points of a parallelogram with sides along a₁ and a₂ in B(x, s − 4m) are joined by two such shifts inside it. So on a parallelogram of size ≥ c(δ)s, f is within o(1) of a constant off a share o(1). Fix δ > 0. Finitely many such parallelograms in B(x, (1 − δ/2)s), overlapping in a chain in sets of area ≥ c(δ)s², cover B(x, (1 − δ)s). So there f is within o(1) of one number f̄ off a share o(1).

**(b) f̄ ≥ 3/4 − o(1).** Averaging the hypothesis on L over y ∈ B(x, s/1.02 − m), all but a share C√ε₀ + o(1) of these y are typical and such that the mean of Σ_i|V_i − 1|² over Y ∩ B(y, m) is ≤ √ε₀. For them (D2.6) gives |f(y)g_i(y) − 1| ≤ Cm^{−2}Σ_{z∈Y∩B(y, m)}|V_i(z) − 1| + o(1) ≤ Cε₀^{1/4} + o(1) ≤ ¼ + o(1), if ε₀ is small, which fixes ε₀. So f ≥ ¾ − o(1) on a set of positive share, and f̄ ≥ ¾ − o(1). **So f ≥ ½ on B(x, (1 − δ)s) off a share o(1), and there r(y) ≤ C/m,** since F(r) → 0 as r → ∞.

**(c) The phases are linear.** Extend g_i to all y by g_i = W_i/|W_i| where |W_i| ≥ ¼, and 1 elsewhere. At typical y with f ≥ ½ this changes g_i by o(1) only. By (D2.5) the integral of |g_i(y + ta_i) − g_i(y)| over the y ∈ B(x, (1 − δ/2)s) with y + ta_i in this disk is o(s²), uniformly in |t| ≤ 2s. (In this part (b) is used with δ/2 for δ.)
Let ℓ = ℓ(δ) > 0 be small and Π = {y₀ + αsa₁ + βsa₂ : |α|, |β| ≤ 3ℓ} ⊂ B(x, (1 − δ/2)s). Let |t| ≤ ℓ. The relations "≈" below hold up to o(1) in mean over the part |α|, |β| ≤ 2ℓ of Π, uniformly in t; all points used lie in Π. Let H_t(y) = g₁(y − tsa₂)·conj g₁(y).
- H_t is nearly invariant under shifts along a₁, since g₁ is.
- As −a₂ = a₁ + a₃, H_t(y) ≈ g₁(y + tsa₃)·conj g₁(y). With g₁ = conj(g₂g₃) and g₃ nearly invariant along a₃ this is ≈ g₂(y)·conj g₂(y + tsa₃), and as a₃ = −a₁ − a₂ and g₂ is nearly invariant along a₂, it is ≈ g₂(y)·conj g₂(y − tsa₁). So H_t is nearly invariant along a₂ too.

Hence, as in (a), H_t(y) ≈ E(t), its mean over the part |α|, |β| ≤ ℓ. So |E(t)| = 1 − o(1), and H_{t+t′}(y) = H_{t′}(y − tsa₂)H_t(y) gives E(t + t′) = E(t)E(t′) + o(1), uniformly for |t|, |t′|, |t + t′| ≤ ℓ. For each n, E is continuous (translation is continuous in L¹) and E(0) = 1. So for large n E/|E| = e^{iφ} with φ continuous on [−ℓ, ℓ], φ(0) = 0. The function φ(t + t′) − φ(t) − φ(t′) is continuous on a connected set, within o(1) of 2πℤ, and 0 at the origin; so its modulus is at most some μ = o(1) everywhere.
*Doubling.* Let λ = φ(ℓ)/ℓ and r(t) = φ(t) − λt, so r(ℓ) = 0 and |r(t + t′) − r(t) − r(t′)| ≤ μ. Let M = |r(t₀)| be the maximum of |r| on [0, ℓ]. If t₀ ≤ ℓ/2, then M ≥ |r(2t₀)| ≥ 2M − μ, so M ≤ μ. If t₀ > ℓ/2, then |r(ℓ − t₀)| ≥ M − μ, and doubling ℓ − t₀ gives M ≥ 2(M − μ) − μ, so M ≤ 3μ. For t < 0, r(t) = −r(−t) + O(μ).
So E(t) = e^{iλt} + o(1) uniformly for |t| ≤ ℓ, with a real λ on which nothing is assumed (it may be unbounded along the sequence). Now g₁(y − tsa₂) ≈ e^{iλt}g₁(y) and g₂(y − tsa₁) ≈ e^{−iλt}g₂(y). So g₁(y)e^{iλβ} is nearly invariant along a₂, and along a₁; and g₂(y)e^{−iλα} likewise. On the part |α|, |β| ≤ ℓ both are therefore within o(1) of constants off a share o(1), and g₃ = conj(g₁g₂).
We have ⟨a₂, a₁^⊥⟩ = 2/√3, ⟨a₁, a₂^⊥⟩ = −2/√3 and Σa_i^⊥ = 0. So for y − y₀ = αsa₁ + βsa₂ the products of y − y₀ with a₁^⊥, a₂^⊥, a₃^⊥ are (2s/√3) times β, −α, α − β. On this part g₁, g₂, g₃ are, up to o(1) and constant factors, e^{−iλβ}, e^{iλα}, e^{−iλ(α−β)}. So with λ̂ = −√3λ/(2s): g_i(y) = c_i·exp(iλ̂⟨y − x, a_i^⊥⟩) + o(1) off a share o(1) of this part, |c_i| = 1, **with the same λ̂ for i = 1, 2, 3.**
Finitely many such parts, their number depending on δ only, overlap in a chain in sets that contain disks of radius c(δ)s, and cover B(x, (1 − δ)s). On such an overlap two of these forms agree up to o(1) off a share o(1). The mean of exp(i⟨b, u⟩) over a disk of radius c(δ)s is near 1 in modulus only if |b|s is near 0. So their λ̂ differ by o(1)/s, and then their c_i by o(1). Along the chain this gives one form on B(x, (1 − δ)s). As c₁c₂c₃ = 1 + o(1), we may change c₃ by o(1) so that **c₁c₂c₃ = 1**:

(D2.7) g_i(y) = c_i·exp(iλ̂⟨y − x, a_i^⊥⟩) + o(1) for all y ∈ B(x, (1 − δ)s) off a share o(1).

**(d) The lattice.** Call y ∈ B(x, (1 − δ)s) *fine* if it is typical, f(y) ≥ ½ and (D2.7) holds at y. By Fubini, for all fine y but a share o(1), the points y + u are fine for all u ∈ B(0, m/4) but a share o(1). Take such y and u. B(y, m) ∩ B(y + u, m) contains a disk of radius m/2, and there all but o(m²) points of Y are within o(1) of L_y and of L_{y+u}. At those points w_y^i = V_i + o(1) = w_{y+u}^i. Both waves have frequency ≤ C/m; so their quotient is c·exp(i⟨b, z − y⟩) with |c| = 1, |b|m ≤ C, and it is 1 + o(1) at all but o(m²) of the points of Y in a disk of radius m/2. These points are, up to o(m²) of them and up to o(1), all sites of L_y in this disk, and so equidistributed at scale m. So |b|m = o(1) and c = 1 + o(1) (take a limit of bm and c along a subsequence: the limit wave is 1 on a disk). So w_y^i = w_{y+u}^i + o(1) on B(y, m), and at the point y + u: g_i(y + u) = g_i(y)exp(i⟨ξ_i(y), u⟩) + o(1). By (D2.7) at y and y + u the left side is g_i(y)exp(iλ̂⟨u, a_i^⊥⟩) + o(1). So exp(i⟨λ̂a_i^⊥ − ξ_i(y), u⟩) = 1 + o(1) for all u ∈ B(0, m/4) but a share o(1). By the mean over this disk,

(D2.8) |ξ_i(y) − λ̂a_i^⊥| = o(1)/m, and so |λ̂| ≤ C/m.

For all but o(m²) of the points z ∈ Y ∩ B(y, m), therefore, V_i(z) = w_y^i(z) + o(1) = g_i(y)exp(iλ̂⟨z − y, a_i^⊥⟩) + o(1) = c_i·exp(iλ̂⟨z − x, a_i^⊥⟩) + o(1).
Let ω = λ̂/(2π), R the turn by the angle ω, and a_i\* = Ra_i = a_i + ωa_i^⊥ + O(ω²). As ω²s ≤ Cs/m² = Cκ^{−2} → 0, for those z

exp(−2πi⟨a_i\*, z − x⟩) = V_i(z)·exp(2πi⟨a_i, x⟩)·exp(−iλ̂⟨z − x, a_i^⊥⟩) + o(1) = c_i·exp(2πi⟨a_i, x⟩) + o(1).

The three numbers c_i·exp(2πi⟨a_i, x⟩) have modulus 1 and product 1. So there is a vector τ with exp(−2πi⟨a_i\*, τ⟩) equal to them for i = 1, 2, and then for i = 3. The waves V_i\*(z) = exp(−2πi⟨a_i\*, z − x − τ⟩) belong to the unit lattice L\* that is L turned by ω and moved so that x + τ is a site, and V_i\*(z) = 1 + o(1) for those z.
This last statement doesn't mention y. The y used fill B(x, (1 − δ)s) up to a share o(1), so V_i\*(z) = 1 + o(1) for all z ∈ Y ∩ B(x, s) but a share o(1) + Cδ: count pairs (y, z) with |y − z| ≤ m. Each |V_i\* − 1|² is ≤ 4. So D(Y, x, s) ≤ o(1) + Cδ for each fixed δ > 0, and D(Y, x, s) → 0. ∎

### Step 6. Proof of Theorem D2

We may take σ < ½ and ε < 1. Let δ > 0 be small against ε (how small is said below), and let B = B(c, H), H ≥ 10, 𝒯 clean on B, e(B) ≤ ϑH.

**H ≤ 1/δ.** Then e(B) ≤ ϑ/δ, and Lemma 3 with S = 1/δ and σ for ε gives a unit lattice that fits Y on B up to σ with share 0, if ϑ is small enough.

**H > 1/δ, points near sites.** Let ε₁ > 0 be small, depending on σ and δ, and η the number of Theorem U for ε₁. Call x ∈ B(c, δH) *bad* if e(B(x, t)) > ηt for some t with 1 ≤ t ≤ (1 − δ)H; note B(x, t) ⊂ B. By Vitali's covering lemma (a family of disks of bounded radii contains disjoint disks whose 5-fold enlargements cover all of them) there are disjoint disks B(x_j, t_j) of this kind whose 5-fold enlargements cover the bad x. An admissible triangle meets at most C disjoint disks of radius ≥ 1. So ηΣt_j ≤ Σe(B(x_j, t_j)) ≤ C·e(B) ≤ CϑH, and the bad x have area ≤ 25πΣt_j² ≤ 25πHΣt_j ≤ C(ϑ/η)H². For ϑ small against δ²η this is less than πδ²H², so some x ∈ B(c, δH) is not bad. Theorem U on B(x, (1 − δ)H) gives a unit lattice L for which the mean of Σ_i|V_i − 1|² over Y ∩ B(x, (1 − δ)H) is ≤ ε₁. A point z with |V_i(z) − 1| small enough for i = 1, 2, in terms of σ, is within σ of a site. So all but C(σ)ε₁H² ≤ δH² points of Y in B(x, (1 − δ)H) are within σ of sites, and the sites are distinct, since two points of Y near one site would have distance ≤ 2σ < 1. The points of Y in B outside B(x, (1 − δ)H) lie in the ring between the circles of radii (1 − 2δ)H and H round c. Its width is 2δH > 2, so it holds at most CδH² points of Y. Together: all but CδH² of the points of Y in B are within σ of distinct sites of L.

**H > 1/δ, sites near points.** This follows from the first half by counting:

**(D2.9)** *Let 𝒯 be clean on B(c, H), H ≥ 10, and let all but ε′H² of the points of Y in B(c, H) be within σ < ½ of distinct sites of the unit lattice L. Then all but at most ε′H² + C·e(B(c, H)) + CH of the sites of L in B(c, H) are within σ of a point of Y.*
*Proof.* Let N be the number of counted triangles. They cover B, so (√3/4)N ≥ πH² − e(B). Their angles add up to πN, and to at most 2π at each point of Y; so they have at least N/2 corners, of which at most CH lie outside B. So |Y ∩ B| ≥ (2/√3)(πH² − e(B)) − CH. All but ε′H² of these points are paired with distinct sites, at most CH of which lie outside B. The sites of L in B number at most (2/√3)πH² + CH. Subtract. ∎

So all but CδH² + CϑH + CH ≤ C(2δ + ϑ)H² sites of L in B are within σ of a point of Y (H > 1/δ). Choose δ, and then ϑ, so that all these shares are ≤ ε. ∎

## D3. Two lattices that nearly agree

> **Theorem D3.** There are absolute ε_a > 0, H_a and C such that: let R be a rectangle with sides between H/10 and 10H, H ≥ H_a, let Λ₁, Λ₂ be unit lattices and ε ≤ ε_a, and let at least 9/10 of the sites of Λ₁ in R lie within ε of sites of Λ₂. Then there is a rigid motion ι, a turn by an angle ≤ Cε/H and a translation, that maps Λ₁ onto Λ₂ and has |ι(m) − m| ≤ Cε for all m ∈ R.

*Proof.* Let d₁, d₂ be unit vectors of Λ₁ (differences of sites) with d₂ at 60° counterclockwise from d₁. The sites m ∈ R of Λ₁ for which one of m, m + d₁, m + d₂ is outside R or not within ε of Λ₂ are at most a share 3/10 + C/H. So for some m all three are within ε of sites of Λ₂. So d₁ and d₂ are within 2ε of differences b₁, b₂ of sites of Λ₂. Such differences have lengths 0, 1 or ≥ √3; so |b₁| = |b₂| = 1, the angle from b₁ to b₂ is a multiple of 60° near 60°, hence 60°, and b_j = Q(d_j), Q the turn by an angle α with 2|sin(α/2)| = |b₁ − d₁| ≤ 2ε. So Λ₂ = Q(Λ₁) + k for some vector k.
Let E(m) = Q(m) + k − m. This is a constant, or a similarity with factor ϱ = 2|sin(α/2)| ≤ 2ε. Let Λ₀ be the lattice of all differences of sites of Λ₂. As Q(m) + k ∈ Λ₂ for m ∈ Λ₁, a site m of Λ₁ is within ε of Λ₂ exactly if E(m) is within ε of a vector of Λ₀.

*Claim: ϱH ≤ C′ε with an absolute C′.* Suppose ϱH > C′ε. E(R) is a rectangle with sides ≤ 10ϱH, so it meets at most C(ϱH + 1)² of the disks of radius ε round the vectors of Λ₀. The preimage of such a disk under E is a disk of radius ε/ϱ, which holds at most C(ε/ϱ + 1)² sites of Λ₁. So at most C[(ϱH + 1)(ε/ϱ + 1)]² = CH²[ε + ϱ + ε/(ϱH) + 1/H]² ≤ CH²[3ε + 1/C′ + 1/H]² sites of Λ₁ in R are within ε of Λ₂. R has at least cH² sites, c > 0 absolute (H ≥ H_a). For C′ and H_a large and ε_a small this is less than 9/10 of them, a contradiction.

So E varies by at most ϱ·diam(R) ≤ Cε on R, and at some m ∈ R it is within ε of a vector b ∈ Λ₀. So |E − b| ≤ Cε on R. Put ι(m) = Q(m) + k − b. It maps Λ₁ onto Λ₂ − b = Λ₂, |ι(m) − m| ≤ Cε on R, and |α| ≤ 2ϱ ≤ Cε/H. ∎

> ◇ **Corollary D3′ (squares, rectangles, strips).** Let G be a union of N disks B₁, …, B_N of radii between κ₀H and H, κ₀ ≤ 1, such that for every j ≥ 2 there is an i < j for which B_i ∩ B_j contains a disk of radius κ₀H. For all σ, ε > 0 there is ϑ > 0, depending on σ, ε, κ₀, N only, such that: if H ≥ 1/ϑ, 𝒯 is clean on every B_j and e(B_j) ≤ ϑH for every j, then one unit lattice L fits Y on all the B_j up to σ with share ε: all but εH² of the points of Y in G are within σ of distinct sites of L, and all but εH² of the sites of L in G are within σ of a point of Y.

*Proof.* We may take σ < ½, as a fit up to a smaller σ is one up to a larger. Let σ′ and ε′ be as small as asked for below, and ϑ₀ the ϑ of Theorem D2 for them. We take ϑ ≤ κ₀ϑ₀, ϑ ≤ κ₀/10 and ϑ ≤ κ₀/H_a, with the H_a of Theorem D3, and also so small, as ε′, that N(ε′ + Cϑ) ≤ ε in the last line below. Then κ₀H ≥ H_a, and each B_j, of radius H_j ≥ κ₀H, has H_j ≥ 10 and e(B_j) ≤ ϑH ≤ ϑ₀H_j. So Theorem D2 gives a unit lattice L_j for each B_j, up to σ′ and with share ε′. Let B_i ∩ B_j contain the disk B′ of radius κ₀H, and let R be a square of side κ₀H in B′ with the same centre. All but 2ε′H² of the sites of L_j in R are within σ′ of points of Y in B_j ∩ B_i that are within σ′ of sites of L_i (a point of Y serves one site). For ε′ small against κ₀² that is more than 9/10 of the sites in R. D3 (with κ₀H for H) gives a rigid motion that maps L_j onto L_i, turns by ≤ Cσ′/(κ₀H) and moves the points of R by ≤ Cσ′; so it moves every point of G by ≤ C(κ₀, N)σ′. Following the earlier disks back to B₁ we find rigid motions that map L_j onto L := L₁ and move the points of G by ≤ C(κ₀, N)σ′. So all points of Y in G but Nε′H² are within C(κ₀, N)σ′ ≤ σ < ½ of sites of L, distinct as Y is 1-separated. For the sites: a site q of L in B_j is the image of a site q′ of L_j with |q − q′| ≤ C(κ₀, N)σ′. For all q but the ≤ CH ones that near to the circle of B_j, q′ lies in B_j; and all but ε′H² of the sites of L_j in B_j are within σ′ of a point of Y. So all but N(ε′ + C/H)H² ≤ N(ε′ + Cϑ)H² of the sites of L in G are within σ of a point of Y. ∎

So, with one line each (*clean* on a square, a rectangle or a strip means what it means on a disk): *the middle half of a square* Q of side H on which 𝒯 is clean lies in the inscribed disk of radius H/2, so D2 itself gives one lattice there. *A whole square, or a rectangle with sides between κ₀H and H*, clean and with excess ≤ ϑH: for every δ > 0 it contains such a union G, with a smaller number κ′(δ, κ₀) in the place of κ₀ and with N ≤ N(δ, κ₀), that leaves out an area ≤ δH², which holds ≤ CδH² + C(δ, κ₀)H points and sites; so one lattice fits it with share ε. *A strip* of width κ₀H round an arc or segment of length ≤ H is a union of a bounded number of such disks up to a share δ of its area, with the same conclusion.

## D4. The triangles have the direction of the lattice

Small excess doesn't fix the direction of a triangle: the triangle (1, 1, √3) is admissible, has excess 0, and its long side makes 30° with the rows of the lattice through its corners.

> **Theorem D4.** There are absolute σ₀ > 0 and C such that: let H ≥ 10, let 𝒯 be clean on B(c, H), and let a unit lattice L fit Y on B(c, H) up to σ ≤ σ₀ with share ε. Then the triangles of 𝒯 in B(c, H) whose corners are within σ of the three corners of a unit triangle of L cover all of B(c, H) but an area ≤ C(ε + 1/H)H². Each of them has sides of length ≤ 1 + 2σ, and its edge directions agree mod 60° with the direction of L up to Cσ.

So as ε, σ → 0 and H → ∞, all but a share o(1) of the area of the disk is covered by Delaunay triangles whose direction is that of L up to o(1). (For bounded H the triangles that cross the circle can't be controlled by a fit inside; hence the 1/H.) No excess is used, only admissibility.

*Proof.* A counted triangle has area ≤ (3√3/4)R² < 1.3, so it is enough to count triangles.
(i) The counted triangles that meet the ring between the circles of radii H − 4 and H number ≤ CH. The others lie in B(c, H − 4).
(ii) At most εH² points of Y in B(c, H) are not within σ of the site paired with them. All angles are ≥ 30°, so each is a corner of at most 12 triangles.
(iii) Let T be any other triangle, z₁, z₂, z₃ its corners and q₁, q₂, q₃ the sites paired with them, |z_j − q_j| ≤ σ, distinct. The sides of T lie in [1, 2], so the sides of q₁q₂q₃ lie in [1 − 2σ, 2 + 2σ]: they are 1, √3 or 2, as the distances in a unit lattice are 1, √3, 2, √7, …. The angles of T are ≥ 30° and its circumradius is ≤ 1, so q₁q₂q₃ is not degenerate and has circumradius ≤ 1 + Cσ < 1.1. The area of a lattice triangle is a multiple of √3/4. Among the triples from {1, √3, 2} that are sides of a non-degenerate triangle, this excludes (1, √3, √3), (1, 2, 2), (√3, √3, 2) and (√3, 2, 2), whose areas are √11/4, √15/4, √2 and √39/4, and the circumradius excludes (2, 2, 2). There remain (1, 1, 1), (1, 1, √3), (1, √3, 2) and (√3, √3, √3).
In the last three cases the circumradius is 1 and the circumcentre q is a site of L: for (1, 1, √3) it is the reflection of the apex in the long side, for (1, √3, 2) the midpoint of the side 2, for (√3, √3, √3) the centre: such a triangle has, up to a symmetry of L, the corners 0, d₁ + d₂, 2d₂ − d₁ with unit vectors d₁, d₂ of L at 60°, and its centre is d₂. The circumcentre and circumradius of T differ from q and 1 by ≤ Cσ. The open circumdisk of T holds no point of Y, so no point of Y is within 1 − Cσ > σ of q. Also q ∈ B(c, H). So q is one of the at most εH² sites of L in B(c, H) that are not within σ of a point of Y. All T with this q lie in B(q, 1 + Cσ), so there are at most C of them. Hence at most CεH² triangles T are of the last three kinds.
(iv) All other triangles are of the kind (1, 1, 1): q₁q₂q₃ is a unit triangle of L. Then the sides of T are ≤ 1 + 2σ, and each has a direction within Cσ of the corresponding side of q₁q₂q₃. The triangles counted in (i) to (iii) number ≤ C(ε + 1/H)H². ∎

## D5. The direction of a disk is well defined

> ◇ **Theorem D5.** There are absolute σ_a > 0, H_a and C such that: if H ≥ H_a, and two unit lattices L and L′ both fit the same 1-separated set Y on the same disk B(c, H), up to σ ≤ σ_a and with shares ≤ 1/100, then the directions of L and L′ differ by at most Cσ/H mod 60°. More: a rigid motion with an angle ≤ Cσ/H that moves every point of B(c, H) by ≤ Cσ maps L onto L′.

*Proof.* Let R be the square of side H with centre c. It lies in B(c, .71H). It contains at least (2/√3 − o(1))H² ≥ 1.15H² sites of L for H ≥ H_a. All but .01H² of them are within σ of a point of Y; choose one for each. The points chosen lie in B(c, H), and a point is chosen for one site only, as 2σ < 1. All but .01H² of these points are within σ of a site of L′. So all but .02H² < (1/10)·1.15H² of the sites of L in R are within 2σ of sites of L′. Theorem D3 with ε = 2σ (σ_a = ε_a/2) gives a rigid motion ι of L onto L′ with an angle ≤ Cσ/H and |ι(m) − m| ≤ Cσ on R; on B(c, H), whose points have distance ≤ H from c ∈ R, |ι(m) − m| ≤ Cσ follows with another C. The turn by the angle of ι takes the direction of L to that of L′. ∎

**If only "points near sites" is known.** Suppose of L or of L′ only the first half of the fit is given, all but ε′H² points of Y in B(c, H) within σ of distinct sites. If 𝒯 is clean on B(c, H) and e(B(c, H)) ≤ ϑH with ϑ ≤ 1, then (D2.9) gives the second half with share ε′ + C(1 + ϑ)/H. So D4 and D5 apply to such lattices too, for ε′ ≤ 1/200 and H ≥ H_a so large that C(1 + ϑ)/H ≤ 1/200.

**Self-check:** every C is absolute unless its variables are shown. Order of choice in D2: σ, ε; then δ; then ε₁ and η (Theorem U); then ϑ. In Theorem U: ε₀ is absolute, fixed in (b); in the Proposition δ is fixed first and then n → ∞.
Exists: "the two points m" (D1): |pq| ≤ 2 as R ≤ 1; at |pq| = 2 they coincide. "The triangle across ℓ" (D2.1): the covered open disk holds the inside of ℓ. "χ\*": a mean over (20°, 40°). "T + v_k": two crossings at one corner, T in 𝒢. "L_y": Lemma 2, y typical. "L_n": the failing scale is within 1% of the least one, or P(η₀, ·). "E(t)": a mean. "λ": the continuous lift φ, φ(0) = 0. "τ": two linear equations with independent a₁\*, a₂\*. "The good x" in step 6: an area count after Vitali. "The site paired with a point": the fit. "The circumcentre site q" (D4): three cases listed.
Cases at a boundary: e = 0 (Lemma 2 with exact rows, Lemma 3); η = 0 (replaced by 1/s); H = 10 (Lemma 3); a triangle that touches the disk in one point (Lemma 3, by the fan of a corner); ϱ = 0 in D3 (E constant); H bounded in D4 (the term 1/H makes the statement empty).

**Credit.** Outside results used: Vitali's covering lemma; Poisson summation; continuity of translation in L¹; Fubini. The doubling argument in step 5 (c) is the usual proof of the stability of additive functions on an interval (Hyers, Ulam), written out.

(Appendix E of the second version, with its Theorem E and everything numbered E0 to E12, is gone: Sections 9.4 to 9.9 take its place. These numbers aren't used again.)

# Weakest places

*For a reader who wants to break this text: start here.*

**Who has read what.** No independent reader has read this third version as it stands. Eighteen helpers of the authors, each given the text and nothing else, read it in parts (`chain3/fresh/`):

- Six read what is new or much changed, in the first build: 9.4 to 9.8; 9.0, 9.1 and 9.9 to 9.11; Section 6; Sections 3.3 and 5; Appendix D; the frame with all references. They found one hypothesis that its only use didn't meet (in (9.0)), one definition with two readings (V in Lemma A), a false sentence in 9.11, some false sentences about the text, and about forty wordings.
- Two read, one after the other, the lines changed after that. They found one condition left out (on ϑ, in the proof of Corollary D3′), one more false sentence in 9.11, and fourteen wordings.
- Five read what had had no such reader: Section 0 with 1.0 to 1.5; 1.6 to 1.10; Section 2 with 3.1 and 3.2; Sections 4, 7 and 8; Appendix C with D1. They found five false sentences in self-checks and heads, a count of rounding errors that didn't say why it holds, and about twenty wordings.
- Two read, one after the other, the lines changed after that. The first found one reason that doesn't suffice (for the last sums of program I, in 3.2.3), one remark that is false if read literally, and five wordings. The second also had the code of program I, and counted these roundings alone before it read the count that now stands in 3.2.3: the two counts agree. It found two gaps in the reasons given for the count, and four wordings.
- Three read again, in the build before the last, the parts where a fault would matter most: 9.4 to 9.8; 9.0, 9.1 and 9.9 to 9.11; Section 6. They derived each step again and found none that is false or without a reason. They asked for three clauses (in 6.2, 6.7 and 9.6).

None of them found a false step in a proof. What they found is repaired here; the repairs after the last reader only the authors have read. The programs were not run again for this version.

Behind this version are the following readings, all of them in prose:

- *The first version.* Each part had one hostile reader besides its author, and one of these went through the whole once, for the fit of its parts and the citations. After that two readers, each alone and with helpers, derived the whole again, statement by statement. Both confirmed it with repairs, 40 and 7 in number.
- *What changed in the second version.* A third reader, with helpers, read all the changed passages. Of the 60 changes listed as arguments 53 held as printed and seven needed a small repair (`fixreview/REVIEW_SK292.md`).
- *Most of the second version, one piece at a time.* Codex, OpenAI's coding agent, read Section 1 without 1.0, Sections 2 to 4, 5.2 to 5.5, 6 to 8, Appendix C, Appendix D without its part D1.2, the gluing lemma of the former Appendix E (both gone here), and program II of certificate A.1. It took as given what a piece quotes from elsewhere and the printed output of the programs. Appendix B.2 says what it found. It wasn't given Section 9 or the programs of A.4.
- *The draft of the new end* (9.4 to 9.10). One reader, with two helpers, confirmed it with nine repairs (`gainreview/REVIEW_SK293.md`). The text here is written out anew from that draft.

This version holds the repairs they asked for, but for two small ones of the second reader, which the authors declined and the third reader found unneeded. All these readers are AI agents; all but Codex belong to the project and are of the same make as the authors. Two statements that were false as printed (Lemma 3.9; a sentence in step 5 of the proof of Theorem D2) and one false inference (after (6.11)) had been passed by both readers of the whole first version. The third reader too had at first passed Lemma 3.9, (6.11) and two smaller faults (the count in Lemma 6.4, the rule for the points left out in 5.4). Codex found all of them. So there may be more of this kind.

**Read by nobody but the authors and their helpers:** Section 9 from 9.4 on as it is written out here, every other passage that changed after the second version, and the fit of the new end to the older parts.

**First: what is new in this version** (the full list: `chain3/CHANGES3.md`). Section 9 from 9.4 on, whole. In the older parts: Lemma 3.9 (the triangles of 𝒯⁺ are asked to be admissible); (6.11), now a sum at one n, with cases 1 and 2 after it; the count of triangles in Lemma 6.4; the points left out beside a bisector in 5.4 and the ends in 5.5 (c); step 5 of the proof of Theorem D2 (an integral in place of a mean); the rule for the paths in 4.1, and (4.6) for depths ≥ 0; one-sided derivatives in (1.18) and (1.34); the count of the last roundings of program I in 3.2.3 (before, a miss was said not to matter, for a reason that doesn't suffice); the repaired form of program II (`cert2_safe.cpp`); the choice of r in 6.3, the shares in (6.3), the choice of ϑ in Corollary D3′. Most of these faults were of one kind: a rule stated for one place, or a limit taken term by term, reached further than the hypotheses do.

**Ranked by risk.**

1. **Proposition B (Sections 9.4, 9.5, 9.8).** New, and Theorem G rests on it. A nearly shortest bad box is cut into two halves. Places to try: both halves must be good up to their ends, so m̂ must vanish on the *closed* box off the strip of the graph, its lateral sides, top and bottom included; one lattice must fit on a rectangle up to its sides (Corollary D3′); the count by Vitali's theorem has two kinds of vertical lines, and those of the second kind must cost at least .09 more, which needs c_\* < 2b − .09 (by (9.2) there is .0018 to spare); the statement on slices for countably many classes at once; Lemma 2.3 for small boxes 120 times as high as wide, at slopes up to 100.
2. **Theorem G (Section 9.9).** New. Rows of an exact lattice are laid over a stretch of the rim. Places to try: where the rows end; that the Delaunay triangles of A_n near the rim stay Delaunay triangles (this uses that their circumcentres lie in F); that the first run is bad although ι is fixed and ε is small; that the uppermost interval of almost every vertical line lies in the class that has the trace there; the runs much longer than √D_n, where the proof is that of 6.7 and needs (6.11) at each n.
3. **Lemma A (Section 9.6).** New. A wall over a lattice at *exactly* 30° is built from windows whose lattices are only nearly at 30°, and from their mirror images. Places to try: which conditions of 6.4 are dropped, and why that does no harm (30° isn't in 𝒢, as the wall runs along a lattice vector there); the corners of the zigzag, at slopes up to 100 (a program with floating point numbers built the wall at slopes 0, .35, 1, 3 and 5 only: `gainreview/sk293_wall.py`); that the sites near a cut are sorted by their partners in the copy, not by their own level (sorted the other way, that program had pairs closer than 1).
4. **The order of the constants (9.11).** New as a table. Boxes, short boxes and runs of the rim each bring their own constants, and those of 9.9 must come after x_B. A circle would break the proof though every single line looks right.
5. **Section 6 (Theorem 6.1).** The longest chain of limits. Its first reader found one incomplete step and five small faults; later the inference after (6.11), which took lower limits term by term, turned out to be wrong in both earlier versions. All are repaired. Places to try: (6.5), (6.8) (is ρ chosen after λ, B and x?); Lemma 6.2 (the rectangle under the chord, the moved columns); Lemma 6.4 (the distances; the simultaneous fit of both collars; the count for a window with two cuts and its loss at the lateral ends; the corners, where the length left out depends on ν₁, ν₂); case (T), above all (T1) for a class whose direction meets that of the rim, (T2), and (6.11) with cases 1 and 2; (6.9) with its constants 4 and ¾.
6. **Section 3.3 (Lemma 3.9, Propositions 3.10, 3.11).** Sections 5 to 9 rest on it. Lemma 3.9 was false as printed in both earlier versions, for want of one word: does every use meet the condition that is now asked for? Another point was wrong in a still earlier version: at a small turn ω_n the errors must not be multiplied by 1/ω_n. Here 1/ω_n enters once.
7. **Section 5 (Theorem 5.1).** Used for the count of Section 8 and again in 9.10. One theorem for two rows; the count by deep triangles (5.3), Lemma 5.4. Places to try: Lemma 5.6 at the ends of the windows, with the bare cells beside them; 5.5 (a), (b) and (c) (nothing counted twice or left out, also at the ends); Lemma 5.4 near the end radii.
8. **Theorem D2 (Theorem U) and Corollary D3′.** The base of every "one lattice" statement; by contradiction, no computation. Step 5 held a false sentence in both earlier versions. It is now a statement on integrals: is that enough for (a) and (c) there? D3′ carries one lattice along a chain of disks, and its ϑ depends on their number: is the chain fixed first wherever it is used (Lemma 2.3, (6.1), 6.7, 9.8 (e), 9.9)?
9. **Section 2 (Proposition 2.1, Lemma 2.3).** New proofs by D2, D3′ and D5. Lemma 2.3 (with its numbers σ(ρ) in (i)) now serves the small boxes of 9.5 too.
10. **The gain (Lemma S2, Lemmas X2 to X4).** Theorem G and Lemma X4 contradict each other only because c_\* > C0. The gain (c_\* − C0)² is at least .00045 per unit of length, and all that is needed is that it is positive. Places to try: the short proof of c_\* ≥ b; in Lemma X3 the cut between a rim structure and the lattice, and the strips at the ends of a block.
11. **Certificate A.1.** The floor b = .2044 rests on it, and with b Sections 6 to 9. Two programs by two authors, and a third as a check; interval arithmetic in double precision, not exact arithmetic. In program I the search over the positions adds in plain doubles: 18 roundings of at most 2⁻⁵³ stand against charges of 18.01·2⁻⁵³, and 1.08·2⁻⁵³ are in reserve (3.2.3, *Rounding*). This is thin, and it is counted on the order of the sums in the code. In program II the sums over the waves are plain doubles, whose errors are charged (3.2.4, *Rounding*): term by term the charges are at least 2.4, 4.3 and 5.1 times the errors (values, first and second derivatives). Program II is named here in a version with five places of its code repaired (Appendix A.1).
12. **Lemma 4.11 and the small certificate (A.4, A.6).** Exact, several programs. Lemma 4.1 had a false line in its first wording, repaired.
13. **Section 1, Lemma 1.30, short of room:** the count of strips closes with one strip to spare (N ≤ 17; a contradiction is needed for N ≤ 18). Lemmas 1.7 to 1.9 and 1.17 carry the most weight there.

**Rests on compactness or another limit argument, so gives no number:**

- Section 1: n₀ in Proposition 1.3, and with it n₁ in Theorem 1.1.
- Sections 4 and 5: the lengths S(ε, τ) of the slides in Lemma 4.3; in 5.2 the walls W(τ), which nearly attain an infimum, with T(τ), S(τ) and N(τ), and the intervals and windows chosen by Vitali's theorem.
- Section 6: ϑ and N₀ in (6.1); r and R₁ in Lemma 6.2; R₂ and L₀ in 6.4 and 6.5; r and ϑ in Proposition 6.3; ρ₀ in 6.7.
- Section 9: the set P^0 of Lemma X2, which nearly attains the infimum c_\*, with T_S and 𝒩, and so T₂ and N₁ in Lemma X3 and δ₁ in Lemma X4; R₂ in Lemma A; N₀ in Lemma S1; x_B in Proposition B; x₀ in Theorem G, with N₁ and ρ₀ in its proof. Of c_\* itself only .2044 ≤ c_\* ≤ .31699 is proved here.
- Appendix D: e₀ in Lemma 3 of D2, η in Theorem U, ϑ in Theorem D2 and in Corollary D3′.

So neither D₀ nor n₂ is explicit, and nothing follows for any given n.

**What was not re-derived for this text:** the insides of the computer programs beyond the reductions printed here; the textbook theorems.
