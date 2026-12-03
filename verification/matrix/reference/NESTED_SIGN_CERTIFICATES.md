# Nested sign-orbit certificates for Grassmannian tangent ranks

Research note, 26 November 2026. This supplement is an exact finite-rank method. It does not replace the theoretical arguments covering the infinite parameter ranges and does not claim that every prospective symmetry configuration has full rank.

## 1. Tangent generators and lifting

Let V have ordered basis e_0,...,e_(n-1), let M=binom(n,k), and let D=k(n-k)+1. In the graph chart, a point is represented by rows u_i=e_i+sum_(j>=k) X_ij e_j. Its affine tangent space in E=Lambda^k V has basis consisting of u_0 wedge ... wedge u_(k-1) and all k(n-k) products obtained by replacing one row by e_j, j>=k. Appending e_j at the end rather than in the replaced position only rescales that column by a sign. These statements follow by using the u_i and the e_j, j>=k, as a basis of V.

An explicit integer graph chart configuration with target rank modulo 3 gives a characteristic-zero witness: a nonzero minor modulo 3 is a nonzero integer minor. Openness of the nonvanishing of a polynomial minor then proves the generic lower bound; the dimension budget gives the upper bound. Terracini converts it to the secant dimension. Checking the two critical orders floor(M/D) and ceil(M/D) suffices when they are nondefective, by deleting or adjoining points.

## 2. Sign group and characters

Choose binary weights w_i in F_2^s. The elementary abelian group G_s acts by g(e_i)=(-1)^(g dot w_i)e_i. This is an integral action, valid over Q as well as F_3. Let G_j be the coordinate subgroup in the first j binary coordinates, so that restriction of characters amounts to retaining the low j bits. A row indexed by a k-subset I has weight chi(I)=XOR_(i in I) w_i.

Over a field of odd characteristic the character projection is

    P_chi= (1/|G_j|) sum_(g in G_j) (-1)^(chi dot g) g.

On exterior monomials this retains exactly those with character chi: the character sum is |G_j| if the two characters agree, and zero otherwise, by pairing g with g+h on a differing coordinate. Thus the projections sum to the identity and have pairwise zero products for distinct characters.

For a seed tangent matrix C, the matrix whose columns are gC for every g in G_j has the same span as the columns P_chi C for every chi. One direction is the displayed projection formula; the other uses gC=sum_chi (-1)^(chi dot g) P_chi C. This proves exact rank splitting, without a genericity assumption or a need for equally sized character spaces.

## 3. Quotients and nested descent

Suppose a previously constructed tangent span S is invariant under G_j. It decomposes as the direct sum of S intersect E_chi. The quotient E/S decomposes accordingly. For a new seed C, its full orbit increases the dimension of S by the sum over chi of the ranks of the projected C columns in E_chi/(S intersect E_chi). At a subcritical stage, requiring each rank increment to equal D certifies independence of all |G_j|D orbit columns modulo S. At the final trivial group, one extra seed may instead have just enough rank to fill the residual space.

On passing from G_j to G_(j-1), character blocks with labels differing by 2^(j-1) merge. Their quotient coordinates can be concatenated. The earlier span stays invariant under the subgroup, so the same rank splitting applies to the new seed. In a certificate one only needs the weights, the seed coordinates and the group order used for each seed; the earlier projected bases and the remaining quotient columns are reconstructible.

A purely matrix version of this proof applies the invertible Walsh character transform to the D columns for each group element of a seed. It sends the orbit matrix to columns supported in individual character blocks. Row permutations arrange these into a binary tree. Each node eliminates the columns allocated to that group level and passes the remaining projected seed columns to the parent; ranks add by the elementary rank formula for a matrix modulo an already independent column span. This offers a local, bottom-up certificate architecture for a future Lean checker. The supplied implementations instead retain earlier quotient bases and project later seeds through them.

## 4. Dimension budgets

Write N_(j,chi) for the raw character dimensions, c_j=min_chi N_(j,chi), and Delta_j=max N_(j,chi)-c_j. With full rank for all accepted subcritical orbits, their contribution is equal in each character block of every remaining subgroup (the larger character blocks merge in equal-sized fibers).

Without a reserve, choose the cumulative point count r_j=2^j floor(c_j/D). Since c_(j-1)>=2c_j, r_(j-1)>=r_j, and the difference is divisible by 2^(j-1). Therefore each step adds an integral number of smaller orbits. At j=0, r_0=floor(M/D). No arithmetic obstruction from unequal character sizes remains.

After level j the residual rows in each block are at most Delta_j+D-1, because the same floor(c_j/D)*D is subtracted in every block. The next blocks consequently have at most 2(Delta_j+D-1) rows. This is conditional on full rank at the earlier stages, not a proof of such rank.

In the actual producer we retain a reserve of 8 rows when choosing the number of seeds at each nontrivial group. This is also compatible with the monotonicity proof: replace floor(c_j/D) with max(0,floor((c_j-8)/D)) at j>0, using c_(j-1)-8 >=2(c_j-8). At the trivial group no reserve is needed. The residual bound increases by at most 8 per child. The program can also stop a stage early if rank checks fail, and descend to the next subgroup. Such early stops can enlarge intermediate matrices, which is why planned sizes are not a guarantee of actual running time.

The exact character dimensions can be computed without constructing tangent matrices. For g in G_j, let m_g be the number of negative signs on V. Then

    K_k(m_g;n)=sum_t (-1)^t binom(m_g,t) binom(n-m_g,k-t)
    N_(j,chi)=2^(-j) sum_g (-1)^(chi dot g) K_k(m_g;n).

The first expression is the trace of g on Lambda^k V, by counting negative factors in a monomial. The second is Fourier inversion. The census uses a fast Walsh-Hadamard transform to compute this integer formula and plans a hierarchy of small matrices.

## 5. Geometric code-distance precheck

For a nonidentity group element g, let V_+,V_- be its sign eigenspaces, of dimensions n-a,a. Since U intersect gU is g-invariant and char !=2,

    U intersect gU = (U intersect V_+) direct sum (U intersect V_-).

For a general U of dimension k its dimension is max(0,k-a)+max(0,k-(n-a)). If min(a,n-a)<=2, every U and gU intersect in dimension at least k-2 (use g or -g). If their intersection has dimension k-2, wedge a basis of the intersection with one extra vector from each plane; the resulting nonzero k-vector belongs to both affine tangents. Larger intersections also give nonzero tangent intersections. Hence a full independent orbit cannot contain such a sign element.

Conversely, when k<=n/2 and min(a,n-a)>=3, the generic intersection has dimension <=k-3. Use a basis adapted to the two planes and their common subspace. Each tangent consists of monomials with at least k-1 factors from its own plane. A monomial in both would need at least 2(k-1)-(k-3)=k+1 factors, impossible. Therefore the generic pairwise tangent spaces are disjoint. The simultaneous statement for finitely many pairs follows from the intersection of nonempty Zariski opens. This is only pairwise independence, not independence of a whole orbit.

Thus the binary linear code of sign vectors, augmented by the all-ones vector, must have minimum Hamming distance >=3 if nontrivial full orbits are to be independent. Four original plans had distance 2. They were replaced by admissible codes; the corrected plans and exact character counts are included. Every subgroup inherits the precheck. It does not by itself certify any tangent rank.

## 6. Independent finite-rank checker

The producing code computes graph-chart minors recursively and eliminates columns using decreasing pivot indices, with bitplanes for coefficients 1 and 2. The independent checker reconstructs the tangent columns by exterior multiplication of all rows and of the k possible row omissions, using combinatorial colex indices. It eliminates with increasing pivot indices. It checks chart pivots, field coefficients, group nesting, the total number of points, every subcritical orbit increment and the lower and upper critical ranks. No saved rank or pivot report from the producer is taken as input. Both implementations use two bitplanes for exact arithmetic in F_3. The checker is ordinary C++ code, not a Lean formal proof. It is a second computational implementation, not an external human audit.

A future formally verified checker can use the mathematical argument in Sections 1-3, ordinary finite field row operations, and the stored seed coordinates. No cyclotomic extensions, polynomial identity tests, floating point calculations, or external rank axioms are necessary. A full kernel-checked implementation has not been written.

## 7. Status

See the manifest and verification logs for the formats actually accepted. The original remainder lists 118 outstanding ordinary critical orders in 70 formats. Each accepted configuration checks both critical orders of its format, even if only one was outstanding. The rank statements for accepted formats stand without any of the previous induction theorems. Combining them with the earlier infinite-range proofs still requires those proofs and their outstanding mathematical review. No incomplete or failed rank run is counted as a certificate.

## 8. An affine-incidence obstruction to individual projected tangent rank

This is a second necessary precheck, independent of pairwise orbit disjointness. Let S_chi be the set of k-subsets in one character block and v_I their 0/1 incidence vectors, now viewed over the field F of the rank calculation. Put b=rank{v_I-v_I0 : I in S_chi}. Every such difference has coordinate sum zero, so b<=n-1.

The space of diagonal infinitesimal actions a=(a_0,...,a_(n-1)) whose incidence sums a dot v_I are constant c on S_chi has dimension n-b. It contains the scalar actions. At a generic graph-chart matrix X the map a modulo scalars to the infinitesimal chart deformation with entries (a_j-a_i)X_ij is injective: all entries X_ij can be taken nonzero, and the complete bipartite row-column graph is connected. The derivative of the Pluecker vector under this deformation is the diagonal Lie action on the Pluecker vector minus sum_(i<k) a_i times that vector. On S_chi it is proportional to the radial vector, with coefficient c-sum_(i<k) a_i. Subtract that radial direction. This produces n-b-1 linearly independent vectors in the kernel of the projected tangent map. The independence follows from their distinct chart-deformation components, since graph tangent columns plus the radial vector are independent.

Consequently, for a general graph-chart point,

    rank(P_chi T(U)) <= D-(n-1-b).

The same bound holds at every chart specialization, because rank cannot increase under specialization from the generic point. No probabilistic assertion is involved. A block with b<n-1 cannot supply D independent columns even if it has D or more rows.

The case Gr(6,27) with initial group 512 illustrates the issue. The stored weight assignment has a character block of affine-difference rank 25 instead of 26 over F_3. `affine_obstruction.json` records the character, its row count, and a nonconstant linear functional with constant incidence sum. This explains why the first stage cannot accept even one full orbit. The saved successful certificate descends to smaller groups, without requiring the deficient projection to be repaired. The block sizes therefore differ slightly from the prospective census.

This test is inexpensive because its input has only n columns, not D or the ambient dimension. It is another useful exact prefilter when choosing weights. It is necessary, not sufficient, for an individual projected tangent to have full rank.
