# Cyclic orbit blocks, unequal characters, and an exact remainder certificate

Research audit, 26 November 2026. All statements in Sections 1--7 are linear algebra. The numerical character census in Section 9 is checked independently of the producer's dynamic program. No uncomputed block rank is assumed.

## 1. Setup

Let K be a field whose characteristic does not divide N and which contains a primitive N-th root of unity zeta. Let n=uN, and choose coordinates e_(a,j) on V=K^n, with a in Z/N and 1<=j<=u. Let g act diagonally by

g e_(a,j)=zeta^a e_(a,j).

For 1<=k<=n, put E=Lambda^k V and D=k(n-k)+1. For every character chi in Z/N, let E_chi be the span of the exterior coordinate monomials whose coordinate weights sum to chi modulo N. Then

E=direct sum_chi E_chi.

Write M_chi=dim E_chi and M=binom(n,k).

Choose m k-planes U_1,...,U_m and consider all mN indexed points g^r U_i, for 0<=r<N. The orbit construction is allowed to be special; full rank must be verified. If some points coincide or a projected block loses rank, the formulas below still hold, but a full orbit-column independence claim is then unavailable.

## 2. Exact Fourier block decomposition

Choose any D-column basis T_i of the affine tangent T(U_i)=Lambda^(k-1)U_i wedge V. By equivariance, g^r T_i is a basis of the tangent at g^r U_i.

For a column v of T_i, apply the discrete Fourier transformation in the orbit index:

(1/N) sum_(r=0)^(N-1) zeta^(-chi*r) g^r v = pi_chi(v),

where pi_chi is the projection E -> E_chi. The Fourier matrix is invertible. Consequently, applying it independently to every seed tangent column transforms the complete orbit tangent matrix, up to row and column permutations, into the block diagonal matrix with blocks

B_chi=[pi_chi(T_1) ... pi_chi(T_m)].

Each B_chi has M_chi rows and mD columns, and

rank(orbit tangent matrix)=sum_chi rank(B_chi).

The projected columns are not asserted to be tangent spaces of a new Grassmannian. They are simply the Fourier transforms of honest tangent columns. Their independence is a finite matrix claim to be checked, not a genericity hypothesis.

In particular, the mN orbit tangents are independent if and only if every B_chi has full column rank mD. This requires mD<=min_chi M_chi.

No assumption gcd(k,N)=1 is used in this decomposition.

## 3. Character multiplicities with repeated weights

The direct combinatorial formula is

M_chi = coefficient of t^k x^chi in product_(a=0)^(N-1)(1+t*x^a)^u,

where exponents of x are read modulo N.

There is also an exact formula involving Ramanujan sums:

M_chi = (1/N) sum_(L divides gcd(N,k))
          (-1)^(k+k/L) binom(n/L,k/L) c_L(chi),

where

c_L(chi)=sum_(d divides gcd(L,chi)) d*mu(L/d)

and mu is the Moebius function.

Proof. If g^r has order L, each L-th root appears as its eigenvalue n/L times. Hence

det(1+t*g^r)=(1-(-t)^L)^(n/L).

The coefficient of t^k is zero unless L divides k, and otherwise equals

(-1)^(k+k/L) binom(n/L,k/L).

The character multiplicity is the Fourier average of these exterior-power traces. Grouping r by its order L gives the Ramanujan sum. The resulting formula is an identity of integers; it may be derived over C and then used to count the same monomial rows over a finite field.

If gcd(k,N)=1, only L=1 contributes, so every M_chi=M/N. If gcd(k,N)>1, the nonidentity exterior traces need not vanish and the character sizes are unequal. This is not an obstruction to block diagonalization.

The parity sign matters. For example, with n=N=4 and k=2 the sizes are (1,2,1,2), rather than all equal. With n=8,N=4,k=4 they are (18,16,20,16).

## 4. Add an arbitrary remainder of points

Let C be the tangent matrix of t additional k-planes. Write C_chi for its rows in E_chi. Put S_chi=im B_chi, r_chi=dim S_chi, and let

q_chi:E_chi -> E_chi/S_chi

be the quotient. The full tangent rank is exactly

sum_chi r_chi + rank of the vertically stacked matrix [q_chi C_chi]_chi.

This follows by quotienting E by the orbit span direct sum_chi S_chi.

All residual blocks have the same tD column labels. They must be vertically stacked before taking rank. Adding their separate ranks would be incorrect: the additional tangent columns remain coupled across characters.

When every orbit block has full column rank mD, the residual has

R=M-mND

rows and tD columns. The original sum has expected rank min((mN+t)D,M) if and only if this single residual matrix has rank min(tD,R).

This is an exact reduction, not an assumption that the residual images of general tangent spaces automatically have maximal rank.

## 5. A concrete Schur-complement certificate

For a full-column-rank block B_chi, choose mD pivot rows I_chi and order the rows with these first. Write

B_chi=[A_chi; B0_chi],
C_chi=[C1_chi; C0_chi],

where A_chi is square and invertible. Define

X_chi=B0_chi*A_chi^(-1),
R_chi=C0_chi-X_chi*C1_chi.

Row elimination gives the exact rank formula

rank(full tangent matrix)=mND+rank(stack_chi R_chi).

A checker can verify this using:

1. Reconstructed point coordinates and reconstructed tangent columns.
2. A valid list of distinct pivot rows in each character block.
3. A deterministic invertibility certificate for A_chi.
4. The exact identity X_chi*A_chi=B0_chi.
5. The exact construction R_chi=C0_chi-X_chi*C1_chi.
6. A deterministic full-rank certificate for the stacked residual.

The identity in item 4 alone does not certify that B_chi has full column rank; invertibility in item 3 is essential.

It is often cheaper to solve the transposed system for the relatively short matrix X_chi than to form A_chi^(-1)*C1_chi. In the first arrangement the number of right-hand sides is M_chi-mD, rather than tD. This is an implementation observation, not an extra mathematical assumption.

If a block is not full column rank, the same construction can use a verified rank-r_chi basis of its columns and pivot minor, together with verification that the remaining columns lie in that span. The general rank formula of Section 4 then applies. For an underfull parent, an already dependent orbit prefix cannot yield full nominal parent independence.

## 6. How to choose the number of orbits

For a critical-order pair, a natural sufficient choice is

m=floor(min_chi M_chi / D).

Since min_chi M_chi<=M/N, this automatically satisfies

mN<=floor(M/D).

Thus it fits both critical orders. Taking a smaller m is also allowed if a near-square orbit block proves difficult.

For unequal character sizes the residual is not always smaller than ND. The universally valid estimate is

R < ND+M-N*min_chi M_chi.

More precisely, for the displayed choice of m,

R = [M-N*min_chi M_chi] + N*(min_chi M_chi mod D).

In the equal-size case it simplifies to R<ND. For example, at Gr(8,18), D=81, the minimum character size is 2424, and m=29 gives R=1476, whereas ND=1458. The reduction is still valid.

In particular, one may take N=n even when gcd(k,n)>1. Restricting to the largest divisor of n coprime to k can discard most of the useful decomposition.

## 7. Modular certification without cyclotomic integer arithmetic

For an exact characteristic-zero certificate, choose a prime p with N dividing p-1 and work over F_p. Verify that the chosen zeta has exact order N. Build the orbit points, extra points, character blocks and Schur residual over that field, and check the required ranks exactly.

Then lift each individual point-coordinate matrix to integer representatives. The integer points need not form an exact cyclic orbit over Q. Their reduction modulo p is the verified finite-field configuration, which is enough: a nonzero maximal minor modulo p is the reduction of a nonzero integer minor of a tangent matrix for those lifted points. Therefore the same rank lower bound holds over Q and C.

The Fourier and Schur operations certify the rank of the original tangent span over F_p; they do not have to be lifted to Q. No primitive root of unity in a number field is required. If a minimal tangent basis uses chart normalizations, verify the pivot minors and regard any denominators as nonzero modulo p; alternatively reconstruct a redundant polynomial tangent generating matrix. Both yield the same tangent span and the same characteristic-zero rank conclusion.

## 8. Gr(4,41)

Here M=binom(41,4)=101270 and D=149. The critical orders are 679 and 680. The stored witness uses N=41, p=83, and zeta=3, which has order 41 modulo 83. Since gcd(4,41)=1, every character block has 2470 rows.

With m=16, there are 656 orbit points and 2384 orbit columns per character. Full column rank in all 41 blocks gives orbit rank

41*2384=97744.

Each block leaves 86 quotient rows, giving a total residual height of

41*86=3526.

Twenty-three additional general points give 3427 residual columns, so the lower critical order requires column rank 3427. Twenty-four give 3576 columns, so the upper critical order requires row rank 3526.

An upper-order certificate need not automatically certify the lower order. To certify both with the same additional points, one can select an invertible 3526-column residual minor containing every one of the 3427 columns belonging to the first 23 points, and 99 columns from the last point. Invertibility of that minor simultaneously proves both desired ranks. Alternatively check the two residual ranks separately.

## 9. Independent character census of the present remainder

ramanujan_counts.py implements the trace/Ramanujan formula independently of the producer's dynamic program. It matches all character multiplicities in the 205 recorded critical orders and also passes 614 small tests, including actions with repeated coordinate weights and N strictly dividing n.

For full order N=n, the exact largest character block has 33566 rows, at Gr(6,33). The largest residual has 8008 rows, and the largest residual column count is 8036. The two critical Gr(8,18) records are the only entries in this census with residual height at least nD.

These are verified matrix dimensions. They are not certificates that the chosen orbit blocks or residual matrices have the required ranks. Storage, arithmetic cost, and possible special-orbit rank failures still need to be addressed by the actual computations.

## 10. Simple imbalance formulas for exterior degrees four and five

For full group order N=n, the smallest character multiplicity has a particularly
simple description in these degrees. Write Delta=M-n*min_chi M_chi.

For k=4 and n>=4:

- If n is odd, Delta=0.
- If n is even, Delta=binom(n/2,2).

Indeed the order-two term in the character formula is
(-1)^chi binom(n/2,2). If 4 divides n, the order-four contribution is
-(n/4)c_4(chi), with c_4 equal to 2,0,-2,0 on the four residue classes.
The minimum occurs at an odd character and is
(M-binom(n/2,2))/n. At n=4 this minimum may also occur at an even character,
which does not change the formula.

Consequently, with m=floor(min_chi M_chi/D), the residual always satisfies

R < nD+binom(n/2,2)

for even n, and R<nD for odd n. Unequal characters do not enlarge this
remainder beyond quadratic order in n.

For k=5:

- If 5 does not divide n, Delta=0.
- If 5 divides n, Delta=n/5.

Here the only nonidentity trace term is +(n/5)c_5(chi), where c_5 is 4
when 5 divides chi and -1 otherwise. Therefore R<nD+n/5 when 5 divides n,
and R<nD otherwise. For example, Gr(5,45) has block row counts 27150 or
27151. Taking m=135 gives 27135 columns per block and leaves exactly 684
coupled residual rows. These numerical sizes do not assert the required ranks.
