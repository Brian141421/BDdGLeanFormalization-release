// Independent fraction-free verification, with integer arithmetic throughout.
// x stores the row images of standard basis vectors, one n x n array per slot.
// Each p x p determinant has absolute value at most p! (p <= 6).
#include <algorithm>
#include <vector>
#include <gmpxx.h>

static int small(const int *x, int n, int p, const int *c, const int *r) {
    // Recursion on the first row, skipping zero terms.
    if (p == 1) return x[n*c[0] + r[0]];
    int s = 0, rest[6];
    for (int j = 0; j < p; ++j) {
        int a = x[n*c[0] + r[j]];
        if (a == 0) continue;
        for (int i = 0; i < p-1; ++i) rest[i] = r[i + (i >= j)];
        s += (j%2 ? -a : a) * small(x,n,p-1,c+1,rest);
    }
    return s;
}

extern "C" int check_det(int n, int p, int m, const int *x, const int *r,
                          const int *slot, const int *c, const char *decimal) {
    if (p < 2 || p > 6 || n > 32 || m < 1 || m > 512) return 0;
    std::vector<std::vector<mpz_class>> a(m, std::vector<mpz_class>(m));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < m; ++j)
            a[i][j] = small(x + n*n*slot[j], n, p, c+j*p, r+i*p);
    mpz_class prior = 1, numerator;
    int sign = 1;
    for (int k = 0; k+1 < m; ++k) {
        int i = k;
        while (i < m && a[i][k] == 0) ++i;
        if (i == m) return 0;
        if (i != k) {
            a[i].swap(a[k]);
            sign = -sign;
        }
        for (i = k+1; i < m; ++i)
            for (int j = k+1; j < m; ++j) {
                mpz_mul(numerator.get_mpz_t(), a[k][k].get_mpz_t(), a[i][j].get_mpz_t());
                mpz_submul(numerator.get_mpz_t(), a[i][k].get_mpz_t(), a[k][j].get_mpz_t());
                mpz_divexact(a[i][j].get_mpz_t(), numerator.get_mpz_t(), prior.get_mpz_t());
            }
        prior = a[k][k];
    }
    return a.back().back() != 0 && sign * a.back().back() == mpz_class(decimal, 10);
}
