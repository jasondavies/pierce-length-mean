/* Exhaustive checks of the stronger capped-mean doubling conjecture.
 * Usage: capped_doubling MAX_N
 * Every numerator and every relevant cap are checked exactly.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    unsigned cap = (unsigned)strtoul(argv[1], NULL, 10);
    if (!cap || cap > 1000000) return 2;
    unsigned *a = calloc((size_t)cap + 1, sizeof(*a));
    unsigned *b = calloc((size_t)cap + 1, sizeof(*b));
    int64_t *c = calloc((size_t)cap + 1, sizeof(*c));
    if (!a || !b || !c) {free(a); free(b); free(c); return 1;}
    for (unsigned n = 1; n <= cap; n++) {
        memset(c, 0, ((size_t)n + 1) * sizeof(*c));
        unsigned hi = 0;
        for (unsigned m = 1; m <= n; m++) {
            a[m] = 1 + a[n % m];
            b[m] = 1 + b[(2*n) % m];
            c[a[m]]--;
            c[b[m]]++;
            if (a[m] > hi) hi = a[m];
            if (b[m] > hi) hi = b[m];
        }
        int64_t cumulative = 0, difference = 0;
        for (unsigned j = 1; j <= hi; j++) {
            difference -= cumulative;
            cumulative += c[j];
            if (difference > 0) {
                printf("Counterexample n=%u cap=%u difference=%lld\n",
                       n, j, (long long)difference);
                free(a); free(b); free(c); return 3;
            }
        }
    }
    printf("Exact capped-mean check passed for every 1<=n<=%u and every cap.\n", cap);
    free(a); free(b); free(c); return 0;
}
