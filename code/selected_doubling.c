/* Exact doubled-denominator checks at explicitly selected denominators.
 * Usage: selected_doubling N [N ...], with 2 <= N <= 200000000.
 * Stores only one length array. Since denominator % b < b, each pass
 * computes all entries before they are used, including on the reused array.
 * Every positive cap is covered: cap one is zero and caps above the maximum
 * length have the same difference as the uncapped sums.
 */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    int counterexample = 0;
    puts("n,gap,normalized_gap,maximum_capped_gap_after_one,cap_at_maximum,max_length");
    for (int i = 1; i < argc; i++) {
        char *end;
        errno = 0;
        unsigned long long parsed = strtoull(argv[i], &end, 10);
        if (errno || !*argv[i] || *end || parsed < 2 || parsed > 200000000)
            return 2;
        uint32_t n = (uint32_t)parsed;
        uint16_t *length = calloc((size_t)n+1, sizeof(*length));
        if (!length) return 1;
        int64_t histogram[1024] = {0}, sum = 0;
        unsigned maximum = 0;
        for (unsigned pass = 0; pass < 2; pass++) {
            uint32_t denominator = (pass+1)*n;
            int sign = pass ? 1 : -1;
            for (uint32_t b = 1; b <= n; b++) {
                unsigned ell = 1+length[denominator % b];
                if (ell >= 1024) { free(length); return 4; }
                length[b] = (uint16_t)ell;
                histogram[ell] += sign;
                sum += (int64_t)sign*ell;
                if (ell > maximum) maximum = ell;
            }
        }
        free(length);
        int64_t cumulative = 0, capped = 0, best = INT64_MIN;
        unsigned where = 0, last_cap = maximum > 2 ? maximum : 2;
        for (unsigned t = 1; t <= last_cap; t++) {
            cumulative += histogram[t-1];
            capped -= cumulative;
            if (t >= 2 && capped > best) { best = capped; where = t; }
        }
        if (capped != sum) return 5;
        if (best > 0) counterexample = 1;
        printf("%u,%" PRId64 ",%.12f,%" PRId64 ",%u,%u\n",
               n, sum, (double)sum/n, best, where, maximum);
        fflush(stdout);
    }
    return counterexample ? 3 : 0;
}
