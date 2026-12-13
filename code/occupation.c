/* Exact occupation counts for bands of the reduced odd numerator.
 * Usage: occupation MAX_K [--mod-three]
 * At most 29; exponent 29 uses about 2 GiB.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(int argc, char **argv) {
    if (argc != 2 && argc != 3) return 2;
    int marked = argc == 3;
    if (marked && strcmp(argv[2], "--mod-three")) return 2;
    unsigned cap = (unsigned)strtoul(argv[1], NULL, 10);
    if (cap < 2 || cap > 29) return 2;
    puts(marked ? "k,distance,shell,visits,mean_visits,divisible_visits,mean_divisible_visits"
                : "k,distance,shell,visits,mean_visits");
    for (unsigned k = 2; k <= cap; k++) {
        uint32_t n = UINT32_C(1) << k;
        uint32_t *weight = malloc(((size_t)n+1)*sizeof(*weight));
        if (!weight) return 1;
        uint64_t counts[32] = {0};
        uint64_t divisible[32] = {0};
        for (uint32_t m = 1; m <= n; m++) weight[m] = 1;
        for (uint32_t m = n; m; m--) {
            uint32_t r = n % m;
            uint32_t mu = m >> __builtin_ctz(m);
            if (r) weight[r] += weight[m];
            if (mu > 1) counts[31-__builtin_clz(mu)] += weight[m];
            if (mu % 3 == 0) divisible[31-__builtin_clz(mu)] += weight[m];
        }
        for (unsigned d = 1; d < k; d++) {
            unsigned j = k-d;
            printf("%u,%u,%u,%llu,%.12f", k, d, j,
                   (unsigned long long)counts[j], (double)counts[j]/n);
            if (marked) printf(",%llu,%.12f", (unsigned long long)divisible[j],
                               (double)divisible[j]/n);
            putchar('\n');
        }
        free(weight);
    }
    return 0;
}
