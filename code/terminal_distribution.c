/* Exact final-quotient exponents for odd inputs; O(2^k) time and bytes. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    unsigned cap = (unsigned)strtoul(argv[1], NULL, 10);
    if (cap < 1 || cap > 29) return 2;
    puts("k,terminal_exponent,odd_inputs,conditional_probability");
    for (unsigned k = 1; k <= cap; k++) {
        uint32_t n = UINT32_C(1) << k;
        uint8_t *terminal = malloc((size_t)n+1);
        if (!terminal) return 1;
        uint64_t counts[32] = {0};
        for (uint32_t m = 1; m < n; m++) {
            uint32_t r = n % m;
            terminal[m] = r ? terminal[r] : (uint8_t)(k-__builtin_ctz(m));
            if (m % 2) counts[terminal[m]]++;
        }
        for (unsigned j = 1; j <= k; j++)
            printf("%u,%u,%llu,%.15f\n", k, j, (unsigned long long)counts[j],
                   (double)counts[j]/(n/2));
        free(terminal);
    }
    return 0;
}
