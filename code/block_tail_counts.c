/* Exact full-grid entrance histograms for every remaining dyadic level.
 * The graph sweep uses 5*2^k bytes (40 MiB at the default k=23;
 * 10 GiB at the optional maximum k=31). --direct uses constant memory
 * and independently follows each input's literal remainder trajectory.
 */
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static unsigned exponent(const char *text) {
    char *end;
    errno = 0;
    unsigned long value = strtoul(text, &end, 10);
    if (errno || !*text || *end || value < 2 || value > 31) {
        fprintf(stderr, "exponents must be integers in 2..31\n");
        exit(2);
    }
    return (unsigned)value;
}

static void emit(unsigned k, unsigned level, const uint64_t histogram[256]) {
    unsigned last = 255;
    while (last && !histogram[last]) --last;
    for (unsigned j = 1; j <= last; ++j)
        printf("%u,%u,%u,%" PRIu64 "\n", k, level, j, histogram[j]);
}

static void sweep(unsigned k) {
    uint32_t n = UINT32_C(1) << k;
    uint8_t *block = calloc(n, sizeof(*block));
    uint32_t *sources = malloc((size_t)n * sizeof(*sources));
    uint64_t visits[32][256] = {{0}};
    if (!block || !sources) {
        fprintf(stderr, "allocation failed at exponent %u\n", k);
        free(block);
        free(sources);
        exit(2);
    }
    for (uint32_t m = 1; m < n; ++m) {
        uint32_t q = n / m, r = n % m;
        sources[m] = 1;
        if (r) {
            unsigned j = 1 + ((q & 1) ? block[r] : 0);
            if (j > 255) {
                fprintf(stderr, "block-length storage bound exceeded\n");
                exit(2);
            }
            block[m] = (uint8_t)j;
        }
    }
    for (uint32_t m = n - 1; m; --m) {
        uint32_t r = n % m;
        if (r) {
            unsigned level = k - (unsigned)__builtin_ctz(m);
            visits[level][block[m]] += sources[m];
            sources[r] += sources[m];
        }
    }
    for (unsigned level = 2; level <= k; ++level) {
        uint64_t histogram[256] = {0};
        for (unsigned j = 1; j < 255; ++j) {
            if (visits[level][j] < visits[level][j + 1]) {
                fprintf(stderr, "inconsistent visit tails\n");
                exit(2);
            }
            histogram[j] = visits[level][j] - visits[level][j + 1];
        }
        histogram[255] = visits[level][255];
        emit(k, level, histogram);
    }
    free(block);
    free(sources);
}

static void direct(unsigned k, unsigned level) {
    uint32_t n = UINT32_C(1) << k;
    uint64_t histogram[256] = {0};
    for (uint32_t b = 1; b <= n; ++b) {
        uint32_t m = b;
        unsigned length = 0;
        while (m) {
            unsigned current = k - (unsigned)__builtin_ctz(m);
            if (current < level) break;
            uint32_t r = n % m;
            if (r && current == level) ++length;
            m = r;
        }
        if (length > 255) {
            fprintf(stderr, "block-length storage bound exceeded\n");
            exit(2);
        }
        if (length) ++histogram[length];
    }
    emit(k, level, histogram);
}

int main(int argc, char **argv) {
    printf("original_exponent,level,block_length,inputs\n");
    if (argc == 4 && !strcmp(argv[1], "--direct")) {
        unsigned k = exponent(argv[2]), level = exponent(argv[3]);
        if (level > k) return 2;
        direct(k, level);
    } else if (argc == 1 || (argc == 3 && !strcmp(argv[1], "--max"))) {
        unsigned top = argc == 1 ? 23 : exponent(argv[2]);
        for (unsigned k = 2; k <= top; ++k) sweep(k);
    } else {
        fprintf(stderr, "usage: %s [--max k | --direct k level]\n", argv[0]);
        return 2;
    }
    return ferror(stdout) ? 2 : 0;
}
