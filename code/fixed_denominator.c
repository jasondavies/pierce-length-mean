/* Fixed denominator a: Pierce expansions of b/a, b = 1..a-1 (Pratt chain m_1 = b, m_{i+1} = a mod m_i,
   digits q_i = floor(a/m_i), stop at m = 0).
   Reports:
   (1) digit occurrence occ(r) = #{b : r is a Pierce digit of b/a}, as r*occ(r)/a, to compare with
       r/(r+1) (Proposition 10 of the paper) and with the O(log r) bound of Mangerel, arXiv:2412.17199, App. A;
   (2) termination length L(b) = number of digits; hitting depth h(b) = number of steps to reach 1 from b
       (undefined if chain hits 0 first); histograms, mean L, and #{b : L <= c sqrt(ln a)},
       #{b : h <= c sqrt(ln a)} for c = 1, sqrt2.
   Usage: ./fixed_denominator a     Build: gcc -O2 -o fixed_denominator fixed_denominator.c -lm */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdint.h>

enum { HIST_BINS = 200 };

/* The last bucket accounts explicitly for every value >= HIST_BINS. Negative values are
   rejected here; callers count them separately (e.g. chains that never reach 1). */
static void histogram_add(long hist[HIST_BINS + 1], long value) {
    if (value < 0) return;
    hist[value < HIST_BINS ? value : HIST_BINS]++;
}

static void histogram_print(const char *label, const long hist[HIST_BINS + 1]) {
    printf("  hist %s:", label);
    for (int i = 0; i < HIST_BINS; i++)
        if (hist[i]) printf(" %d:%ld", i, hist[i]);
    if (hist[HIST_BINS]) printf(" >=%d:%ld", HIST_BINS, hist[HIST_BINS]);
}

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "Usage: %s a (integer a >= 2)\n", argv[0]);
        return EXIT_FAILURE;
    }
    char *end;
    errno = 0;
    long a = strtol(argv[1], &end, 10);
    /* strtol alone would accept leading whitespace and a '+' sign; require plain digits. */
    if (!isdigit((unsigned char)argv[1][0]) || errno != 0 || end == argv[1] || *end != '\0' || a < 2) {
        fprintf(stderr, "Invalid denominator: expected an integer a >= 2.\n");
        return EXIT_FAILURE;
    }
    if (a > LONG_MAX - 2 || (uintmax_t)a + 2 > SIZE_MAX / sizeof(long)) {
        fprintf(stderr, "Denominator is too large for the digit-count array.\n");
        return EXIT_FAILURE;
    }
    long *occ = calloc((size_t)a + 2, sizeof(*occ));
    if (occ == NULL) {
        fprintf(stderr, "Cannot allocate digit counts for a=%ld.\n", a);
        return EXIT_FAILURE;
    }
    long histL[HIST_BINS + 1] = {0}, histH[HIST_BINS + 1] = {0}, nohit = 0;
    double sumL = 0;
    for (long b = 1; b < a; b++) {
        long m = b, L = 0, h = -1, s = 0;
        while (m > 0) {
            long q = a / m;  /* 1 <= m < a, so q <= a fits in occ[0..a+1] */
            occ[q]++;
            L++;
            if (m == 1 && h < 0) h = s;
            long r = a % m;
            m = r; s++;
        }
        sumL += L; histogram_add(histL, L);
        if (h >= 0) histogram_add(histH, h); else nohit++;
    }
    double l = log((double)a), sq = sqrt(l);
    printf("a=%ld ln a=%.3f sqrt(ln a)=%.3f mean L=%.4f (ln a=%.3f, sqrt(2 ln a)=%.3f)\n", a, l, sq, sumL / (a - 1), l, sqrt(2 * l));
    for (int k = 0; k < 2; k++) {
        double c = k ? sqrt(2.0) : 1.0, lim = c * sq;
        long cl = 0, ch = 0;
        for (int i = 0; i < HIST_BINS; i++) { if (i <= lim) { cl += histL[i]; ch += histH[i]; } }
        printf("  c=%.3f: #{L<=c sqrt ln a}/a=%.5f  #{h<=c sqrt ln a}/a=%.5f\n", c, (double)cl / a, (double)ch / a);
    }
    histogram_print("L", histL); printf("\n");
    histogram_print("h", histH); printf(" nohit:%ld\n", nohit);
    printf("  digit occurrence r*occ(r)/a  [Mangerel: << log r; real model r/(r+1)]:\n   ");
    long rs[] = {2, 3, 5, 10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000};
    for (int i = 0; i < 14; i++) { long r = rs[i]; if (r >= a) break; printf(" r=%ld:%.3f(logr=%.2f)", r, (double)r * occ[r] / a, log((double)r)); }
    printf("\n");
    /* max over r in the blocks [R,2R), R = 2, 8, 32, ... (every other dyadic block) of
       r*occ(r)/a (pointwise in r) and block averages */
    printf("  blocks [R,2R), R=2*4^k: max r*occ/a, mean r*occ/a:\n   ");
    for (long R = 2; R < a; R *= 4) { double mx = 0, mean = 0; long cnt = 0;
        for (long r = R; r < 2 * R && r < a; r++) { double v = (double)r * occ[r] / a; if (v > mx) mx = v; mean += v; cnt++; }
        printf(" R=%ld:%.3f/%.3f", R, mx, mean / cnt); }
    printf("\n");
    free(occ);
    return EXIT_SUCCESS;
}
