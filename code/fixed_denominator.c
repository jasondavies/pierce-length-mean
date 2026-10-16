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
int main(int argc, char **argv) {
    long a = atol(argv[1]);
    long *occ = calloc(a + 2, sizeof(long));
    long histL[200] = {0}, histH[200] = {0}, nohit = 0;
    double sumL = 0;
    for (long b = 1; b < a; b++) {
        long m = b; int L = 0, h = -1, s = 0;
        while (m > 0) {
            long q = a / m;
            occ[q < a + 1 ? q : a + 1]++;
            L++;
            if (m == 1 && h < 0) h = s;
            long r = a % m;
            m = r; s++;
        }
        sumL += L; if (L < 200) histL[L]++;
        if (h >= 0) { if (h < 200) histH[h]++; } else nohit++;
    }
    double l = log((double)a), sq = sqrt(l);
    printf("a=%ld ln a=%.3f sqrt(ln a)=%.3f mean L=%.4f (ln a=%.3f, sqrt(2 ln a)=%.3f)\n", a, l, sq, sumL / (a - 1), l, sqrt(2 * l));
    for (int k = 0; k < 2; k++) {
        double c = k ? sqrt(2.0) : 1.0, lim = c * sq;
        long cl = 0, ch = 0;
        for (int i = 0; i < 200; i++) { if (i <= lim) { cl += histL[i]; ch += histH[i]; } }
        printf("  c=%.3f: #{L<=c sqrt ln a}/a=%.5f  #{h<=c sqrt ln a}/a=%.5f\n", c, (double)cl / a, (double)ch / a);
    }
    printf("  hist L:"); for (int i = 1; i < 40 && i < 200; i++) if (histL[i]) printf(" %d:%ld", i, histL[i]); printf("\n");
    printf("  hist h:"); for (int i = 0; i < 40; i++) if (histH[i]) printf(" %d:%ld", i, histH[i]); printf(" nohit:%ld\n", nohit);
    printf("  digit occurrence r*occ(r)/a  [Mangerel: << log r; real model r/(r+1)]:\n   ");
    long rs[] = {2, 3, 5, 10, 30, 100, 300, 1000, 3000, 10000, 30000, 100000, 300000, 1000000};
    for (int i = 0; i < 14; i++) { long r = rs[i]; if (r >= a) break; printf(" r=%ld:%.3f(logr=%.2f)", r, (double)r * occ[r] / a, log((double)r)); }
    printf("\n");
    /* max over r in dyadic blocks of r*occ(r)/a (pointwise in r) and block averages */
    printf("  dyadic blocks [R,2R): max r*occ/a, mean r*occ/a:\n   ");
    for (long R = 2; R < a; R *= 4) { double mx = 0, mean = 0; long cnt = 0;
        for (long r = R; r < 2 * R && r < a; r++) { double v = (double)r * occ[r] / a; if (v > mx) mx = v; mean += v; cnt++; }
        printf(" R=%ld:%.3f/%.3f", R, mx, mean / cnt); }
    printf("\n");
    return 0;
}
