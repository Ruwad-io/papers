// Independent test of (C2) and (C3): long orbits in double precision, with true tangent vectors. It proves nothing.
// It can refute the programs c2.rs and blocks.rs; it cannot replace them.
//
// The orbit is cut into blocks as in the article. A block starts at a healthy point of Z with |D| >= 2.54e-4 and ends when the
// orbit is outside Z, in the cone, with the growth and the domination required by (C3), or at a stop |D| < 2.54e-4. Then the
// trip outside Z is followed until the next arrival in Z.
//
// USAGE.  check_orbits table.bin seed millions_of_points
// OUTPUT. For each seed: points outside the covering and blocks that do not end in 60 steps (both must be 0); then the extreme
//         values, to be compared with the bounds of blocks_1.txt (growth 1.25, 5 and 2.46, domination 8.7) and of c2.txt
//         (stretch 1.89, slope, sum of the inverses, curvature). The last number is the least |D| outside Z at the points with
//         |x|<=.12 and |slope|<=1/4. It can be below the bound .031 of (C2), because sigma is not required to be in [.27,.46].
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;

// one cell of the table: z=1 in the zone Z; cone of slopes [lo,hi]; bound kap for the curvature; stretch r
struct Cell {
    int z;
    double lo, hi, kap, r;
};

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: check_orbits table.bin seed millions\n");
        return 2;
    }
    FILE *f = fopen(argv[1], "rb");
    int h[7];
    double angle;
    if (!f || fread(h, 4, 7, f) != 7 || fread(&angle, 8, 1, f) != 1) return 1;
    double side = ldexp(1., -h[0]);
    int nx = h[2], ny = h[3], x0 = h[4], y0 = h[5], n = h[6];
    vector<int> number((size_t)nx * ny, -1);
    vector<Cell> cells(n);
    for (int q = 0; q < n; q++) {
        int a[3];
        double d[4];
        if (fread(a, 4, 3, f) != 3 || fread(d, 8, 4, f) != 4) return 1;
        number[(size_t)a[1] * nx + a[0]] = q;
        cells[q] = {a[2], d[0], d[1], d[2], d[3]};
    }
    // the cell that contains (x,y), or null
    auto cell = [&](double x, double y) -> const Cell * {
        int i = (int)floor(x / side) - x0, j = (int)floor(y / side) - y0;
        if (i < 0 || j < 0 || i >= nx || j >= ny) return 0;
        int q = number[(size_t)j * nx + i];
        return q < 0 ? 0 : &cells[q];
    };

    srand48(atoi(argv[2]));
    size_t N = (size_t)(atof(argv[3]) * 1e6);
    const int M = 120;
    vector<double> X(N + M), Y(N + M), m(N + M), K(N + M);
    double x = .1 * drand48(), y = .1 * drand48(), p = .1, k = 0;
    // one step of the map for the point, the slope p and the curvature k; orientation: u'>0
    auto step = [&](double &x, double &y, double &p, double &k) {
        double d = p - 2.8 * x, g = sqrt((d * d + .09) / (1 + p * p));
        double u = 1 / sqrt(1 + p * p);
        double s = d > 0 ? 1 : -1;
        k = s * (-.3 * k + .84 * u * u * u) / (g * g * g);
        double xn = 1 - 1.4 * x * x + y;
        y = .3 * x;
        x = xn;
        p = .3 / d;
    };
    for (int i = 0; i < 5000; i++) step(x, y, p, k);
    for (size_t i = 0; i < N + M; i++) {
        X[i] = x;
        Y[i] = y;
        m[i] = p;
        K[i] = k;
        step(x, y, p, k);
    }
    // stretch of the tangent vector at step i
    auto g = [&](size_t i) {
        double d = m[i] - 2.8 * X[i];
        return sqrt((d * d + .09) / (1 + m[i] * m[i]));
    };
    // sigma(E(F q_j)): the vertical direction at the first time >= j+1+8 outside Z, pulled back
    auto sE = [&](size_t j) {
        size_t n = j + 9;
        while (cell(X[n], Y[n]) && cell(X[n], Y[n])->z) n++;
        double s = 0;
        for (size_t i = n; i-- > j + 1;) s = 1 / (.3 * s + 2.8 * X[i]);
        return s;
    };

    size_t outside = 0, blocks = 0, arrivals = 0, too_long = 0, not_in_cone = 0, trips = 0;
    int max_step = 0;
    double exit_growth = 1e9, exit_growth5 = 1e9, arrival_growth = 1e9, domination = 0, stretch = 1e9, slope = 0;
    double arrival_curvature = 0, exit_curvature = 0, sum_inverses = 0, trip_curvature = 0, D_outside = 1e9;
    for (size_t i = 0; i < N; i++) {
        const Cell *q = cell(X[i], Y[i]);
        if (!q) {
            outside++;
            continue;
        }
        if (!q->z && fabs(X[i]) <= .12 && fabs(m[i]) <= .25)
            D_outside = min(D_outside, fabs((m[i] - .3 * sE(i)) / 2.8 - X[i]));
        if (!(q->z && fabs(m[i]) <= .25 && fabs(K[i]) <= .25)) continue;
        double D = (m[i] - .3 * sE(i)) / 2.8 - X[i];
        if (fabs(D) < 2.54e-4) continue;
        blocks++;
        double L = 1, longest = 1, c0 = 1 / sqrt(1 + m[i] * m[i]);
        bool finished = false;
        size_t j = i;
        double required = fabs(D) <= 1e-3 ? 5 : 1.25;
        for (int s = 1; s <= 60; s++) {
            L *= g(j);
            j++;
            const Cell *r = cell(X[j], Y[j]);
            if (!r) {
                outside++;
                break;
            }
            if (fabs(X[j]) <= .12 && fabs(m[j]) <= .25) {
                double e = sE(j), d = (m[j] - .3 * e) / 2.8 - X[j];
                if (fabs(d) < 7e-4 && e >= .27 && e <= .46) {
                    arrivals++;
                    // growth of the abscissa
                    arrival_growth = min(arrival_growth, L / sqrt(1 + m[j] * m[j]) / c0);
                    arrival_curvature = max(arrival_curvature, fabs(K[j]));
                    if (fabs(d) < 2.54e-4) {
                        finished = true;
                        max_step = max(max_step, s);
                        break;
                    }
                }
            }
            if (!r->z && m[j] >= r->lo && m[j] <= r->hi && L >= required && longest <= 8.7 * L && fabs(K[j]) <= r->kap) {
                finished = true;
                max_step = max(max_step, s);
                double &least = fabs(D) <= 1e-3 ? exit_growth5 : exit_growth;
                least = min(least, L);
                domination = max(domination, longest / L);
                exit_curvature = max(exit_curvature, fabs(K[j]));
                // the trip until the next arrival in Z
                double T = 1, tm = 1, inv = 0;
                size_t l = j;
                bool ok = true;
                while (l < N + M - 2) {
                    const Cell *w = cell(X[l], Y[l]);
                    if (!w) {
                        outside++;
                        ok = false;
                        break;
                    }
                    if (w->z) break;
                    if (m[l] < w->lo || m[l] > w->hi) not_in_cone++;
                    trip_curvature = max(trip_curvature, fabs(K[l]));
                    tm = max(tm, T);
                    T *= g(l);
                    inv += 1 / T;
                    l++;
                }
                if (ok && l < N + M - 2) {
                    trips++;
                    stretch = min(stretch, T / tm);
                    slope = max(slope, fabs(m[l]));
                    sum_inverses = max(sum_inverses, inv);
                }
                break;
            }
            longest = max(longest, L);
        }
        if (!finished) too_long++;
    }
    printf("seed %s: %zu points, outside the covering %zu, blocks %zu, not finished after 60 steps %zu, arrivals at "
           "|D|<7e-4 %zu\n",
           argv[2], N, outside, blocks, too_long, arrivals);
    printf("  largest step %d, exit: growth >= %.4f (>= %.4f if |D|<=1e-3), domination <= %.3f; arrivals: growth of the "
           "abscissa >= %.4f, curvature <= %.4f\n",
           max_step, exit_growth, exit_growth5, domination, arrival_growth, arrival_curvature);
    printf("  trips %zu, not in the cone %zu, stretch >= %.4f, slope <= %.4f, sum of the inverses <= %.3f, curvature <= "
           "%.2f\n",
           trips, not_in_cone, stretch, slope, sum_inverses, trip_curvature);
    printf("  outside Z, |x|<=.12, |slope|<=1/4, any sigma: |D| >= %.4f\n", D_outside);
    printf("contradictions %zu\n", outside + too_long + not_in_cone);
}
