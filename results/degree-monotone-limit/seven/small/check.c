// Exhaustive degree-monotone path saturation check through order 9.
#include <stdio.h>
#include <stdlib.h>

#ifndef PATH_ORDER
#define PATH_ORDER 7
#endif
#if PATH_ORDER != 7 && PATH_ORDER != 8
#error "PATH_ORDER must be 7 or 8"
#endif

typedef unsigned long long Count;
static Count choose[37][37];
static int n, degree[9], adj[9];
static Count leaves, labeled, path_free, saturated, labeled_sat;

static void require(int ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "verification failed: %s\n", reason);
        exit(1);
    }
}

static int extend(int last, int used, int length, const int up[]) {
    if (length == PATH_ORDER) return 1;
    int next = up[last] & ~used;
    while (next) {
        int v = __builtin_ctz((unsigned)next);
        if (extend(v, used | (1 << v), length + 1, up)) return 1;
        next &= next - 1;
    }
    return 0;
}

static int has_path(void) {
    int d[9], up[9] = {0};
    for (int i = 0; i < n; ++i) d[i] = __builtin_popcount((unsigned)adj[i]);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (d[i] <= d[j]) up[i] |= adj[i] & (1 << j);
    for (int i = 0; i < n; ++i)
        if (extend(i, 1 << i, 1, up)) return 1;
    return 0;
}

static int passes_insertions(void) {
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            if (adj[i] & (1 << j)) continue;
            adj[i] |= 1 << j;
            adj[j] |= 1 << i;
            int ok = has_path();
            adj[i] ^= 1 << j;
            adj[j] ^= 1 << i;
            if (!ok) return 0;
        }
    return 1;
}

static void visit(Count weight) {
    ++leaves;
    labeled += weight;
    if (has_path()) return;
    ++path_free;
    if (!passes_insertions()) return;
    if (!saturated) {
        printf("witness n=%d:", n);
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if (adj[i] & (1 << j)) printf(" %d%d", i, j);
        printf("\n");
    }
    ++saturated;
    labeled_sat += weight;
}

static void rows(int i, Count weight);

// While filling row i, j is the first vertex in the next untouched class.
static void classes(int i, int j, int need, Count weight) {
    if (need < 0 || need > n - j) return;
    if (j == n) {
        rows(i + 1, weight);
        return;
    }
    int end = j + 1;
    while (end < n && degree[end] == degree[j] && adj[end] == adj[j]) ++end;
    for (int k = 0; k <= end - j && k <= need; ++k) {
        int bits = ((1 << k) - 1) << j;
        adj[i] |= bits;
        for (int v = j; v < j + k; ++v) adj[v] |= 1 << i;
        classes(i, end, need - k, weight * choose[end - j][k]);
        for (int v = j; v < j + k; ++v) adj[v] ^= 1 << i;
        adj[i] ^= bits;
    }
}

static void rows(int i, Count weight) {
    if (i == n) {
        visit(weight);
        return;
    }
    for (int j = i; j < n; ++j) {
        int need = degree[j] - __builtin_popcount((unsigned)adj[j]);
        if (need < 0 || need >= n - i) return;
    }
    classes(i, i + 1, degree[i] - __builtin_popcount((unsigned)adj[i]), weight);
}

// Assign nonincreasing degrees with the specified remaining sum.
static void sequences(int i, int cap, int sum) {
    if (sum > (n - i) * cap) return;
    if (i == n) {
        Count weight = 1;
        for (int j = 0; j < n; ) {
            int end = j + 1;
            while (end < n && degree[end] == degree[j]) ++end;
            weight *= choose[n - j][end - j];
            j = end;
        }
        rows(0, weight);
        return;
    }
    for (int d = 0; d <= cap && d <= sum; ++d) {
        degree[i] = d;
        sequences(i + 1, d, sum - d);
    }
}

int main(void) {
    for (int i = 0; i <= 36; ++i) {
        choose[i][0] = choose[i][i] = 1;
        for (int j = 1; j < i; ++j)
            choose[i][j] = choose[i - 1][j - 1] + choose[i - 1][j];
    }
    printf("n e leaves labeled free%d saturated labeled_sat\n", PATH_ORDER);
    for (n = PATH_ORDER; n <= 9; ++n) {
        const int bound = PATH_ORDER == 8 ? 19 : (n == 7 ? 12 : 15);
        for (int e = 0; e <= bound; ++e) {
            leaves = labeled = path_free = saturated = labeled_sat = 0;
            sequences(0, n - 1, 2 * e);
            printf("%d %d %llu %llu %llu %llu %llu\n",
                   n, e, leaves, labeled, path_free, saturated, labeled_sat);
            require(labeled == choose[n * (n - 1) / 2][e], "labeled count");
            require((saturated != 0) == (e == bound), "proposed minimum");
        }
    }
    puts("OK");
    return 0;
}
