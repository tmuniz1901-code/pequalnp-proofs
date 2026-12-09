/* NS2-SCAN graph census: connected triangle-free graphs of max degree <= 4, n <= 14, and the
   non-3-colourable ones among them. Exact isomorphism classes by a canonical form (colour
   refinement + individualisation, maximal adjacency code over all leaves of the search tree).
   Built with Lean's bundled clang (no libc headers on this machine, so prototypes are declared).

   Every connected graph G on k+1 vertices has a non-cut vertex v; G - v is connected, so
   extending every connected graph on k vertices by one new vertex (adjacent to a nonempty
   independent set of vertices of degree <= 3, at most 4 of them) yields every connected
   triangle-free max-degree-4 graph on k+1 vertices.

   modes:
     ext <n> <in> <out> <filter L|R|C|T> <shard> <nshards>   extend the n-vertex parents
         L: all children                                   (level L_{n+1})
         R: children with min degree >= 2, at most 4 vertices of degree 2, 3-colourable
         C: children with min degree >= 3 that are NOT 3-colourable (parents from R)
         T: all children (parents non-3-colourable, so children are too)
         N: children that are NOT 3-colourable (any degrees; used for the cross-check)
         Q: children with at most 4 vertices of degree <= 1 (the only parents an R child can have)
         D: R-children of the parents, not stored, each extended at once by C (parents from Q)
     merge <out> <in>...                                    union up to isomorphism (codes)
     dump <n> <in>                                          print "n u-v ..." and check
*/
typedef unsigned long long u64;
typedef unsigned short u16;
int printf(const char *, ...);
void *fopen(const char *, const char *);
int fclose(void *);
u64 fread(void *, u64, u64, void *);
u64 fwrite(const void *, u64, u64, void *);
void *malloc(u64);
void *calloc(u64, u64);
void free(void *);
int atoi(const char *);
int fflush(void *);
int strcmp(const char *, const char *);

#define MAXN 16
typedef struct { u64 hi, lo; } code_t;

static int popc(unsigned x) { return __builtin_popcount(x); }

/* ---------- canonical form ---------- */
static int gn;
static const u16 *gadj;
static code_t best;
static int have_best;

static int refine(int n, const u16 *adj, int *c) {
    int k = 0;
    for (int v = 0; v < n; v++) if (c[v] + 1 > k) k = c[v] + 1;
    for (;;) {
        int cnt[MAXN][MAXN];
        for (int v = 0; v < n; v++) {
            for (int j = 0; j < k; j++) cnt[v][j] = 0;
            unsigned a = adj[v];
            while (a) { int w = __builtin_ctz(a); a &= a - 1; cnt[v][c[w]]++; }
        }
        int ord[MAXN];
        for (int i = 0; i < n; i++) {
            int v = i, j = i;
            while (j > 0) {
                int u = ord[j - 1];
                int cmp = c[u] - c[v];
                for (int t = 0; !cmp && t < k; t++) cmp = cnt[u][t] - cnt[v][t];
                if (cmp <= 0) break;
                ord[j] = u; j--;
            }
            ord[j] = v;
        }
        int nc[MAXN], nk = 0;
        nc[ord[0]] = 0;
        for (int i = 1; i < n; i++) {
            int u = ord[i - 1], v = ord[i];
            int cmp = c[u] - c[v];
            for (int t = 0; !cmp && t < k; t++) cmp = cnt[u][t] - cnt[v][t];
            if (cmp) nk++;
            nc[v] = nk;
        }
        nk++;
        for (int v = 0; v < n; v++) c[v] = nc[v];
        if (nk == k) return k;
        k = nk;
    }
}

static code_t leaf_code(int n, const u16 *adj, const int *c) {
    int inv[MAXN];
    for (int v = 0; v < n; v++) inv[c[v]] = v;
    code_t r = {0, 0};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            u64 b = (adj[inv[i]] >> inv[j]) & 1;
            r.hi = (r.hi << 1) | (r.lo >> 63);
            r.lo = (r.lo << 1) | b;
        }
    return r;
}

static int code_cmp(code_t a, code_t b) {
    if (a.hi != b.hi) return a.hi < b.hi ? -1 : 1;
    if (a.lo != b.lo) return a.lo < b.lo ? -1 : 1;
    return 0;
}

static void search(int n, const u16 *adj, int *c) {
    int k = refine(n, adj, c);
    if (k == n) {
        code_t r = leaf_code(n, adj, c);
        if (!have_best || code_cmp(r, best) > 0) { best = r; have_best = 1; }
        return;
    }
    int sz[MAXN] = {0};
    for (int v = 0; v < n; v++) sz[c[v]]++;
    int col = 0;
    while (sz[col] < 2) col++;
    for (int v = 0; v < n; v++) {
        if (c[v] != col) continue;
        int c2[MAXN];
        for (int u = 0; u < n; u++) c2[u] = 2 * c[u] + 1;
        c2[v] = 2 * c[v];
        int used[2 * MAXN + 2] = {0};
        for (int u = 0; u < n; u++) used[c2[u]] = 1;
        int rk[2 * MAXN + 2], r = 0;
        for (int t = 0; t < 2 * n + 2; t++) { rk[t] = r; r += used[t]; }
        for (int u = 0; u < n; u++) c2[u] = rk[c2[u]];
        search(n, adj, c2);
    }
}

static code_t canon(int n, const u16 *adj) {
    int c[MAXN];
    for (int v = 0; v < n; v++) c[v] = 0;
    have_best = 0;
    search(n, adj, c);
    return best;
}

static void decode(int n, code_t r, u16 *adj) {
    int total = n * (n - 1) / 2, t = 0;
    for (int v = 0; v < n; v++) adj[v] = 0;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++, t++) {
            int pos = total - 1 - t;
            u64 b = pos >= 64 ? (r.hi >> (pos - 64)) & 1 : (r.lo >> pos) & 1;
            if (b) { adj[i] |= 1u << j; adj[j] |= 1u << i; }
        }
}

/* ---------- hash set of codes ---------- */
typedef struct { code_t *t; u64 cap, cnt; } set_t;
static const u64 EMPTY = ~0ULL;
static void set_init(set_t *s, u64 cap) {
    s->cap = cap; s->cnt = 0;
    s->t = malloc(cap * sizeof(code_t));
    for (u64 i = 0; i < cap; i++) s->t[i].hi = EMPTY;
}
static u64 hsh(code_t c) {
    u64 h = c.hi * 0x9E3779B97F4A7C15ULL ^ (c.lo + 0x632BE59BD9B4E019ULL + (c.hi << 7));
    h ^= h >> 29; h *= 0xBF58476D1CE4E5B9ULL; h ^= h >> 32;
    return h;
}
static int set_add(set_t *s, code_t c);
static void set_grow(set_t *s) {
    set_t n2; set_init(&n2, s->cap * 2);
    for (u64 i = 0; i < s->cap; i++) if (s->t[i].hi != EMPTY) set_add(&n2, s->t[i]);
    free(s->t); *s = n2;
}
static int set_add(set_t *s, code_t c) {
    if (2 * (s->cnt + 1) > s->cap) set_grow(s);
    u64 i = hsh(c) & (s->cap - 1);
    while (s->t[i].hi != EMPTY) {
        if (s->t[i].hi == c.hi && s->t[i].lo == c.lo) return 0;
        i = (i + 1) & (s->cap - 1);
    }
    s->t[i] = c; s->cnt++;
    return 1;
}
static void set_write(set_t *s, const char *fn) {
    void *f = fopen(fn, "wb");
    for (u64 i = 0; i < s->cap; i++) if (s->t[i].hi != EMPTY) fwrite(&s->t[i], sizeof(code_t), 1, f);
    fclose(f);
}

static code_t *read_codes(const char *fn, u64 *cnt) {
    void *f = fopen(fn, "rb");
    if (!f) { *cnt = 0; return 0; }
    u64 cap = 1024, m = 0;
    code_t *a = malloc(cap * sizeof(code_t));
    for (;;) {
        if (m == cap) {
            code_t *b = malloc(2 * cap * sizeof(code_t));
            for (u64 i = 0; i < m; i++) b[i] = a[i];
            free(a); a = b; cap *= 2;
        }
        if (fread(&a[m], sizeof(code_t), 1, f) != 1) break;
        m++;
    }
    fclose(f);
    *cnt = m;
    return a;
}

/* ---------- graph tests ---------- */
static int col3(int n, const u16 *adj) {
    /* backtracking 3-colouring, BFS order from vertex 0 within each component */
    int ord[MAXN], m = 0; unsigned seen = 0;
    for (int s = 0; s < n; s++) {
        if (seen >> s & 1) continue;
        seen |= 1u << s; ord[m++] = s;
        for (int h = m - 1; h < m; h++) {
            unsigned a = adj[ord[h]] & ~seen;
            while (a) { int w = __builtin_ctz(a); a &= a - 1; seen |= 1u << w; ord[m++] = w; }
        }
    }
    unsigned cm[3] = {0, 0, 0};
    int colr[MAXN], i = 0;
    for (int v = 0; v < n; v++) colr[v] = -1;
    while (i >= 0) {
        if (i == n) return 1;
        int v = ord[i];
        if (colr[v] >= 0) cm[colr[v]] &= ~(1u << v);
        int c = colr[v] + 1;
        while (c < 3 && (adj[v] & cm[c])) c++;
        if (c < 3) { colr[v] = c; cm[c] |= 1u << v; i++; }
        else { colr[v] = -1; i--; }
    }
    return 0;
}

static int connected(int n, const u16 *adj) {
    unsigned seen = 1, fr = 1;
    while (fr) {
        unsigned nf = 0, a = fr;
        while (a) { int w = __builtin_ctz(a); a &= a - 1; nf |= adj[w]; }
        fr = nf & ~seen; seen |= nf;
    }
    return seen == ((1u << n) - 1);
}

/* ---------- extension ---------- */
static set_t outset;
static char filt;
static u64 tested, kept, mid;
static void rec(int n, const u16 *adj, unsigned cand, unsigned N, int sz, int first);
/* C-children: the new vertex must be adjacent to every vertex of degree <= 2 (else min degree < 3),
   so start from that set and add further vertices of degree <= 3 */
static void cstart(int n, const u16 *adj) {
    unsigned cand = 0, low = 0;
    for (int v = 0; v < n; v++) { int d = popc(adj[v]); if (d <= 3) cand |= 1u << v; if (d <= 2) low |= 1u << v; }
    if (popc(low) > 4 || (low & ~cand)) return;
    for (int v = 0; v < n; v++) if ((low >> v & 1) && (adj[v] & low)) return;
    rec(n, adj, cand & ~low, low, popc(low), 0);
}

static void child(int n, const u16 *adj, unsigned N) {
    u16 g[MAXN];
    for (int v = 0; v < n; v++) g[v] = adj[v] | (((N >> v) & 1) << n);
    g[n] = N;
    int m = n + 1;
    tested++;
    if (filt == 'N' && col3(m, g)) return;
    if (filt == 'Q') {
        int low = 0;
        for (int v = 0; v < m; v++) if (popc(g[v]) <= 1) low++;
        if (low > 4) return;
    }
    if (filt == 'D') {
        /* two levels at once, nothing stored in between: the child must pass R, then every
           C-child of it (min degree >= 3, not 3-colourable) is canonicalised and kept */
        int mind = 99, d2 = 0;
        for (int v = 0; v < m; v++) { int d = popc(g[v]); if (d < mind) mind = d; if (d == 2) d2++; }
        if (mind < 2 || d2 > 4) return;
        if (!col3(m, g)) return;
        mid++;
        filt = 'C';
        cstart(m, g);
        filt = 'D';
        return;
    }
    if (filt == 'R' || filt == 'C') {
        int mind = 99, d2 = 0;
        for (int v = 0; v < m; v++) { int d = popc(g[v]); if (d < mind) mind = d; if (d == 2) d2++; }
        if (filt == 'R') {
            if (mind < 2 || d2 > 4) return;
            if (!col3(m, g)) return;
        } else {
            if (mind < 3) return;
            if (col3(m, g)) return;
        }
    }
    kept++;
    set_add(&outset, canon(m, g));
}

static void rec(int n, const u16 *adj, unsigned cand, unsigned N, int sz, int first) {
    if (sz > 0) {
        if (filt != 'C' || sz >= 3) child(n, adj, N);
    }
    if (sz == 4) return;
    for (int v = first; v < n; v++) {
        if (!((cand >> v) & 1)) continue;
        if (adj[v] & N) continue;
        rec(n, adj, cand, N | (1u << v), sz + 1, v + 1);
    }
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    if (!strcmp(argv[1], "ext")) {
        int n = atoi(argv[2]);
        filt = argv[5][0];
        int shard = atoi(argv[6]), ns = atoi(argv[7]);
        u64 cnt;
        code_t *P;
        code_t one = {0, 0};
        void *fin = 0;
        if (!strcmp(argv[3], "-")) { P = &one; cnt = 1; } else { fin = fopen(argv[3], "rb"); P = &one; cnt = 0; }
        set_init(&outset, 1 << 16);
        /* stream the parents: only this shard's codes are decoded, nothing else is kept */
        for (u64 i = 0;; i++) {
            code_t cur;
            if (fin) { if (fread(&cur, sizeof(code_t), 1, fin) != 1) break; cnt++; }
            else { if (i > 0) break; cur = one; }
            if (i % ns != (u64)shard) continue;
            u16 adj[MAXN];
            decode(n, cur, adj);
            unsigned cand = 0;
            for (int v = 0; v < n; v++) if (popc(adj[v]) <= 3) cand |= 1u << v;
            if (filt == 'C') {
                /* every vertex of degree <= 2 must gain the new neighbour */
                unsigned low = 0;
                for (int v = 0; v < n; v++) if (popc(adj[v]) <= 2) low |= 1u << v;
                if (popc(low) > 4) continue;
                if (low & ~cand) continue;
            }
            if (filt == 'R' || filt == 'D') {
                unsigned low = 0;
                for (int v = 0; v < n; v++) if (popc(adj[v]) <= 1) low |= 1u << v;
                if (popc(low) > 4) continue;
            }
            if (filt == 'C') cstart(n, adj); else rec(n, adj, cand, 0, 0, 0);
        }
        if (fin) fclose(fin);
        set_write(&outset, argv[4]);
        printf("ext n=%d filter=%c shard=%d/%d parents=%llu tested=%llu mid=%llu kept=%llu classes=%llu\n",
               n, filt, shard, ns, cnt, tested, mid, kept, outset.cnt);
        return 0;
    }
    if (!strcmp(argv[1], "merge")) {
        set_init(&outset, 1 << 16);
        u64 tot = 0;
        for (int a = 3; a < argc; a++) {
            u64 cnt; code_t *P = read_codes(argv[a], &cnt);
            for (u64 i = 0; i < cnt; i++) set_add(&outset, P[i]);
            tot += cnt;
            if (P) free(P);
        }
        set_write(&outset, argv[2]);
        printf("merge in=%llu classes=%llu\n", tot, outset.cnt);
        return 0;
    }
    if (!strcmp(argv[1], "dump")) {
        int n = atoi(argv[2]);
        u64 cnt; code_t *P = read_codes(argv[3], &cnt);
        for (u64 i = 0; i < cnt; i++) {
            u16 adj[MAXN];
            decode(n, P[i], adj);
            int maxd = 0, tf = 1;
            for (int v = 0; v < n; v++) {
                if (popc(adj[v]) > maxd) maxd = popc(adj[v]);
                for (int w = v + 1; w < n; w++) if ((adj[v] >> w & 1) && (adj[v] & adj[w])) tf = 0;
            }
            code_t c2 = canon(n, adj);
            printf("%d", n);
            for (int v = 0; v < n; v++) for (int w = v + 1; w < n; w++) if (adj[v] >> w & 1) printf(" %d-%d", v, w);
            printf(" # maxdeg=%d tf=%d conn=%d col3=%d canon_ok=%d\n", maxd, tf, connected(n, adj), col3(n, adj),
                   code_cmp(c2, P[i]) == 0);
        }
        return 0;
    }
    return 1;
}
