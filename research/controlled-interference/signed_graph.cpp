// Exact branch and bound on signed quadratic forms in physical coordinates.
// No paired-site assumption. Compare 9 * D * radius^2 with 4 * edges^2.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
constexpr int n = 11;
using Row = std::array<int, n>;

struct Choice {
    Row signs;
    int mask = 0, degree = 0;
    std::array<int, 1 << (n-2)> projection{};
};

std::vector<Choice> choices[n][2];
int degree[n], values[n+1][1 << (n-1)];
Row graph[n];
std::uint64_t ties, visited;
int D;

void generate(int k, int j, Row row) {
    if (j < k) {
        for (int s = (j == 0 ? 0 : -1); s <= 1; ++s) {
            row[j] = s;
            generate(k, j+1, row);
        }
        return;
    }
    // Outside the neighborhood of 0 we may orient the first nonzero
    // entry positively by flipping the new vertex.
    auto it = std::find_if(row.begin(), row.end(), [](int s){ return s != 0; });
    if (it != row.end() && *it < 0) return;
    Choice q;
    q.signs = row;
    for (int i = 0; i < k; ++i) {
        q.degree += std::abs(row[i]);
        if (row[i]) q.mask |= 1 << i;
        for (int a = 0; a < (1 << (k-1)); ++a)
            q.projection[a] += row[i] * (1 - 2*((a >> i)&1));
    }
    choices[k][row[0]].push_back(q);
}

// Check every surviving full graph directly with no symmetry on inputs.
void replay(int edges, int radius) {
    int peak = 0;
    for (int a = 0; a < (1 << n); ++a) {
        int f = 0;
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j)
                f += graph[i][j] * (1 - 2*(((a >> i) ^ (a >> j)) & 1));
        peak = std::max(peak, std::abs(f));
    }
    assert(peak == radius);
    assert(*std::max_element(degree, degree+n) == D);
    if (9*D*peak*peak < 4*edges*edges) {
        std::cout << "improvement D E R " << D << ' ' << edges << ' ' << peak << '\n';
        for (int i = 1; i < n; ++i) {
            for (int j = 0; j < i; ++j) std::cout << graph[i][j] << ' ';
            std::cout << '\n';
        }
        std::exit(1);
    }
    ++ties;
}

void visit(int k, int edges, int radius) {
    ++visited;
    if (k == n) {
        replay(edges, radius);
        return;
    }
    int full = 0;
    for (int i = 0; i < k; ++i)
        if (degree[i] == D) full |= 1 << i;
    for (const auto &q : choices[k][k <= D]) {
        if (q.degree > D || (q.mask & full)) continue;
        // In a lexicographically least oriented lower triangle, exchanging
        // consecutive vertices in the same group cannot lower a row prefix.
        if (k > 1 && k != D+1 &&
            std::lexicographical_compare(q.signs.begin(), q.signs.begin()+k-1,
                                         graph[k-1].begin(), graph[k-1].begin()+k-1))
            continue;
        const int e = edges + q.degree, m = n-k-1;
        const int cap = std::min({n*D/2, e+m*D, e+m*(m-1)/2+(k+1)*m});
        int r = radius;
        for (int a = 0; a < (1 << (k-1)); ++a) {
            // Old last sign fixed positive. The two choices for the new
            // sign become complementary old inputs by global negation.
            int x = values[k][a], y = q.projection[a];
            r = std::max(r, std::abs(x) + std::abs(y));
            if (9*D*r*r > 4*cap*cap) break;
            values[k+1][a] = x+y;
            values[k+1][(1 << k)-1-a] = x-y;
        }
        if (9*D*r*r > 4*cap*cap) continue;
        graph[k] = q.signs;
        degree[k] = q.degree;
        for (int i = 0; i < k; ++i) degree[i] += std::abs(q.signs[i]);
        visit(k+1, e, r);
        for (int i = 0; i < k; ++i) degree[i] -= std::abs(q.signs[i]);
    }
}
} // namespace

int main() {
    for (int k = 1; k < n; ++k) generate(k, 0, {});
    std::cout << "bits D prefixes ties\n";
    for (D = 1; D < n; ++D) {
        ties = visited = 0;
        // The derivative at vertex 0 has supremum D.
        visit(1, 0, D);
        std::cout << n << ' ' << D << ' ' << visited << ' ' << ties << std::endl;
    }
}
