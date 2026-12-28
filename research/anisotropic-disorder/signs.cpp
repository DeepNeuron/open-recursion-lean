// Enumerate all bond signs up to vertex switching. Input rows contain
// n, an integer profile ID and positive upper-triangular magnitudes.
#include <algorithm>
#include <iostream>
#include <vector>

int main() {
    int n, family;
    while (std::cin >> n >> family) {
        if (n < 3 || n > 8) return 1;
        int size = 1 << (n-1);
        std::vector<int> value(size);
        std::vector<std::vector<int>> columns;
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
            int w;
            if (!(std::cin >> w) || w < 1 || w > 1000000) return 2;
            std::vector<int> col(size);
            for (int x=0; x<size; ++x) {
                int v = (((x >> i) ^ (x >> j)) & 1) ? -w : w;
                value[x] += v;
                col[x] = 2*v;
            }
            if (i) columns.push_back(col);
        }
        int best = 1000000000, winner = -1, ties = 0;
        int count = 1 << columns.size();
        for (int k=0; k<count; ++k) {
            int code = k ^ (k >> 1);
            if (k) {
                int j = __builtin_ctz(k);
                int dir = code & (1 << j) ? -1 : 1;
                for (int x=0; x<size; ++x) value[x] += dir*columns[j][x];
            }
            int width = *std::max_element(value.begin(),value.end())
                      - *std::min_element(value.begin(),value.end());
            if (width < best) {
                best = width;
                winner = code;
                ties = 0;
            }
            if (width == best) ++ties;
        }
        std::cout << n << ' ' << family << ' ' << count << ' ' << best
                  << ' ' << winner << ' ' << ties << '\n';
    }
    return std::cin.eof() ? 0 : 3;
}
