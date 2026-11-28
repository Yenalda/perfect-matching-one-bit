#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <string_view>
#include <unordered_set>
#include <vector>

using Mask = std::uint32_t;

std::vector<Mask> perfect_matchings(int side) {
    std::vector<int> permutation(side);
    std::iota(permutation.begin(), permutation.end(), 0);
    std::vector<Mask> result;
    do {
        Mask matching = 0;
        for (int row = 0; row < side; ++row) {
            matching |= Mask{1} << (side * row + permutation[row]);
        }
        result.push_back(matching);
    } while (std::next_permutation(permutation.begin(), permutation.end()));
    return result;
}

// The cofactor is determined by its inclusion-minimal true sets outside the block.
// Index the distinct projections of perfect matchings with one bit per projection.
std::size_t cofactor_count(Mask block, const std::vector<Mask>& matchings) {
    std::vector<Mask> projections;
    for (Mask matching : matchings) {
        projections.push_back(matching & ~block);
    }
    std::sort(projections.begin(), projections.end());
    projections.erase(std::unique(projections.begin(), projections.end()), projections.end());

    std::vector<Mask> proper_subsets(projections.size());
    for (std::size_t i = 0; i < projections.size(); ++i) {
        for (std::size_t j = 0; j < i; ++j) {
            if ((projections[i] & projections[j]) == projections[j]) {
                proper_subsets[i] |= Mask{1} << j;
            }
        }
    }

    std::vector<Mask> inside, outside_index;
    for (Mask matching : matchings) {
        inside.push_back(matching & block);
        auto position = std::lower_bound(projections.begin(), projections.end(), matching & ~block);
        outside_index.push_back(Mask{1} << (position - projections.begin()));
    }

    std::unordered_set<Mask> cofactors;
    Mask assignment = block;
    while (true) {
        Mask feasible = 0;
        for (std::size_t i = 0; i < matchings.size(); ++i) {
            if ((assignment & inside[i]) == inside[i]) {
                feasible |= outside_index[i];
            }
        }
        Mask minimal = 0;
        for (Mask remaining = feasible; remaining; remaining &= remaining - 1) {
            unsigned index = std::countr_zero(remaining);
            if ((proper_subsets[index] & feasible) == 0) {
                minimal |= Mask{1} << index;
            }
        }
        cofactors.insert(minimal);
        if (assignment == 0) {
            break;
        }
        assignment = (assignment - 1) & block;
    }
    return cofactors.size();
}

struct Summary {
    unsigned blocks = 0;
    std::size_t minimum = std::numeric_limits<std::size_t>::max();
    std::size_t maximum = 0;
    Mask minimum_example = 0;
};

int main(int argc, char** argv) {
    if (argc != 2 || (std::string_view(argv[1]) != "3" && std::string_view(argv[1]) != "4")) {
        std::cerr << "Usage: enumerate-cofactors 3|4\n";
        return 2;
    }
    int side = argv[1][0] - '0';
    int edge_count = side * side;
    auto matchings = perfect_matchings(side);
    Mask full = (Mask{1} << edge_count) - 1;
    std::array<Summary, 16> result{};
    for (Mask block = 1; block < full; ++block) {
        unsigned size = std::popcount(block);
        if (size < 2) {
            continue;
        }
        std::size_t count = cofactor_count(block, matchings);
        if (count < 3) {
            std::cerr << "Unexpected one-bit decomposition for block " << block << '\n';
            return 1;
        }
        Summary& row = result[size];
        ++row.blocks;
        if (count < row.minimum) {
            row.minimum = count;
            row.minimum_example = block;
        }
        row.maximum = std::max(row.maximum, count);
    }
    std::cout << "block_size\tblocks\tmin_cofactors\tmax_cofactors\tmin_example_mask\n";
    for (int size = 2; size < edge_count; ++size) {
        const Summary& row = result[size];
        std::cout << size << '\t' << row.blocks << '\t' << row.minimum << '\t' << row.maximum
                  << '\t' << row.minimum_example << '\n';
    }
}
