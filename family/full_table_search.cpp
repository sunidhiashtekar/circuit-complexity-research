// Offline free-complement search on complete truth tables of up to six essential inputs.
// Input per line: label, input count, gate budget, target truth-table word.
// Status 0 means exhaustive rejection, 1 means reachable, 2 means the state cap was hit.
// --witness reads explicit monotone boundary columns and returns a construction when found.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Wires = std::vector<Word>;

struct StateLimit {};

// The seven-input partial-table search uses two machine words per truth table.
// Existing callers keep their 64-bit representation and state limit.
template<typename Table>
class TableSearch {
    using Word = Table;
    using Wires = std::vector<Word>;
    struct State {
        Wires wires;
        int remaining;
        bool operator==(const State& other) const {
            return remaining == other.remaining && wires == other.wires;
        }
    };
    struct HashState {
        std::size_t operator()(const State& state) const {
            std::size_t hash = 17 + state.remaining;
            for (Word wire : state.wires) {
                std::size_t part = static_cast<std::size_t>(wire);
                if constexpr (sizeof(Word) > sizeof(std::size_t))
                    part ^= static_cast<std::size_t>(wire >> (8 * sizeof(std::size_t)));
                hash ^= part + 0x9e3779b97f4a7c15ULL + (hash << 6) + (hash >> 2);
            }
            return hash;
        }
    };
public:
    TableSearch(Word target, Word mask, bool monotone, bool record_witness = false,
                std::size_t limit = 750000)
        : target_(target & mask), mask_(mask), monotone_(monotone),
          record_witness_(record_witness), limit_(limit) {}
    std::vector<std::tuple<int, Word, Word, Word>> path;
    std::size_t visits = 0, cache_hits = 0, collisions = 0;
    std::size_t rejected() const { return dead_.size(); }

    bool reachable(Wires wires, int remaining) {
        ++visits;
        if (dead_.size() > limit_) throw StateLimit{};
        std::sort(wires.begin(), wires.end());
        State state{wires, remaining};
        if (dead_.count(state)) {
            ++cache_hits;
            return false;
        }
        if (monotone_ ? !separates_ordered(wires) : !distinguishable(wires, 0, mask_)) {
            ++collisions;
            return false;
        }
        const Word wanted = normalize(target_);
        if (std::find(wires.begin(), wires.end(), wanted) != wires.end()) return true;
        const int count = static_cast<int>(wires.size());
        const int extra = remaining + 1 - count;
        if (remaining > 0 && extra >= 0) {
            for (int i = 0; i < count; ++i) {
                for (int j = 0; j < i; ++j) {
                    const Word a = wires[i], b = wires[j];
                    Wires rest;
                    for (int k = 0; k < count; ++k)
                        if (k != i && k != j) rest.push_back(wires[k]);
                    const Word outputs[] = {a & b, a | b, a & ~b, b & ~a};
                    for (int op = 0; op < (monotone_ ? 2 : 4); ++op) {
                        Word value = outputs[op];
                        const Word out = normalize(value);
                        if (remaining == 1) {
                            if (out == wanted) {
                                if (record_witness_) path.emplace_back(op, a, b, out);
                                return true;
                            }
                            continue;
                        }
                        if (record_witness_ && std::find(wires.begin(), wires.end(), out) != wires.end())
                            continue;
                        Wires next = rest;
                        next.push_back(out);
                        auto finish = [&]() {
                            if (!reachable(next, remaining - 1)) return false;
                            if (record_witness_) path.emplace_back(op, a, b, out);
                            return true;
                        };
                        if (finish()) return true;
                        if (extra >= 1) {
                            next.push_back(a);
                            if (finish()) return true;
                            next.back() = b;
                            if (finish()) return true;
                            if (extra >= 2) {
                                next.push_back(a);
                                if (finish()) return true;
                            }
                        }
                    }
                }
            }
        }
        dead_.insert(std::move(state));
        return false;
    }

private:
    Word target_, mask_;
    bool monotone_, record_witness_;
    std::size_t limit_;
    std::unordered_set<State, HashState> dead_;

    Word normalize(Word wire) const {
        wire &= mask_;
        return !monotone_ && (wire & (mask_ & -mask_)) ? mask_ ^ wire : wire;
    }

    bool separates_ordered(const Wires& wires) const {
        for (Word positives = target_; positives; positives &= positives - 1) {
            Word point = positives & -positives;
            Word possible = mask_ & ~target_;
            for (Word wire : wires)
                if (point & wire) possible &= wire;
            if (possible) return false;
        }
        return true;
    }

    // At a leaf, every row gives exactly the same values on all live wires.
    // A class containing both target values cannot lead to a correct circuit.
    bool distinguishable(const Wires& wires, std::size_t i, Word rows) const {
        if (!(target_ & rows) || !(~target_ & rows)) return true;
        if (i == wires.size()) return false;
        return distinguishable(wires, i + 1, rows & wires[i]) &&
               distinguishable(wires, i + 1, rows & ~wires[i]);
    }
};

using Search = TableSearch<Word>;

// Seven essential inputs fit when their minimal true and maximal false rows fit in one word.
// Emit operand and output columns in topological order. The caller verifies all 128 rows.
static int find_witnesses() {
    int label, count, budget, rows;
    Word target;
    while (std::cin >> label >> count >> budget >> rows >> target) {
        if (count < 1 || count > 7 || budget < 1 || budget > 15 || rows < 2 || rows > 64)
            return 2;
        const Word mask = rows == 64 ? ~Word(0) : (Word(1) << rows) - 1;
        if (!target || target == mask || (target & ~mask)) return 2;
        Wires roots(count);
        for (Word& wire : roots)
            if (!(std::cin >> wire) || (wire & ~mask)) return 2;
        Search search(target, mask, true, true);
        int status;
        try {
            status = search.reachable(roots, budget);
        } catch (const StateLimit&) {
            status = 2;
        }
        std::cout << label << " " << status << " " << search.rejected();
        for (auto it = search.path.rbegin(); it != search.path.rend(); ++it) {
            auto [op, a, b, z] = *it;
            std::cout << " " << op << " " << a << " " << b << " " << z;
        }
        std::cout << std::endl;
    }
    return std::cin.eof() ? 0 : 2;
}

// Each record supplies positive and negative row masks as decimal high/low halves.
// The masks can leave rows unspecified. Only pins forced by an adjacent conflicting
// pair must be present at the root. Enumerate all subsets of the other pins.
static int partial_tables(std::size_t state_limit) {
    using Wide = unsigned __int128;
    int label, pins, budget;
    Word positive_hi, positive_lo, negative_hi, negative_lo;
    while (std::cin >> label >> pins >> budget >> positive_hi >> positive_lo >> negative_hi >> negative_lo) {
        if (pins < 1 || pins > 7 || budget < 0 || budget > 15) return 2;
        const int rows = 1 << pins;
        const Wide positive = (Wide(positive_hi) << 64) | positive_lo;
        const Wide negative = (Wide(negative_hi) << 64) | negative_lo;
        const Wide sample = positive | negative;
        if (!positive || !negative || (positive & negative) || (rows < 128 && sample >> rows))
            return 2;
        const Wide anchor = sample & -sample;
        std::vector<Wide> columns(pins);
        unsigned must_read = 0;
        for (int j = 0; j < pins; ++j) {
            for (int x = 0; x < rows; ++x) {
                if ((x >> j) & 1) columns[j] |= (Wide(1) << x) & sample;
                if (((positive >> x) & (negative >> (x ^ (1 << j))) & 1) != 0)
                    must_read |= 1u << j;
            }
            if (columns[j] & anchor) columns[j] ^= sample;
        }
        TableSearch<Wide> search(positive, sample, false, true, state_limit);
        int status = 0;
        try {
            for (unsigned used = 1; used < (1u << pins); ++used) {
                if ((used & must_read) != must_read || __builtin_popcount(used) > budget + 1) continue;
                std::vector<Wide> roots;
                for (int j = 0; j < pins; ++j)
                    if ((used >> j) & 1) roots.push_back(columns[j]);
                if (search.reachable(roots,budget)) { status = 1; break; }
            }
        } catch (const StateLimit&) { status = 2; }
        std::cout << label << " status=" << status << " states=" << search.rejected()
                  << " visits=" << search.visits << std::endl;
    }
    return std::cin.eof() ? 0 : 2;
}

int main(int argc, char** argv) {
    if (argc == 3 && std::string(argv[1]) == "--partial") return partial_tables(std::stoull(argv[2]));
    if (argc == 2 && std::string(argv[1]) == "--witness") return find_witnesses();
    const bool monotone = argc == 2 && std::string(argv[1]) == "--monotone";
    if (argc != 1 && !monotone) return 2;
    int label, inputs, budget;
    Word target;
    while (std::cin >> label >> inputs >> budget >> target) {
        if (inputs < 1 || inputs > 6 || budget < 0 || budget > 15) return 2;
        const int rows = 1 << inputs;
        const Word mask = rows == 64 ? ~Word(0) : (Word(1) << rows) - 1;
        if (target & ~mask) return 2;
        Wires roots(inputs);
        for (int i = 0; i < inputs; ++i) {
            bool depends = false;
            for (int x = 0; x < rows; ++x) {
                if ((x >> i) & 1) roots[i] |= Word(1) << x;
                if (((target >> x) ^ (target >> (x ^ (1 << i)))) & 1) depends = true;
            }
            if (!depends) return 2;  // The initial live set contains only essential inputs.
        }
        Word sample = mask;
        if (monotone) {
            // Keep minimal true and maximal false points. Every missing ordered
            // separation makes every monotone continuation impossible.
            for (int x = 0; x < rows; ++x) {
                const bool value = (target >> x) & 1;
                for (int i = 0; i < inputs; ++i) {
                    int y = x ^ (1 << i);
                    if ((x < y) && value && !((target >> y) & 1)) return 2;
                    if ((value ? y < x : x < y) && bool((target >> y) & 1) == value)
                        sample &= ~(Word(1) << x);
                }
            }
            for (Word& wire : roots) wire &= sample;
        }
        Search search(target, sample, monotone);
        int status;
        try {
            status = search.reachable(roots, budget) ? 1 : 0;
        } catch (const StateLimit&) {
            status = 2;
        }
        std::cout << label << " status=" << status << " states=" << search.rejected()
                  << " hits=" << search.cache_hits << " collisions=" << search.collisions
                  << " visits=" << search.visits << std::endl;
    }
    return 0;
}
