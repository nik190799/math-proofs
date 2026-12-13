# Lower-bound examples.
#   h(4) >= 10: A = positive integers congruent to 2 or 3 mod 11.
#   h(5) >= 15: A = positive integers congruent to 2 or 5 mod 16.
#   h(6) >= 20: A = positive integers congruent to 3 or 5 mod 21.
#   h(7) >= 25, h(8) >= 32, h(9) >= 39: classes {7,8} mod 26, {9,10} mod 33, {11,12} mod 40.
#   h(10) >= 46, h(11) >= 55: classes {10,11} mod 47, {12,13} mod 56.
# For each: sums of at most r elements cover every large n, sums of at most r - 1 do not,
# sums of exactly k - 1 elements miss a whole residue class, sums of exactly k cover every large n.
LIMIT = 6000

def check(mod, classes, r, k, bad):
    A = [n for n in range(1, LIMIT + 1) if n % mod in classes]
    exact = [{0}]
    for j in range(1, k + 1):
        prev = exact[-1]
        exact.append({x + a for x in prev for a in A if x + a <= LIMIT})
    upto = lambda t: set().union(*exact[1:t + 1])
    start = k * max(classes)
    assert all(n in upto(r) for n in range(start, LIMIT + 1))
    assert any(n not in upto(r - 1) for n in range(LIMIT - mod, LIMIT + 1))
    assert all(n not in exact[k - 1] for n in range(LIMIT + 1) if n % mod == bad)
    assert all(n in exact[k] for n in range(start, LIMIT + 1))
    print(f"mod {mod}, classes {sorted(classes)}: order {r}, exact order {k}: verified up to {LIMIT}")

check(11, {2, 3}, 4, 10, 6)
check(16, {2, 5}, 5, 15, 9)
check(21, {3, 5}, 6, 20, 13)
check(26, {7, 8}, 7, 25, 11)
check(33, {9, 10}, 8, 32, 14)
check(40, {11, 12}, 9, 39, 17)
check(47, {10, 11}, 10, 46, 26)
check(56, {12, 13}, 11, 55, 31)
