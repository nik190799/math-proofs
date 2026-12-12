# Lower-bound example for h(4) >= 10: A = positive integers congruent to 2 or 3 mod 11.
# Checks on [0, LIMIT]: sums of at most 4 elements cover every n >= 2, sums of at most 3 do not,
# sums of exactly 9 miss the class 6 mod 11, sums of exactly 10 cover every n >= 20.
LIMIT = 6000
A = [n for n in range(1, LIMIT + 1) if n % 11 in (2, 3)]
exact = [{0}]
for j in range(1, 11):
    prev = exact[-1]
    exact.append({x + a for x in prev for a in A if x + a <= LIMIT})
upto = lambda r: set().union(*exact[1:r + 1])
assert all(n in upto(4) for n in range(2, LIMIT + 1))
assert any(n not in upto(3) for n in range(LIMIT - 11, LIMIT + 1))
assert all(n not in exact[9] for n in range(LIMIT + 1) if n % 11 == 6)
assert all(n in exact[10] for n in range(20, LIMIT + 1))
print("order 4, exact order 10: verified up to", LIMIT)
