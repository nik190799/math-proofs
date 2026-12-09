# Magma V2.30-1 (online calculator), 2026-12-08:
#   IntegralQuarticPoints([3,0,-30,0,43],[7,76]);   IntegralQuarticPoints([3,0,-30,0,171],[9,132]);
# Output recorded below; this script re-checks it and maps it to block starts.
A=[(-7,-76),(-13,284),(13,-284),(1,-4),(-1,4),(3,-4),(-3,4),(7,-76)]
B=[(-9,-132),(9,-132),(17,492),(-17,-492),(1,-12),(-1,12),(5,36),(-5,-36),(-3,-12),(3,12)]
assert all(w*w==3*y**4-30*y*y+43 for y,w in A)
assert all(w*w==3*x**4-30*x*x+171 for x,w in B)
print('a in', sorted({(abs(y)-3)//2 for y,_ in A if abs(y)>=5}))   # Y = 2a+3, a >= 1
print('b in', sorted({(abs(x)-3)//2 for x,_ in B if abs(x)>=5}))   # X = 2b+3, b >= 1
