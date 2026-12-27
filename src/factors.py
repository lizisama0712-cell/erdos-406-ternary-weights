"""为独立的五位分块程序生成可重建的整数常量。无第三方依赖。"""
import os
from pathlib import Path
import sys

B, Q, P, N = 5, 243, 200, 85
MOD = Q**N
CENTERS = (0, 2, 8, -1, -3)


def generate(k, s, dest):
    # 1-s*3^k 是三进整数的单位，k=0,s=0 对应原权重。
    d = 1-s*3**k
    u = pow(d, -1, MOD)
    h = pow(-2, u, MOD)
    if pow(h, d, MOD) != MOD-2:
        raise ArithmeticError("incorrect unit")
    rows = [pow(-2, a, MOD) for a in CENTERS]
    for i in range(P+2):
        y = pow(h, 3**i, MOD)
        rows.extend([y, pow(y, -1, MOD)])
    # 每个块都直接按整数同余生成，与六位程序中的升幂递推无关。
    for j in range(1, N):
        y = pow(h, Q**j // 3, MOD)
        if (y-1) % Q**j != 0:
            raise ArithmeticError("block factor")
        for x in (y, pow(y, -1, MOD)):
            v = 1
            for _ in range(Q//2):
                v = (v*x) % MOD
                rows.append(v)
    with dest.open("wb") as f:
        for row in rows:
            data = bytearray(N)
            for j in range(N):
                row, data[j] = divmod(row, Q)
            if row:
                raise OverflowError
            f.write(data)
        f.flush()
        os.fsync(f.fileno())


if __name__ == "__main__":
    generate(int(sys.argv[1]), int(sys.argv[2]), Path(sys.argv[3]))
