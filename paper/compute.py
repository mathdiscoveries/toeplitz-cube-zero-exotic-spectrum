"""Hermetic exact computation script for toeplitz-cube-zero-exotic-spectrum.

Verifies concrete Toeplitz matrices over finite prime fields F_p and Z[i]
using exact integer/modular arithmetic (zero floating-point approximation,
zero reading of any manuscript .tex file).
"""

from ouropen_emit import Emitter


def mat_mul_mod(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Oi = out[i]
        for k in range(n):
            a = Ai[k]
            if a:
                Bk = B[k]
                for j in range(n):
                    Oi[j] = (Oi[j] + a * Bk[j]) % p
    return out


def mat_rank_mod(M: list[list[int]], p: int) -> int:
    rows = [r[:] for r in M]
    n_rows = len(rows)
    n_cols = len(rows[0]) if n_rows else 0
    rank = 0
    for col in range(n_cols):
        pivot = None
        for r in range(rank, n_rows):
            if rows[r][col] % p != 0:
                pivot = r
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col] % p, p - 2, p)
        rows[rank] = [(x * inv) % p for x in rows[rank]]
        for r in range(n_rows):
            if r != rank and rows[r][col] % p != 0:
                f = rows[r][col] % p
                rows[r] = [(rows[r][c] - f * rows[rank][c]) % p for c in range(n_cols)]
        rank += 1
    return rank


def is_zero_mat(M: list[list[int]]) -> bool:
    return all(x == 0 for row in M for x in row)


def is_toeplitz(M: list[list[int]]) -> bool:
    n = len(M)
    for i in range(1, n):
        for j in range(1, n):
            if M[i][j] != M[i - 1][j - 1]:
                return False
    return True


def alpha_beta_rank_mod(M: list[list[int]], p: int) -> int:
    n = len(M)
    alpha = [M[d][0] % p for d in range(1, n)]
    beta = [M[0][n - d] % p for d in range(1, n)]
    return mat_rank_mod([alpha, beta], p)


def theorem_r_matrix(p: int, k: int) -> list[list[int]]:
    n = p ** k
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            d = i - j
            if (d - 1) % (p - 1) == 0 and d != 2 - n:
                M[i][j] = (1 - d) % p
    return M


def comb_matrix(p: int, n: int, m: int) -> list[list[int]]:
    return [[1 if (i + n - j) % m == 0 else 0 for j in range(n)] for i in range(n)]


def main() -> None:
    e = Emitter()

    # 1. Exact Theorem R checks for (p, k) in {(5, 2), (7, 2), (11, 2)}
    r_specs = [(5, 2), (7, 2), (11, 2)]
    for p, k in r_specs:
        n = p ** k
        T = theorem_r_matrix(p, k)
        T2 = mat_mul_mod(T, T, p)
        T3 = mat_mul_mod(T2, T, p)
        r1 = mat_rank_mod(T, p)
        r2 = mat_rank_mod(T2, p)
        ab_rank = alpha_beta_rank_mod(T, p)
        nz_diags = sum(
            1 for d in range(-(n - 1), n)
            if (d - 1) % (p - 1) == 0 and d != 2 - n and (1 - d) % p != 0
        )
        minor_p_2p = (T[p][0] * T[0][n - 2 * p] - T[2 * p][0] * T[0][n - p]) % p
        e.check(f"theorem_r_p{p}_k{k}_toeplitz", is_toeplitz(T))
        e.check(f"theorem_r_p{p}_k{k}_exotic", ab_rank == 2 and not is_toeplitz(T2))
        e.check(f"theorem_r_p{p}_k{k}_cube_zero", is_zero_mat(T3) and not is_zero_mat(T2))
        e.check(f"theorem_r_p{p}_k{k}_ranks", r1 == 2 * p and r2 == p)
        e.check(f"theorem_r_p{p}_k{k}_minor", minor_p_2p == 1)
        e.emit(f"r_p{p}_n", n, note=f"Size p^2 for Theorem R at p={p}")
        e.emit(f"r_p{p}_rank1", r1, note=f"Rank of Theorem R matrix T at p={p}, k=2")
        e.emit(f"r_p{p}_rank2", r2, note=f"Rank of T^2 for Theorem R matrix at p={p}, k=2")
        e.emit(f"r_p{p}_nz_diags", nz_diags, note=f"Nonzero diagonals in Theorem R matrix at p={p}, k=2")

    # 2. Failure of Theorem R construction at p = 3, k = 2 (n = 9)
    T3_9 = theorem_r_matrix(3, 2)
    T3_9_sq = mat_mul_mod(T3_9, T3_9, 3)
    T3_9_cu = mat_mul_mod(T3_9_sq, T3_9, 3)
    r3_rank1 = mat_rank_mod(T3_9, 3)
    r3_rank2 = mat_rank_mod(T3_9_sq, 3)
    r3_nz_diags = sum(
        1 for d in range(-8, 9)
        if (d - 1) % 2 == 0 and d != -7 and (1 - d) % 3 != 0
    )
    inv_sq_sum_p3 = sum(pow(y, -2, 3) for y in range(1, 3)) % 3
    inv_sq_sum_p5 = sum(pow(y, -2, 5) for y in range(1, 5)) % 5
    e.check("theorem_r_p3_fails_cube_zero", not is_zero_mat(T3_9_cu))
    e.check("inv_sq_sum_p3_nonzero", inv_sq_sum_p3 == 2)
    e.check("inv_sq_sum_p5_zero", inv_sq_sum_p5 == 0)
    e.emit("inv_sq_sum_p3", inv_sq_sum_p3, note="Sum_{y in F_3^*} y^{-2} mod 3")
    e.emit("r_p3_rank1", r3_rank1, note="Rank of R_{3,2} over F_3")
    e.emit("r_p3_rank2", r3_rank2, note="Rank of R_{3,2}^2 over F_3")
    e.emit("r_p3_nz_diags", r3_nz_diags, note="Nonzero diagonals in R_{3,2} over F_3")
    e.emit("r_p3_cube_nz_entries", sum(1 for row in T3_9_cu for x in row if x != 0),
           note="Nonzero entries in T^3 for the Theorem R formula at p=3, n=9")

    # 3. Comb matrix cofinite thresholds p(2p-1) for p = 3, 5, 7
    for p in (3, 5, 7):
        n_thr = p * (2 * p - 1)
        m_thr = n_thr // p + 1
        W = comb_matrix(p, n_thr, m_thr)
        W2 = mat_mul_mod(W, W, p)
        W3 = mat_mul_mod(W2, W, p)
        w_r1 = mat_rank_mod(W, p)
        w_r2 = mat_rank_mod(W2, p)
        w_nz_diags = sum(
            1 for d in range(-(n_thr - 1), n_thr)
            if (d + n_thr) % m_thr == 0
        )
        e.check(f"comb_thr_p{p}_ok",
                is_toeplitz(W) and alpha_beta_rank_mod(W, p) == 2
                and not is_zero_mat(W2) and is_zero_mat(W3))
        e.emit(f"comb_thr_p{p}_n", n_thr, note=f"Cofinite comb threshold p(2p-1) at p={p}")
        e.emit(f"comb_thr_p{p}_m", m_thr, note=f"Comb modulus floor(n/p)+1 at p={p}")
        e.emit(f"comb_thr_p{p}_rank1", w_r1, note=f"Rank of comb W({n_thr},{m_thr}) over F_{p}")
        e.emit(f"comb_thr_p{p}_rank2", w_r2, note=f"Rank of comb W({n_thr},{m_thr})^2 over F_{p}")
        e.emit(f"comb_thr_p{p}_nz_diags", w_nz_diags, note=f"Nonzero diagonals in comb W({n_thr},{m_thr}) over F_{p}")

    # Small comb W(5, 2) over F_3
    W52 = comb_matrix(3, 5, 2)
    W52_2 = mat_mul_mod(W52, W52, 3)
    W52_3 = mat_mul_mod(W52_2, W52, 3)
    e.check("comb_w52_p3",
            is_toeplitz(W52) and alpha_beta_rank_mod(W52, 3) == 2
            and not is_zero_mat(W52_2) and is_zero_mat(W52_3))

    # 4. Small size witnesses: n = 3 matrix T0 (minor 6) and n = 4 Gaussian-integer witness
    T0 = [[0, 1, 1], [2, 0, 1], [-4, 2, 0]]
    # Verify over Z
    def mat_mul_z(A, B):
        n = len(A)
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    T0_2 = mat_mul_z(T0, T0)
    T0_3 = mat_mul_z(T0_2, T0)
    minor_T0 = T0[1][0] * T0[0][1] - T0[2][0] * T0[0][2]  # alpha_1 beta_2 - alpha_2 beta_1
    e.check("t0_cube_zero_z", is_zero_mat(T0_3) and not is_zero_mat(T0_2))
    e.check("t0_minor_six", minor_T0 == 6)
    e.emit("t0_class_minor", minor_T0, note="Exotic 2x2 class minor of T0 over Z")

    # Size 4 witness over Z[i] using exact integer pairs (re, im)
    def zi_add(z1: tuple[int, int], z2: tuple[int, int]) -> tuple[int, int]:
        return (z1[0] + z2[0], z1[1] + z2[1])

    def zi_mul(z1: tuple[int, int], z2: tuple[int, int]) -> tuple[int, int]:
        return (z1[0] * z2[0] - z1[1] * z2[1], z1[0] * z2[1] + z1[1] * z2[0])

    def zi_sub(z1: tuple[int, int], z2: tuple[int, int]) -> tuple[int, int]:
        return (z1[0] - z2[0], z1[1] - z2[1])

    def mat_mul_zi(A, B):
        out = []
        for r in range(4):
            row = []
            for c in range(4):
                acc = (0, 0)
                for k in range(4):
                    acc = zi_add(acc, zi_mul(A[r][k], B[k][c]))
                row.append(acc)
            out.append(row)
        return out

    sym4 = {
        -3: (1, 0),
        -2: (2, 0),
        -1: (4, -2),
        0: (0, 0),
        1: (44, 8),
        2: (-56, -192),
        3: (-352, 936),
    }
    T4 = [[sym4[r - c] for c in range(4)] for r in range(4)]
    T4_2 = mat_mul_zi(T4, T4)
    T4_3 = mat_mul_zi(T4_2, T4)
    e.check("t4_zi_cube_zero", all(x == (0, 0) for row in T4_3 for x in row))
    m4 = zi_sub(zi_mul(sym4[1], sym4[-2]), zi_mul(sym4[2], sym4[-3]))
    m4_norm = m4[0] ** 2 + m4[1] ** 2
    e.check("t4_zi_minor_norm", m4 == (144, 208) and m4_norm == (2 ** 9) * (5 ** 3))
    e.emit("t4_minor_real", m4[0], note="Real part of Z[i] class minor l1*u2 - l2*u3")
    e.emit("t4_minor_imag", m4[1], note="Imaginary part of Z[i] class minor l1*u2 - l2*u3")
    e.emit("t4_minor_norm", m4_norm, note="Norm |144 + 208i|^2 = 2^9 * 5^3 = 64000")

    # Size 4 over F_5 witness: c_{-2}=c_{-1}=1, c_1=c_2=-1 (mod 5)
    sym4_f5 = {-2: 1, -1: 1, 1: 4, 2: 4}
    T4_f5 = [[sym4_f5.get(r - c, 0) for c in range(4)] for r in range(4)]
    T4_f5_2 = mat_mul_mod(T4_f5, T4_f5, 5)
    T4_f5_3 = mat_mul_mod(T4_f5_2, T4_f5, 5)
    e.check("t4_f5_ok",
            is_toeplitz(T4_f5) and alpha_beta_rank_mod(T4_f5, 5) == 2
            and not is_zero_mat(T4_f5_2) and is_zero_mat(T4_f5_3))

    # 5. Summary counts for E3 spectrum in 1..28 across p in {3, 5, 7, 11}
    n_max = 28
    excluded_p3 = [n for n in range(1, n_max + 1) if n < 3 or n in (3, 6, 9)]
    excluded_p5 = [n for n in range(1, n_max + 1) if n < 3 or n in (5, 10)]
    e.emit("grid_n_max", n_max, note="input_param: Maximum size n shown in the hero spectrum grid")
    e.emit("p3_excluded_count", len(excluded_p3), note="Excluded sizes in [1,28] for p=3")
    e.emit("p5_excluded_count", len(excluded_p5), note="Excluded sizes in [1,28] for p=5")
    e.emit("p3_in_e3_count", n_max - len(excluded_p3), note="Sizes in E3(F_3 bar) up to 28")
    e.emit("p5_in_e3_count", n_max - len(excluded_p5), note="Sizes in E3(F_5 bar) up to 28")

    e.save()


if __name__ == "__main__":
    main()
