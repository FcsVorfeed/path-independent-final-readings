"""Three-qubit measurements and correlations. Python 3.10+, standard library only.

The probabilities come from explicit 8x8 density matrices and Born traces.
The local-table identities are checked coefficient by coefficient with integers.
No hardware data, optional dependencies, random inputs or external files.
"""
from functools import lru_cache
from itertools import product
from math import cos, pi, prod, sin


I2 = ((1, 0), (0, 1))
X = ((0, 1), (1, 0))
Y = ((0, -1j), (1j, 0))
Z = ((1, 0), (0, -1))
SIGNS = tuple(product((1, -1), repeat=3))
CONTEXTS = tuple(product((0, 1), repeat=3))
EPS = 1e-12


def close(x, y, tag=""):
    dx = abs(x - y)
    if not dx <= EPS:
        raise AssertionError((tag, x, y, dx))
    return dx


def scale(a, m):
    return tuple(tuple(a * x for x in row) for row in m)


def add(*ms):
    return tuple(tuple(map(sum, zip(*rows))) for rows in zip(*ms))


def matmul(a, b):
    cols = tuple(zip(*b))
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in cols)
                 for row in a)


def kron(*ms):
    out = ((1,),)
    for m in ms:
        out = tuple(tuple(x*y for x in a for y in b) for a in out for b in m)
    return out


def trace(m):
    return sum(row[i] for i, row in enumerate(m))


def trace_product(a, b):
    return sum(x*b[j][i] for i, row in enumerate(a)
               for j, x in enumerate(row) if x != 0)


def basis_op(i, j):
    return tuple(tuple(int(r == i and c == j) for c in range(8)) for r in range(8))


def ghz_density(visibility=1.0, phase=0.0):
    """GHZ restricted to |000>,|111>, rho[7,0]=visibility*exp(i*phase)/2."""
    if not 0 <= visibility <= 1:
        raise ValueError("visibility outside [0,1]")
    z = visibility * complex(cos(phase), sin(phase))
    return scale(0.5, add(basis_op(0, 0), basis_op(7, 7),
                          scale(z, basis_op(7, 0)),
                          scale(z.conjugate(), basis_op(0, 7))))


def projector(observable, sign):
    return scale(0.5, add(I2, scale(sign, observable)))


@lru_cache(maxsize=512)
def equatorial(theta, sign):
    # No half-angle or branch convention is needed for the physical projector.
    return projector(add(scale(cos(theta), X), scale(sin(theta), Y)), sign)


def joint_distribution(rho, angles):
    out = {}
    for signs in SIGNS:
        effect = kron(*(equatorial(t, s) for t, s in zip(angles, signs)))
        value = trace_product(rho, effect)
        close(value.imag, 0)
        if not -EPS <= value.real <= 1+EPS:
            raise AssertionError("invalid probability")
        out[signs] = value.real
    close(sum(out.values()), 1)
    return out


def check_equatorial():
    cases = ((1, 0), (0, 0), (1, pi/2), (0.41, 0.71), (0.97, -0.3))
    states = tuple((v, phase, ghz_density(v, phase)) for v, phase in cases)
    peak = count = 0
    for idx in product(range(8), repeat=3):
        angles = tuple(k*pi/4 for k in idx)
        effects = {s: kron(*(equatorial(t, e) for t, e in zip(angles, s))) for s in SIGNS}
        for v, phase, rho in states:
            probs = {s: trace_product(rho, p) for s, p in effects.items()}
            close(sum(probs.values()), 1)
            for s, p in probs.items():
                expected = (1+prod(s)*v*cos(sum(angles)-phase))/8
                peak = max(peak, close(p, expected, (s, v, phase, angles)))
                count += 1
            # Sum over either choice of one party, fixing the other two signs.
            for j in range(3):
                for s in SIGNS:
                    if s[j] == 1:
                        other = s[:j]+(-1,)+s[j+1:]
                        close(probs[s]+probs[other], 0.25)
    for theta in (-0.71, 0, 1.0, pi/2, pi, 5*pi/3):
        for s in (-1, 1):
            a, b = equatorial(theta, s), equatorial(theta+2*pi, s)
            for i, j in product(range(2), repeat=2):
                close(a[i][j], b[i][j])
                close(matmul(a, a)[i][j], a[i][j])
    # A non-equatorial countercheck: Z,Z,Z are perfectly correlated, not pairwise uniform.
    rho = ghz_density()
    zz_same = sum(trace_product(rho, kron(projector(Z, a), projector(Z, a), I2))
                  for a in (1, -1))
    close(zz_same, 1)
    print(f"Matrix probabilities: {count} comparisons; maximum absolute error {peak:.3g}; Z pair equality {zz_same.real:.2f}")


def restricted_local(gamma, coherent):
    """Shared fair signs independent of settings; C biases a private coin using gamma."""
    result = dict.fromkeys(SIGNS, 0.0)
    for u, v, w in SIGNS:
        p_w = (1+w*cos(gamma))/2 if coherent else 0.5
        result[u, v, u*v*w] += p_w/4
    return result


def check_restricted():
    count = peak = 0
    for coherent in (True, False):
        rho = ghz_density(int(coherent))
        for a, g in product(range(0, 721, 15), range(0, 361, 15)):
            alpha, gamma = a*pi/180, g*pi/180
            q = joint_distribution(rho, (alpha, -alpha, gamma))
            local = restricted_local(gamma, coherent)
            for s in SIGNS:
                peak = max(peak, close(q[s], local[s], (a, g, s)))
            count += 1
    print(f"Restricted slider: {count} settings x 8 outcomes exactly modelled up to {peak:.3g} by a local model")


def coeffs(ctx):
    # Re[(X+iY)^tensor3] and Im[(X+iY)^tensor3].
    return ((1, 0), (0, 1), (-1, 0), (0, -1))[sum(ctx)]


def check_table_identity():
    """Integer proof of the polynomial identity for mixture of all 64 response tables.

    Each table carries weight (1+c M0)(1+s M1)/64. For every input x and
    outcome triple a, sum the coefficients of 1,c,s,cs and compare with
    [1+product(a)*(c*t0(x)+s*t1(x))]/8 after clearing denominators.
    """
    tally = {(x, a): [0]*4 for x in CONTEXTS for a in SIGNS}
    counts = {(m0, m1): 0 for m0, m1 in product((2, -2), repeat=2)}
    for t in product((1, -1), repeat=6):
        local = {x: (t[x[0]], t[2+x[1]], t[4+x[2]]) for x in CONTEXTS}
        m0, m1 = (sum(coeffs(x)[j]*prod(local[x]) for x in CONTEXTS) for j in range(2))
        counts[m0, m1] += 1
        for x, a in local.items():
            for k, term in enumerate((1, m0, m1, m0*m1)):
                tally[x, a][k] += term
    if set(counts.values()) != {16}:
        raise AssertionError(counts)
    for (x, a), obs in tally.items():
        t0, t1 = coeffs(x)
        if obs != [8, 8*prod(a)*t0, 8*prod(a)*t1, 0]:
            raise AssertionError((x, a, obs))
    print(f"Exact local mixture: {len(tally)*4} integer coefficients verified; table counts {counts}")


def noisy_distribution(ideal, flips):
    # Explicit independent binary readout channels, separate from the density model.
    return {s: sum(p * prod((1-r if a == b else r) for a, b, r in zip(s, t, flips))
                   for t, p in ideal.items()) for s in SIGNS}


def check_mermin():
    ops = {x: kron(*((X, Y)[j] for j in x)) for x in CONTEXTS}
    m = add(*(scale(complex(*coeffs(x)), op) for x, op in ops.items()))
    if m != scale(8, basis_op(0, 7)):
        raise AssertionError("M0+i M1 operator mismatch")
    critical = (1 - 2**(-1/3))/2
    cases = ((1, 0, (0,)*3), (1, pi/2, (0,)*3), (0, 0, (0,)*3),
             (1, pi/4, (0,)*3), (1, 0, (critical,)*3),
             (0.37, -1.3, (0.21, 0.17, 0.08)), (1, 0, (.5, 0, 0)))
    for v, phi, flips in cases:
        rho = ghz_density(v, phi)
        observed = 0j
        for x in CONTEXTS:
            pr = joint_distribution(rho, tuple(j*pi/2 for j in x))
            noisy = noisy_distribution(pr, flips)
            close(sum(noisy.values()), 1)
            observed += complex(*coeffs(x))*sum(prod(s)*p for s, p in noisy.items())
        expected = 4*v*complex(cos(phi), sin(phi))*prod(1-2*r for r in flips)
        close(observed, expected)
        if flips == (critical,)*3:
            close(observed, 2)
    print(f"M0+i M1 = 8|000><111| exactly; {len(cases)} readout/phase cases; independent flip boundary p={critical:.10f}")


def check_instruments():
    """Parity-only Lueders update versus local X measurements then forgetting details."""
    eye, xxx = kron(I2, I2, I2), kron(X, X, X)
    fine = {s: kron(*(projector(X, a) for a in s)) for s in SIGNS}
    coarse = {q: scale(0.5, add(eye, scale(q, xxx))) for q in (1, -1)}

    def apply(rho, q):
        big = matmul(matmul(coarse[q], rho), coarse[q])
        small = add(*(matmul(matmul(op, rho), op) for s, op in fine.items() if prod(s) == q))
        return big, small

    for i, j, q in product(range(8), range(8), (1, -1)):
        # 64 matrix units span every input operator by complex linearity.
        big, small = apply(basis_op(i, j), q)
        if trace(big) != trace(small):
            raise AssertionError(("different effects", i, j, q))
    rho = ghz_density()
    big, small = apply(rho, 1)
    if big != rho or small != scale(1/8, add(eye, xxx)):
        raise AssertionError("post-measurement states")
    z_agree = add(basis_op(0, 0), basis_op(7, 7))
    for state, expected in ((big, 1), (small, 1/4)):
        close(trace(state), 1)
        close(trace_product(state, xxx), 1)
        close(trace_product(state, state), expected)
        close(trace_product(state, z_agree), expected)
    print("Instruments: 128 matrix-unit tests exact; GHZ+ has XXX=+1 in both, later all Z agree with probabilities 1 and 1/4")


def main():
    check_equatorial()
    check_restricted()
    check_table_identity()
    check_mermin()
    check_instruments()


if __name__ == "__main__":
    main()
