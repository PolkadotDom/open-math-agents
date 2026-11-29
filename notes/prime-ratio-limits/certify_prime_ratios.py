"""Exact Rouché and real-root certificates for the A225128 and A225130 statements."""
from fractions import Fraction as Q
from math import isqrt


def progression_primes(modulus, residue, count):
    result = []
    n = 2
    while len(result) < count:
        if n % modulus == residue and all(n % k for k in range(2, isqrt(n) + 1)):
            result.append(n)
        n += 1
    return result


def poly_at(poly, point):
    value = Q(0)
    for c in reversed(poly):
        value = value * point + c
    return value


def certify(modulus, residue, radius, approx, left, right, degree, cutoff, table):
    primes = progression_primes(modulus, residue, cutoff)
    # The elementary sieve in the note gives p_j <= 200 (j+1)^2 (11/10)^j.
    # Bound the first omitted term times a geometric progression.
    weighted_radius = radius * Q(11, 10)
    consecutive = weighted_radius * Q(cutoff + 2, cutoff + 1) ** 2
    assert consecutive < 1
    tail = 200 * (cutoff + 1)**2 * weighted_radius**cutoff / (1 - consecutive)
    multiplier = []
    for j in range(degree + 1):
        target = Q(1) if j == 0 else -approx if j == 1 else Q(0)
        subtotal = sum(multiplier[k] * primes[j-k] for k in range(j))
        multiplier.append((target - subtotal) / primes[0])
    # Absolute norm of V*P-(1-approx*z) on |z|=radius.
    errors = []
    for j in range(cutoff + degree):
        v = sum(multiplier[k] * primes[j-k] for k in range(max(0, j-cutoff+1), min(degree, j)+1))
        if j == 0:
            v -= 1
        elif j == 1:
            v += approx
        errors.append(abs(v))
    bound = poly_at(errors, radius) + tail * poly_at(list(map(abs, multiplier)), radius)
    margin = abs(approx)*radius - 1
    assert 0 < bound < margin, (float(bound), float(margin))
    u, v = sorted((1/left, 1/right))
    assert -radius < u < v < 0
    bounds = poly_at(primes, u), poly_at(primes, v)
    upper_err, lower_margin, upper_left, lower_right, upper_tail = map(Q, table)
    assert 0 < bound < upper_err < lower_margin < margin
    assert bounds[0] < upper_left < -tail < 0 < tail < lower_right < bounds[1]
    assert tail < upper_tail
    print(modulus, residue, "Rouche bound", float(bound), "margin", float(margin),
          "endpoint values", [float(z) for z in bounds], "tail", float(tail))


if __name__ == '__main__':
    certify(4, 3, Q('.74'), Q('-1.370819405853844513944722585608'),
            Q('-1.370819406'), Q('-1.370819405'), 160, 450,
            ('.011', '.014', '-2e-9', '4e-10', '1e-30'))
    certify(6, 5, Q('.814'), Q('-1.240664193597985255655427862306'),
            Q('-1.24067'), Q('-1.24066'), 300, 580,
            ('.002', '.009', '-3e-5', '4e-5', '1e-17'))
