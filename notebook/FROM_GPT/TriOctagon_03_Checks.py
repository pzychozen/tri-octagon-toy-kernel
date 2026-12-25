#!/usr/bin/env python3
"""Internal checks for TriOcta_violations.pdf (5 November 2025), pp. 5–16.

Run with Python 3, without third-party packages or input files. Angles are
radians internally. The numerical cases exercise printed equations. They
are neither a parameter fit nor a reconstruction of the manuscript plots.
No identity successor, cusp condition, reset, or additional physics is used.
"""
from math import cos, sin, pi, degrees, radians, exp, log, fsum, isclose
from itertools import product

STEP = pi / 12
P = 12 / pi
TOL = 2e-11


def check(actual, expected, description, tol=TOL):
    if not isclose(actual, expected, rel_tol=tol, abs_tol=tol):
        raise AssertionError(f"{description}: got {actual}, expected {expected}")


def g(phi):
    return cos(12 * phi)


def delta(phi):
    return 2 * phi - pi / 2


def step(phi, kappa, baseline, amplitude):
    # Page 8, using the phase before advancing.
    return phi + STEP, kappa * exp(baseline + amplitude * g(phi))


def count_angles(angles):
    # Use points on the unit circle to avoid a branch cut at 0.
    return len({(round(cos(a), 10), round(sin(a), 10)) for a in angles})


def phase_checks():
    phases = [n * STEP for n in range(24)]
    check(count_angles(phases), 24, "oriented phases")
    check(count_angles(delta(a) for a in phases), 12, "CP angles")
    check(count_angles(phases[::2]), 12, "rotation subgroup")
    for n, a in enumerate(phases):
        check(g(a), (-1)**n, "alternation from zero")
        check(-12 * sin(12 * a), 0, "stationary modulation")
        check(degrees(delta(a)), -90 + 30 * n, "CP image of stationary points")
    print("pp. 5, 8, 9 | 24 oriented phases, 12 maxima, 12 minima, 12 distinct CP angles")
    print("From zero | step, phase (deg), CP phase (deg modulo 360), modulation")
    for n in (0, 1, 2, 12, 24):
        a = n * STEP
        print(f"  {n:2d} {degrees(a):6.1f} {degrees(delta(a)) % 360:6.1f} {g(a):+5.1f}")


def map_checks():
    # Synthetic inputs chosen to cover growth, zero drift and decay.
    # The direct iteration is compared to the paired-step identity at every n.
    starts = [radians(n * 7.5) for n in range(48)] + [0.037, 1.3]
    trials = 0
    max_err = 0
    for a0, k0, b, h in product(starts, (0.5, 2), (-0.03, 0, 0.04), (-0.2, 0, 0.1)):
        phi, kappa = a0, k0
        for n in range(1, 25):
            phi, kappa = step(phi, kappa, b, h)
            check(g(phi), (-1)**n * g(a0), "phase sign flip")
            expected = n * b + (n % 2) * h * g(a0)
            value = log(kappa / k0)
            max_err = max(max_err, abs(value - expected))
            check(value, expected, "paired log growth")
            if n in (12, 24):
                check(cos(phi - a0), -1 if n == 12 else 1, "direction")
                check(sin(phi - a0), 0, "direction")
                check(delta(phi) - delta(a0), n * pi / 6, "CP winding")
        trials += 1
    print(f"p. 8 | {trials} paths x 24 steps, max absolute log-growth error {max_err:.3g}")
    # One displayed example. No threshold is applied.
    phi, kappa = 0, 1
    print("Illustration | baseline 0.04, amplitude 0.10, initial phase 0, initial scale 1")
    for n in range(25):
        if n in (0, 1, 2, 12, 24):
            print(f"  step {n:2d}  curvature scale {kappa:.8f}")
        if n < 24:
            phi, kappa = step(phi, kappa, 0.04, 0.10)


def ridge_checks():
    # Page 9. Invert delta at both proposed values and check the derivative
    # independently by centered finite differences, with angles in radians.
    for d in (-105, -75):
        a = (radians(d) + pi / 2) / 2
        h = 1e-6
        slope = (g(a + h) - g(a - h)) / (2 * h)
        check(slope, -12 * sin(12 * a), "derivative", 1e-8)
        check(abs(slope), 12, "nonstationary at proposed ridge", 1e-8)
        for n in range(25):
            check(g(a + n * STEP), 0, "ridge phases remain modulation zeros")
        print(f"p. 9 | CP {d} deg, phase {degrees(a):+.1f} deg, g = 0, dg/dphi = {slope:+.6f}")


def flow_checks():
    # Uniform phase averages at fixed positive scale, not trajectory averages.
    phases = [2 * pi * j / 4800 for j in range(4800)]
    for eta in (0, 0.95):
        weights = [1 + eta * g(a) for a in phases]
        check(min(weights), 1 - eta, "lower bound")
        check(max(weights), 1 + eta, "upper bound")
        means = [fsum(k**P * z for z in weights) / len(weights) for k in (1, 2)]
        slope = log(means[1] / means[0]) / log(2)
        check(slope, P, "averaged exponent")
        print(f"pp. 11, 15–16 | eta {eta}, normalized rate [{min(weights):.2f}, "
              f"{max(weights):.2f}], averaged exponent {slope:.9f}")
    print(f"12/pi = {P:.9f}, 11/3 = {11/3:.9f}, difference {P - 11/3:.9f}")
    # The derivative of the log rate along the page 15 flow. Set A = gamma = 1
    # for the test only. At a modulation maximum it equals p, even for eta > 0.
    eta = 0.95
    for a, k in product((0, pi/48, pi/24, pi/12), (1, 2)):
        rate = k**P * (1 + eta * g(a))
        phidot = k
        exact = P - 12 * eta * sin(12*a) / (1 + eta*g(a)) * (k * phidot / rate)
        h = 1e-6
        def log_rate(offset):
            return log((k + offset * rate)**P * (1 + eta * g(a + offset * phidot)))
        numeric = (log_rate(h) - log_rate(-h)) / (log(k+h*rate) - log(k-h*rate))
        check(numeric, exact, "local log slope", 2e-7)
    print("pp. 11, 16 | local log slope checked at 8 states by finite differences")


if __name__ == "__main__":
    phase_checks()
    map_checks()
    ridge_checks()
    flow_checks()
    print("Checks passed for the derived identities. Physical predictions remain untested.")
