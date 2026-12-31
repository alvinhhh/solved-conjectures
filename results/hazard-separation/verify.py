#!/usr/bin/env python3
"""Exact supplemental examples for a transformed power-hazard comparison.

For positive, piecewise constant speeds h_X and h_Y, define

    H_i(t) = integral_0^t h_i(s) ds,
    C_i(t) = integral_0^t h_i(s)**r ds,
    W_i(T) = integral_0^T a(H_i(s))**r * h_i(s)**r ds.

The same continuous positive distortion a(z) = (1 + z)**2, for z >= 0,
is used for r = 2 and r = 1/2.  Each example has a common initial
prefix, strictly positive rational speeds, and a common tail at speed one.
We observe the first unit of that tail.  The speeds remain one thereafter,
so the unweighted gaps remain constant.  We check H_X >= H_Y and C_X >= C_Y
at every prefix, strict final inequalities, and the reversal W_X < W_Y
at the displayed observation time.

This checks only the displayed finite piecewise constant examples.
It does not prove a smooth approximation or a smooth-kernel realization.
Only the Python standard library is needed; all arithmetic is exact.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import isqrt


Q = Fraction


class VerificationError(RuntimeError):
    """A claimed exact comparison did not hold."""


def require(condition, message):
    # Explicit exceptions remain active when Python is run with -O or -OO.
    if not condition:
        raise VerificationError(message)


def rational_sqrt(value):
    require(value > 0, "The speed must be positive.")
    numerator = isqrt(value.numerator)
    denominator = isqrt(value.denominator)
    require(
        numerator * numerator == value.numerator
        and denominator * denominator == value.denominator,
        "Every speed for r=1/2 must be a rational square.",
    )
    return Q(numerator, denominator)


def power(speed, exponent):
    require(speed > 0, "The speed must be positive.")
    if exponent == 2:
        return speed * speed
    if exponent == Q(1, 2):
        return rational_sqrt(speed)
    raise VerificationError("Unsupported exponent.")


def weighted_cost(start, speed, duration, exponent):
    # a(z)**r = (1+z)**(2r), a polynomial for both exponents here.
    degree = 2 * exponent
    require(degree.denominator == 1, "The weight must be polynomial.")
    degree = degree.numerator
    end = start + speed * duration
    primitive_difference = (
        (1 + end) ** (degree + 1) - (1 + start) ** (degree + 1)
    ) / (degree + 1)
    return power(speed, exponent) / speed * primitive_difference


@dataclass(frozen=True)
class Phase:
    name: str
    duration: Fraction
    x_speed: Fraction
    y_speed: Fraction


def make_phases(exponent):
    idle = Q(1, 10**12)
    cheap = Q(1, 1000) if exponent == 2 else Q(10**6)
    low_test = Q(2) if exponent == 2 else Q(1, 4)
    x_test_time = 1 / low_test  # X traverses [1,2] at power cost 2.
    x_travel_time = 8 / cheap  # X then traverses [2,10].
    y_before_travel = 1 + idle * (x_test_time + x_travel_time)
    y_travel_time = (8 - y_before_travel) / cheap
    require(y_travel_time > 0, "Y must reach its test interval later.")
    return (
        Phase("common prefix", Q(1), Q(1), Q(1)),
        Phase("X test [1,2]", x_test_time, low_test, idle),
        Phase("X travel [2,10]", x_travel_time, cheap, idle),
        Phase("Y travel to 8", y_travel_time, idle, cheap),
        Phase("Y test [8,9]", Q(1), idle, Q(1)),
        Phase("common unit tail", Q(1), Q(1), Q(1)),
    )


def fraction_text(value):
    return str(value)


def verify(exponent):
    phases = make_phases(exponent)
    hx = hy = cx = cy = wx = wy = Q(0)
    time = Q(0)
    endpoints = []

    require(phases[0].x_speed == phases[0].y_speed, "Prefix is common.")
    require(
        phases[-1].duration == phases[-1].x_speed == phases[-1].y_speed == 1,
        "The terminal interval must have unit duration and unit speeds.",
    )
    for phase_index, phase in enumerate(phases):
        dt, vx, vy = phase.duration, phase.x_speed, phase.y_speed
        require(dt > 0 and vx > 0 and vy > 0, "All phase data must be positive.")
        if phase_index in (1, 2):
            require(vx > vy, "X must have the greater early speed.")
        if phase_index in (3, 4):
            require(vx < vy, "Y must have the greater later speed.")

        px, py = power(vx, exponent), power(vy, exponent)
        # H_X-H_Y and C_X-C_Y are affine on each phase.  Nonnegative
        # values at both endpoints therefore prove each prefix comparison.
        require(hx >= hy and cx >= cy, "A phase starts with a negative gap.")
        wx += weighted_cost(hx, vx, dt, exponent)
        wy += weighted_cost(hy, vy, dt, exponent)
        hx, hy = hx + vx * dt, hy + vy * dt
        cx, cy = cx + px * dt, cy + py * dt
        time += dt
        require(hx >= hy, "The cumulative-speed prefix comparison failed.")
        require(cx >= cy, "The power-cost prefix comparison failed.")
        if phase_index > 0:
            require(hx > hy and cx > cy, "An endpoint after the prefix is not strict.")
        endpoints.append((time, hx - hy, cx - cy))

        if phase_index == 1:
            require(hx == 2 and px * dt == 2, "X's low test must have cost 2.")
        elif phase_index == 2:
            require(hx == 10, "X must finish its travel at 10.")
        elif phase_index == 3:
            require(hy == 8, "Y must start its high test at 8.")
        elif phase_index == 4:
            require(hy == 9 and py * dt == 1, "Y's high test must have cost 1.")

    require(hx > hy and cx > cy, "Both final unweighted gaps must be positive.")
    require(hx - hy > 1 and cx - cy > 1, "Both final gaps must exceed one.")
    require(wx < wy, "The transformed comparison must reverse strictly.")
    # Simple rational bounds make the size of the reversal easy to inspect.
    lower_bound = Q(2700) if exponent == 2 else Q(3)
    require(wy - wx > lower_bound, "The weighted reversal lost its stated margin.")

    print("r =", fraction_text(exponent), "; a(z) = (1+z)^2")
    for phase, endpoint in zip(phases, endpoints):
        endpoint_time, h_gap, c_gap = endpoint
        print(
            "  " + phase.name + ": duration=" + fraction_text(phase.duration)
            + ", h_X=" + fraction_text(phase.x_speed)
            + ", h_Y=" + fraction_text(phase.y_speed)
        )
        print(
            "    at t=" + fraction_text(endpoint_time)
            + ": H_X-H_Y=" + fraction_text(h_gap)
            + ", C_X-C_Y=" + fraction_text(c_gap)
        )
    print("  W_X =", fraction_text(wx))
    print("  W_Y =", fraction_text(wy))
    print("  H_X-H_Y > 1 and C_X-C_Y > 1 (exact rational checks)")
    print("  W_Y-W_X >", fraction_text(lower_bound), "(exact rational check)")
    print("  All prefix comparisons and the strict weighted reversal passed.")


def main():
    for exponent in (Q(2), Q(1, 2)):
        verify(exponent)
    print("Scope: finite positive piecewise constant examples; no smooth realization checked.")


if __name__ == "__main__":
    main()
