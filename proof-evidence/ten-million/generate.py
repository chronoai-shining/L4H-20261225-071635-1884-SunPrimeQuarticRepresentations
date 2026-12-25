import argparse
from math import isqrt
from pathlib import Path


def practical_certificates(maximum):
    divisors = [[] for _ in range(maximum + 1)]
    for divisor in range(1, maximum + 1):
        for value in range(divisor, maximum + 1, divisor):
            divisors[value].append(divisor)

    result = [(0, [])]
    for x in range(1, maximum // 2 + 1):
        total = 0
        for index, divisor in enumerate(divisors[2 * x]):
            if divisor > total + 1:
                break
            total += divisor
            if total >= 2 * x:
                result.append((x, divisors[2 * x][:index + 1]))
                break
    return result


def prime_indices(maximum):
    limit = 2 * maximum + 1
    flags = bytearray(b"\x01") * (limit + 1)
    flags[0] = flags[1] = 0
    for prime in range(2, isqrt(limit) + 1):
        if flags[prime]:
            start = prime * prime
            flags[start:limit + 1:prime] = b"\x00" * ((limit - start) // prime + 1)
    return [0] + [x for x in range(1, maximum + 1) if flags[2 * x + 1]]


def combine(bits, offsets, mask):
    combined = 0
    for offset in offsets:
        combined |= bits << offset
        if combined & mask == mask:
            break
    return combined & mask


def render_list(lines, name, annotation, values, width):
    names = []
    for i in range(0, len(values), 120):
        chunk = f"{name}{i}"
        names.append(chunk)
        lines.append(f"private def {chunk} : List {annotation} :=")
        data = values[i:i + 120]
        for j in range(0, len(data), width):
            cells = ", ".join(data[j:j + width])
            opening = "  [" if j == 0 else "   "
            closing = "]" if j + width >= len(data) else ","
            lines.append(opening + cells + closing)
        lines.append("")
    lines.extend([f"private def {name} : List {annotation} := {' ++ '.join(names)}", ""])


def main():
    parser = argparse.ArgumentParser(description="Generate a candidate finite coverage certificate.")
    parser.add_argument("limit", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    n = args.limit
    squares = practical_certificates(2 * isqrt(n))
    squares = [(x, ds) for x, ds in squares if x]
    quartics = [x for x in prime_indices(isqrt(isqrt(n // 3))) if 3 * x**4 <= n]
    primes = prime_indices(isqrt(n))
    doubled_primes = [x for x in primes if 2 * x**2 <= n]

    mask = (1 << (n + 1)) - 1
    bits = combine(1, (x * x for x, _ in squares), mask)
    bits = combine(bits, (3 * x**4 for x in quartics), mask)
    bits = combine(bits, (x * x for x in primes), mask)
    bits = combine(bits, (2 * x * x for x in doubled_primes), mask)
    if (bits | 1) != mask:
        missing = mask & ~(bits | 1)
        raise ValueError(f"first uncovered input is {(missing & -missing).bit_length() - 1}")

    lines = ["import PrimePracticalVerifier", "", "namespace SunPrimePracticalFinite", ""]
    render_pair = lambda x, ds: f"({x}, {ds})"
    render_list(lines, "squareRows", "(ℕ × List ℕ)", [render_pair(x, ds) for x, ds in squares], 3)
    def prime_certificate(x):
        if x == 0:
            return "⟨0, Or.inl rfl⟩"
        return f"⟨{x}, Or.inr (by norm_num)⟩"

    render_list(lines, "quarticRows", "PrimeIndex", [prime_certificate(x) for x in quartics], 4)
    render_list(lines, "primeRows", "PrimeIndex", [prime_certificate(x) for x in primes], 4)
    render_list(lines, "doubleRows", "PrimeIndex", [prime_certificate(x) for x in doubled_primes], 4)
    lines.extend([
        f"theorem certifiedRange : ∀ n ≤ {n}, 0 < n → Represents n := by",
        "  intro n hn hp",
        f"  exact certify {n + 1} squareRows quarticRows primeRows doubleRows",
        "    (by decide +kernel) n (by omega) hp",
        "",
        "end SunPrimePracticalFinite",
        "",
    ])
    args.output.write_text("\n".join(lines), encoding="utf-8")
    print(f"{n} positive inputs, {len(squares)} practical square rows, {len(quartics)} prime quartic rows,"
          f" {len(primes)} prime square rows, and {len(doubled_primes)} doubled prime rows")


if __name__ == "__main__":
    main()
