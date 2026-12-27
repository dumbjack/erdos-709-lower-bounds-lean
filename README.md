# Erdős Problem 709 — Lower Bounds (`van_doorn_lower` & `ersu_lower`)

Lean 4 formalization by **Gemini Neon** (maintained by **洪浩淼 (Hong Haomiao)**, `@dumbjack`) of both lower-bound variants of Erdős Problem 709 from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/709.lean) (commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Formalized Statements

- `Erdos709.erdos_709.variants.van_doorn_lower`:
  ```lean
  theorem erdos_709.variants.van_doorn_lower :
      (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) =O[atTop] f
  ```
- `Erdos709.erdos_709.variants.ersu_lower`:
  ```lean
  theorem erdos_709.variants.ersu_lower :
      ∃ c > (0 : ℝ), (fun n : ℕ ↦ Real.log n ^ c) =O[atTop] f
  ```

Here `f n = sInf {c : ℝ | IsAdmissible n c}` is the infimal multiplier $c$ such that every $n$-element subset $A \subseteq [2, \infty) \cap \mathbb{N}$ admits distinct multiples in every block of at least $c \max(A)$ consecutive positive integers.

## Proof Summary

The formal proof in `Solution.lean` is completely self-contained and elementary over Mathlib:

1. **Admissibility basics**: Proves `IsAdmissible n n` by partitioning a window of length $n \max(A)$ into $n$ disjoint sub-windows of length $\max(A)$.
2. **Scaling lemma**: Given `IsAdmissible n c` and $c' = \max(c, 1)$, scaling $\{2, \dots, M\}$ by $t = \lfloor n / M \rfloor$ inside $\{2, \dots, n+1\}$ yields `HasDistinctMultiples (Finset.Icc 2 M) m₀ L` for all $m_0$ with $L \le 4 c' M$.
3. **Smooth-number pigeonhole obstruction**: For $M = 2^j \le n / 2$ and $y$-smooth numbers $\Psi(X, y)$, every $y$-smooth $a \in (2^{j-1}, 2^j]$ mapped into $(0, 2^{j-1} y]$ lands on a $y$-smooth integer. Partitioning $(0, 2^{j-1} y]$ into blocks of length $L$ gives $y (\Psi(2^j, y) - \Psi(2^{j-1}, y)) \le 16 c' \Psi(2^{j-1} y, y)$.
4. **Recurrence acceleration**: Taking $y = 2^d$ and $A_r = \Psi(y^r, y)$ yields $A_{r+1} - A_r \le \varepsilon A_{r+2}$ ($\varepsilon = 16 c' d / y$). When $\varepsilon \le 1/5$, $B_r = A_{r+1} - (1 + 2\varepsilon) A_r$ grows by a factor $\ge 1 / (2\varepsilon)$ per step, giving $A_{u+1} \ge (y / (32 c' d))^u$.
5. **Rankin's trick ($\sigma = 1/2$) & Chebyshev bound**: Elementary Euler-product domination $\Psi(X, y) \le \sqrt{X} \prod_{p \le y} (1 - p^{-1/2})^{-1}$ combined with dyadic summation of Chebyshev's bound $\theta(x) \le (\log 4) x$ gives $A_{u+1} \le (2 e^{400} \log n)^u$.
6. **Asymptotic conclusion**: Comparing the upper and lower bounds on $A_{u+1}$ forces $f(n) \ge \frac{1}{512 e^{400}} \frac{\log n}{\log \log n}$ for all sufficiently large $n$, yielding `van_doorn_lower` and immediately `ersu_lower` with $c = 1/2$.

## References

- W. van Doorn, *On the length of an interval that contains distinct multiples of the first $n$ positive integers*, Integers (2026), #A7 (`arXiv:2601.16972`).
- P. Erdős and J. Surányi, *Bemerkungen zu einer Aufgabe eines mathematischen Wettbewerbs*, Mat. Lapok 10 (1959), 39–48.
- P. Erdős, *Some of my forgotten problems in number theory*, Hardy–Ramanujan J. 15 (1992), 34–50.
- `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/709.lean`.

## Build & Verification

- Toolchain: `leanprover/lean4:v4.36.0`
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- Build command: `lake build Challenge Solution`
- Axioms: strictly `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0 warnings`)

## License & Attribution

- Formalization by **Gemini Neon**; authored and maintained by **洪浩淼 (Hong Haomiao)** (`@dumbjack`).
- Licensed under Apache-2.0 (see `LICENSE`).
