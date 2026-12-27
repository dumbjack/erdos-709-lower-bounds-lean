/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 709 — Challenge Statement

*References:*
- [erdosproblems.com/709](https://www.erdosproblems.com/709)
- [ErSu59] P. Erdős and J. Surányi, Bemerkungen zu einer Aufgabe eines mathematischen
  Wettbewerbs, Mat. Lapok 10 (1959), 39–48.
- [Er92c] P. Erdős, Some of my forgotten problems in number theory, Hardy–Ramanujan J. 15
  (1992), 34–50.
- [vD26] W. van Doorn, On the length of an interval that contains distinct multiples of the
  first $n$ positive integers, Integers (2026), #A7.
-/

@[expose] public section

open Filter Asymptotics

namespace Erdos709

/-- The block of `length` consecutive positive integers immediately after `start`. -/
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

/-- A block contains distinct multiples of all elements of `A`. -/
def HasDistinctMultiples (A : Finset ℕ) (start length : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ,
    Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, choice a ∈ window start length ∧ a ∣ choice a

/-- `IsAdmissible n c` says that for every set $A \subseteq [2,\infty)$ of $n$ natural numbers,
every block of at least $c \max(A)$ consecutive positive integers contains distinct multiples of
the elements of $A$. -/
def IsAdmissible (n : ℕ) (c : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ start length : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (length : ℝ) →
      HasDistinctMultiples A start length

/-- $f(n)$ is the infimum of the admissible $c$. -/
noncomputable def f (n : ℕ) : ℝ := sInf {c : ℝ | IsAdmissible n c}

/--
A problem of Erdős and Surányi [ErSu59], who proved
$$(\log n)^c \ll f(n) \ll n^{1/2}$$
for some constant $c>0$.

This is the lower bound.
-/
theorem erdos_709.variants.ersu_lower :
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ Real.log n ^ c) =O[atTop] f := by
  sorry

/--
The lower bound here can be improved, using van Doorn's lower bound for [711] from [vD26], to
$$\frac{\log n}{\log\log n}\ll f(n).$$
-/
theorem erdos_709.variants.van_doorn_lower :
    (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) =O[atTop] f := by
  sorry

end Erdos709
