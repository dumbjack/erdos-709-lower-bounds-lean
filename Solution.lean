/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Hong Haomiao (洪浩淼). Formalized by Gemini Neon.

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
# Erdős Problem 709 — Lower Bounds on Distinct Multiples in Intervals

Formalization by **Gemini Neon** (maintained by 洪浩淼 / Hong Haomiao, `@dumbjack`) of both
lower-bound variants of Erdős Problem 709 from `google-deepmind/formal-conjectures`:

- `Erdos709.erdos_709.variants.van_doorn_lower`:
  $\frac{\log n}{\log \log n} \ll f(n)$ (W. van Doorn, *Integers* 2026, #A7).
- `Erdos709.erdos_709.variants.ersu_lower`:
  $\exists c > 0,\; (\log n)^c \ll f(n)$ (P. Erdős and J. Surányi, *Mat. Lapok* 1959).

## Proof Overview

1. **Admissibility basics**: For every $n \ge 1$, the set $\{c \in \mathbb{R} \mid \mathrm{IsAdmissible}\, n\, c\}$
   is nonempty (containing $n$) and bounded below by $0$.
2. **Scaling lemma**: Given `IsAdmissible n c`, let $c' = \max(c, 1)$. For any $2 \le M \le n/2$,
   dividing multiples of $\{t \cdot 2, \ldots, t \cdot M\} \subseteq \{2, \ldots, n+1\}$ by $t = \lfloor n/M \rfloor$
   yields `HasDistinctMultiples (Icc 2 M) m₀ L` for every $m_0$ with $L \le 4 c' M$.
3. **Smooth-number obstruction & pigeonhole**: For $y$-smooth numbers $\Psi(X, y)$ and $M = 2^j \le n/2$,
   every $y$-smooth $a \in (2^{j-1}, 2^j]$ mapped into $(0, 2^{j-1} y]$ lands on a $y$-smooth multiple.
   Partitioning $(0, 2^{j-1} y]$ into blocks of length $L$ gives
   $y (\Psi(2^j, y) - \Psi(2^{j-1}, y)) \le 16 c' \Psi(2^{j-1} y, y)$.
4. **Recurrence acceleration**: With $y = 2^d$ and $A_r = \Psi(y^r, y)$, summing over $d$ dyadic scales
   yields $A_{r+1} - A_r \le \varepsilon A_{r+2}$ ($\varepsilon = 16 c' d / y$). When $\varepsilon \le 1/5$,
   $B_r = A_{r+1} - (1 + 2\varepsilon) A_r$ grows by a factor $\ge 1/(2\varepsilon)$ per step, giving
   $A_{u+1} \ge (y / (32 c' d))^u$.
5. **Rankin's trick ($\sigma = 1/2$) & Chebyshev bound**: Elementary Euler-product domination
   $\Psi(X, y) \le \sqrt{X} \prod_{p \le y} (1 - p^{-1/2})^{-1}$ combined with dyadic summation of
   Chebyshev's $\theta(x) \le (\log 4) x$ gives $A_{u+1} \le (2 e^{400} \log n)^u$.
6. **Conclusion**: Comparing the upper and lower bounds on $A_{u+1}$ forces
   $c \ge C_0 \log n / \log \log n$ for all sufficiently large $n$, establishing `van_doorn_lower`
   and hence `ersu_lower` with $c = 1/2$.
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

/-! ### Step 1: Admissibility basics -/

private lemma exists_multiple_in_window (a M start : ℕ) (ha : 0 < a) (haM : a ≤ M) :
    ∃ b ∈ window start M, a ∣ b := by
  let r := start % a
  let b := start + (a - r)
  have hr : r < a := Nat.mod_lt start ha
  have heq : start % a + a * (start / a) = start := by
    simpa [Nat.mul_comm] using Nat.mod_add_div start a
  have hbdiv : b = a * (start / a + 1) := by
    have haux : b = a * (start / a) + a := by
      dsimp [b, r]
      omega
    calc
      b = a * (start / a) + a := haux
      _ = a * (start / a + 1) := by ring
  refine ⟨b, ?_, ⟨start / a + 1, hbdiv⟩⟩
  simp only [window, Finset.mem_Icc]
  dsimp [b]
  omega

private lemma isAdmissible_self (n : ℕ) : IsAdmissible n (n : ℝ) := by
  intro A hcard htwo start length hlen
  by_cases hn : n = 0
  · subst hn
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    subst hA
    exact ⟨id, by simp, by simp⟩
  · have hA_nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
    set M := A.sup id
    have hM_pos : 0 < M := by
      obtain ⟨a, ha⟩ := hA_nonempty
      have h2 : 2 ≤ a := htwo a ha
      have haM : a ≤ M := Finset.le_sup (f := id) ha
      omega
    have hlen_nat : n * M ≤ length := by
      have : ((n * M : ℕ) : ℝ) ≤ (length : ℝ) := by
        simpa [Nat.cast_mul] using hlen
      exact Nat.cast_le.mp this
    let e := A.orderIsoOfFin hcard
    have hpick : ∀ i : Fin n, ∃ b ∈ window (start + i.1 * M) M, (e i : ℕ) ∣ b := by
      intro i
      have haA : (e i : ℕ) ∈ A := (e i).2
      have h2 : 2 ≤ (e i : ℕ) := htwo _ haA
      have haM : (e i : ℕ) ≤ M := Finset.le_sup (f := id) haA
      exact exists_multiple_in_window (e i : ℕ) M (start + i.1 * M) (by omega) haM
    choose g hg_mem hg_dvd using hpick
    let choice : ℕ → ℕ := fun a =>
      if ha : a ∈ A then g (e.symm ⟨a, ha⟩) else 0
    refine ⟨choice, ?_, ?_⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : a₁ ∈ A := ha₁
      have h2 : a₂ ∈ A := ha₂
      dsimp [choice] at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      set i₁ := e.symm ⟨a₁, h1⟩
      set i₂ := e.symm ⟨a₂, h2⟩
      have hm1 := hg_mem i₁
      have hm2 := hg_mem i₂
      simp only [window, Finset.mem_Icc] at hm1 hm2
      have hi : i₁ = i₂ := by
        by_contra hne
        have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hle : (i₁.1 + 1) * M ≤ i₂.1 * M :=
            Nat.mul_le_mul_right M hlt
          nlinarith
        · have hle : (i₂.1 + 1) * M ≤ i₁.1 * M :=
            Nat.mul_le_mul_right M hgt
          nlinarith
      have : (⟨a₁, h1⟩ : A) = ⟨a₂, h2⟩ := e.symm.injective hi
      exact congrArg Subtype.val this
    · intro a ha
      dsimp [choice]
      simp only [ha, ↓reduceDIte]
      set i := e.symm ⟨a, ha⟩
      have hm := hg_mem i
      have hd := hg_dvd i
      have hei : (e i : ℕ) = a := by
        have := e.apply_symm_apply ⟨a, ha⟩
        exact congrArg Subtype.val this
      rw [hei] at hd
      refine ⟨?_, hd⟩
      simp only [window, Finset.mem_Icc] at hm ⊢
      have hi1 : (i.1 + 1) * M ≤ n * M := Nat.mul_le_mul_right M i.2
      constructor
      · omega
      · nlinarith

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x ^ k) = (Real.sqrt x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

/-! ### Step 2: Scaling lemma -/

private lemma scaling_multiples {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : IsAdmissible n c)
    (M : ℕ) (hM2 : 2 ≤ M) (hMn : 2 * M ≤ n) :
    ∃ L : ℕ, 1 ≤ L ∧ (L : ℝ) ≤ 4 * max c 1 * (M : ℝ) ∧
      ∀ m₀ : ℕ, HasDistinctMultiples (Finset.Icc 2 M) m₀ L := by
  set c' : ℝ := max c 1
  have hc'1 : 1 ≤ c' := le_max_right c 1
  have hcc' : c ≤ c' := le_max_left c 1
  set L₀ : ℕ := ⌈c' * ((n + 1 : ℕ) : ℝ)⌉₊
  set t : ℕ := n / M
  have ht2 : 2 ≤ t := by
    dsimp [t]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ht_pos : 0 < t := by omega
  have htM_le : t * M ≤ n := Nat.div_mul_le_self n M
  have hn_lt : n < (t + 1) * M := by
    have h1 : n < t * M + M := Nat.lt_div_mul_add (a := n) (b := M) (by omega)
    linarith
  have hn_le_2tM : n ≤ 2 * t * M := by nlinarith
  set L : ℕ := L₀ / t
  have hhd : ∀ m₀ : ℕ, HasDistinctMultiples (Finset.Icc 2 M) m₀ L := by
    intro m₀
    let A₀ : Finset ℕ := Finset.Icc 2 (n + 1)
    have hcard : A₀.card = n := by simp [A₀]
    have htwo : ∀ a ∈ A₀, 2 ≤ a := fun a ha => (Finset.mem_Icc.mp ha).1
    have hsup : A₀.sup id ≤ n + 1 := by
      refine Finset.sup_le ?_
      intro a ha
      exact (Finset.mem_Icc.mp ha).2
    have hlen : c * ((A₀.sup id : ℕ) : ℝ) ≤ (L₀ : ℝ) := by
      have h1 : c * ((A₀.sup id : ℕ) : ℝ) ≤ c' * ((n + 1 : ℕ) : ℝ) := by
        have hsupR : ((A₀.sup id : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsup
        nlinarith
      exact h1.trans (Nat.le_ceil _)
    obtain ⟨choice, hinj, hch⟩ := hc A₀ hcard htwo (t * m₀) L₀ hlen
    refine ⟨fun a => choice (t * a) / t, ?_, ?_⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      have h1 : t * a₁ ∈ A₀ := by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁
        simp only [A₀, Finset.mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩
      have h2 : t * a₂ ∈ A₀ := by
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha₂
        simp only [A₀, Finset.mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩
      have hd1 : t ∣ choice (t * a₁) := dvd_trans (dvd_mul_right t a₁) (hch _ h1).2
      have hd2 : t ∣ choice (t * a₂) := dvd_trans (dvd_mul_right t a₂) (hch _ h2).2
      have hceq : choice (t * a₁) = choice (t * a₂) := by
        calc
          choice (t * a₁) = t * (choice (t * a₁) / t) := (Nat.mul_div_cancel' hd1).symm
          _ = t * (choice (t * a₂) / t) := by rw [heq]
          _ = choice (t * a₂) := Nat.mul_div_cancel' hd2
      have hta : t * a₁ = t * a₂ := hinj h1 h2 hceq
      exact Nat.eq_of_mul_eq_mul_left ht_pos hta
    · intro a ha
      have haI := Finset.mem_Icc.mp ha
      have hta : t * a ∈ A₀ := by
        simp only [A₀, Finset.mem_Icc]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨hmem, hdvd⟩ := hch (t * a) hta
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : choice (t * a) / t = a * q := by
        rw [hq, mul_assoc, Nat.mul_div_cancel_left _ ht_pos]
      refine ⟨?_, ⟨q, hdiv⟩⟩
      simp only [window, Finset.mem_Icc] at hmem ⊢
      have hmul : t * (choice (t * a) / t) = choice (t * a) := by
        rw [hdiv, ← mul_assoc, ← hq]
      constructor
      · by_contra hlt
        have hle : choice (t * a) / t ≤ m₀ := by omega
        have : t * (choice (t * a) / t) ≤ t * m₀ := Nat.mul_le_mul_left t hle
        omega
      · have hle : t * (choice (t * a) / t - m₀) ≤ L₀ := by
          have h1 : m₀ ≤ choice (t * a) / t := by
            by_contra hlt
            have : t * (choice (t * a) / t) ≤ t * m₀ := Nat.mul_le_mul_left t (by omega)
            omega
          rw [Nat.mul_sub_left_distrib, hmul]
          omega
        have hdiv_le : choice (t * a) / t - m₀ ≤ L₀ / t :=
          (Nat.le_div_iff_mul_le ht_pos).mpr (by rw [mul_comm]; exact hle)
        omega
  have hL1 : 1 ≤ L := by
    obtain ⟨choice, _, hch⟩ := hhd 0
    have h2 : 2 ∈ Finset.Icc 2 M := Finset.mem_Icc.mpr ⟨le_rfl, hM2⟩
    have hm := (hch 2 h2).1
    simp only [window, Finset.mem_Icc] at hm
    omega
  have hL_bound : (L : ℝ) ≤ 4 * c' * (M : ℝ) := by
    have hL₀_lt : (L₀ : ℝ) < c' * ((n + 1 : ℕ) : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hL₀_le : (L₀ : ℝ) ≤ 2 * c' * (n : ℝ) := by
      have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
      push_cast at hL₀_lt
      nlinarith
    have hLt : (L : ℝ) * (t : ℝ) ≤ (L₀ : ℝ) := by
      have : L * t ≤ L₀ := Nat.div_mul_le_self L₀ t
      exact_mod_cast this
    have hnR_le : (n : ℝ) ≤ 2 * (t : ℝ) * (M : ℝ) := by exact_mod_cast hn_le_2tM
    have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    have h1 : (L : ℝ) * (t : ℝ) ≤ (4 * c' * (M : ℝ)) * (t : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right h1 htR_pos
  exact ⟨L, hL1, hL_bound, hhd⟩

/-! ### Step 3: Smooth numbers and pigeonhole obstruction -/

private def smoothSet (X y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ y)

private def ψ (X y : ℕ) : ℕ := (smoothSet X y).card

private lemma mem_smoothSet {X y m : ℕ} :
    m ∈ smoothSet X y ↔ 1 ≤ m ∧ m ≤ X ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ y := by
  simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨h1, h2, fun p hpr hd => hp p ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩
  · rintro ⟨h1, h2, hp⟩
    refine ⟨⟨h1, h2⟩, fun p hpf => ?_⟩
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hpf
    exact hp p hpr hd

private lemma smoothSet_mono {X₁ X₂ y : ℕ} (h : X₁ ≤ X₂) :
    smoothSet X₁ y ⊆ smoothSet X₂ y := by
  intro m hm
  rw [mem_smoothSet] at hm ⊢
  exact ⟨hm.1, hm.2.1.trans h, hm.2.2⟩

private lemma ψ_mono {X₁ X₂ y : ℕ} (h : X₁ ≤ X₂) : ψ X₁ y ≤ ψ X₂ y :=
  Finset.card_le_card (smoothSet_mono h)

private lemma ψ_one (y : ℕ) : ψ 1 y = 1 := by
  have : smoothSet 1 y = {1} := by
    ext m
    rw [mem_smoothSet, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2, _⟩; omega
    · rintro rfl
      refine ⟨le_rfl, le_rfl, fun p hp hd => ?_⟩
      exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  simp [ψ, this]

private lemma ψ_self (y : ℕ) : ψ y y = y := by
  have : smoothSet y y = Finset.Icc 1 y := by
    ext m
    rw [mem_smoothSet, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, fun p _ hd => ?_⟩
      exact (Nat.le_of_dvd (by omega) hd).trans h2
  simp [ψ, this]

private lemma smooth_dyadic_step {c' : ℝ} {j y L : ℕ}
    (hj : 1 ≤ j) (hy : 2 ≤ y) (hL1 : 1 ≤ L)
    (hL_bound : (L : ℝ) ≤ 4 * c' * ((2 ^ j : ℕ) : ℝ))
    (hc'y : 16 * c' ≤ (y : ℝ))
    (hhd : ∀ m₀ : ℕ, HasDistinctMultiples (Finset.Icc 2 (2 ^ j)) m₀ L) :
    (y : ℝ) * ((ψ (2 ^ j) y : ℝ) - (ψ (2 ^ (j - 1)) y : ℝ)) ≤
      16 * c' * (ψ (2 ^ (j - 1) * y) y : ℝ) := by
  set half := 2 ^ (j - 1)
  have hhalf_pos : 0 < half := by positivity
  have hM_eq : 2 ^ j = 2 * half := by
    have : j = (j - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  set E := half * y
  have h2L_le_E : 2 * L ≤ E := by
    have h1 : (2 * L : ℝ) ≤ 8 * c' * ((2 ^ j : ℕ) : ℝ) := by linarith
    have h2 : ((2 ^ j : ℕ) : ℝ) = 2 * (half : ℝ) := by exact_mod_cast hM_eq
    have h3 : (2 * L : ℝ) ≤ (E : ℝ) := by
      have hE : (E : ℝ) = (half : ℝ) * (y : ℝ) := by exact_mod_cast rfl
      rw [h2] at h1
      nlinarith
    exact_mod_cast h3
  set T := E / L
  have hT_pos : 0 < T := Nat.div_pos (by omega) hL1
  have hTL_le : T * L ≤ E := Nat.div_mul_le_self E L
  have hE_le : E ≤ 2 * T * L := by
    have hlt : E < T * L + L := Nat.lt_div_mul_add (a := E) (b := L) hL1
    nlinarith
  set S := smoothSet (2 ^ j) y \ smoothSet half y
  have hsub : smoothSet half y ⊆ smoothSet (2 ^ j) y := smoothSet_mono (by omega)
  have hScard : S.card = ψ (2 ^ j) y - ψ half y := by
    dsimp [S, ψ]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hblock : ∀ k ∈ Finset.range T,
      S.card ≤ ((smoothSet E y).filter (fun b => b ∈ window (k * L) L)).card := by
    intro k hk
    have hkT : k < T := Finset.mem_range.mp hk
    obtain ⟨choice, hinj, hch⟩ := hhd (k * L)
    have hS_sub : (S : Set ℕ) ⊆ (Finset.Icc 2 (2 ^ j) : Set ℕ) := by
      intro a ha
      simp only [Finset.mem_coe, S, Finset.mem_sdiff] at ha
      obtain ⟨h1, h2, hpr⟩ := mem_smoothSet.mp ha.1
      have hgt : half < a := by
        by_contra hle
        push Not at hle
        exact ha.2 (mem_smoothSet.mpr ⟨h1, hle, hpr⟩)
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨by omega, h2⟩
    refine Finset.card_le_card_of_injOn choice ?_ (hinj.mono hS_sub)
    intro a ha
    have haI : a ∈ Finset.Icc 2 (2 ^ j) := hS_sub ha
    obtain ⟨hmem, hdvd⟩ := hch a haI
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, hmem⟩
    simp only [Finset.mem_coe, S, Finset.mem_sdiff] at ha
    obtain ⟨ha1, _, hapr⟩ := mem_smoothSet.mp ha.1
    have hagt : half < a := by
      by_contra hle
      push Not at hle
      exact ha.2 (mem_smoothSet.mpr ⟨ha1, hle, hapr⟩)
    simp only [window, Finset.mem_Icc] at hmem
    have hb_le_E : choice a ≤ E := by
      have : (k + 1) * L ≤ T * L := Nat.mul_le_mul_right L hkT
      linarith
    obtain ⟨q, hq⟩ := hdvd
    have hq_pos : 1 ≤ q := by
      by_contra h0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hq_le_y : q ≤ y := by
      by_contra hgt
      push Not at hgt
      have : half * y < a * q := by nlinarith
      dsimp [E] at hb_le_E
      omega
    rw [mem_smoothSet]
    refine ⟨by omega, hb_le_E, fun p hp hpb => ?_⟩
    rw [hq] at hpb
    rcases hp.dvd_mul.mp hpb with hpa | hpq
    · exact hapr p hp hpa
    · exact (Nat.le_of_dvd (by omega) hpq).trans hq_le_y
  have hsum_le : T * S.card ≤ ψ E y := by
    calc
      T * S.card = ∑ _k ∈ Finset.range T, S.card := by simp
      _ ≤ ∑ k ∈ Finset.range T,
            ((smoothSet E y).filter (fun b => b ∈ window (k * L) L)).card :=
        Finset.sum_le_sum hblock
      _ = ((Finset.range T).biUnion
            (fun k => (smoothSet E y).filter (fun b => b ∈ window (k * L) L))).card := by
        symm
        refine Finset.card_biUnion ?_
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro b hb₁ hb₂
        have hm1 := (Finset.mem_filter.mp hb₁).2
        have hm2 := (Finset.mem_filter.mp hb₂).2
        simp only [window, Finset.mem_Icc] at hm1 hm2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁ + 1) * L ≤ k₂ * L := Nat.mul_le_mul_right L hlt
          nlinarith
        · have : (k₂ + 1) * L ≤ k₁ * L := Nat.mul_le_mul_right L hgt
          nlinarith
      _ ≤ (smoothSet E y).card := by
        refine Finset.card_le_card ?_
        intro b hb
        obtain ⟨k, _, hbk⟩ := Finset.mem_biUnion.mp hb
        exact (Finset.mem_filter.mp hbk).1
  have hdiff_cast : (S.card : ℝ) = (ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ) := by
    rw [hScard, Nat.cast_sub (ψ_mono (by omega))]
  have hsumR : (T : ℝ) * ((ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ)) ≤ (ψ E y : ℝ) := by
    rw [← hdiff_cast]
    exact_mod_cast hsum_le
  have hdiff_nn : 0 ≤ (ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ) := by
    rw [← hdiff_cast]
    exact Nat.cast_nonneg _
  have hER : (E : ℝ) ≤ 2 * (T : ℝ) * (L : ℝ) := by exact_mod_cast hE_le
  have hL_half : (L : ℝ) ≤ 8 * c' * (half : ℝ) := by
    have h2 : ((2 ^ j : ℕ) : ℝ) = 2 * (half : ℝ) := by exact_mod_cast hM_eq
    rw [h2] at hL_bound
    linarith
  have hE_cast : (E : ℝ) = (half : ℝ) * (y : ℝ) := by exact_mod_cast rfl
  have hhalfR_pos : (0 : ℝ) < (half : ℝ) := Nat.cast_pos.mpr hhalf_pos
  have hmain : (half : ℝ) * ((y : ℝ) * ((ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ))) ≤
      (half : ℝ) * (16 * c' * (ψ E y : ℝ)) := by
    calc
      (half : ℝ) * ((y : ℝ) * ((ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ)))
          = (E : ℝ) * ((ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ)) := by rw [hE_cast]; ring
      _ ≤ (2 * (T : ℝ) * (L : ℝ)) * ((ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ)) :=
        mul_le_mul_of_nonneg_right hER hdiff_nn
      _ = 2 * (L : ℝ) * ((T : ℝ) * ((ψ (2 ^ j) y : ℝ) - (ψ half y : ℝ))) := by ring
      _ ≤ 2 * (L : ℝ) * (ψ E y : ℝ) :=
        mul_le_mul_of_nonneg_left hsumR (by positivity)
      _ ≤ 2 * (8 * c' * (half : ℝ)) * (ψ E y : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (half : ℝ) * (16 * c' * (ψ E y : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmain hhalfR_pos

/-! ### Step 4: Grouping by powers of `y = 2^d` and recurrence acceleration -/

private lemma smooth_recurrence_lower {n : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : IsAdmissible n c)
    {d u : ℕ} (hd : 2 ≤ d) (hyu : 2 * (2 ^ d) ^ u ≤ n)
    (hε5 : 16 * max c 1 * (d : ℝ) / ((2 ^ d : ℕ) : ℝ) ≤ 1 / 5) :
    (((2 ^ d : ℕ) : ℝ) / (32 * max c 1 * (d : ℝ))) ^ u ≤
      (ψ ((2 ^ d) ^ (u + 1)) (2 ^ d) : ℝ) := by
  set c' := max c 1
  have hc'1 : 1 ≤ c' := le_max_right c 1
  have hc'pos : 0 < c' := by linarith
  set y := 2 ^ d
  have hy4 : 4 ≤ y := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  set ε : ℝ := 16 * c' * (d : ℝ) / (y : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hc'y : 16 * c' ≤ (y : ℝ) := by
    have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have h1 : 16 * c' * (d : ℝ) ≤ (1 / 5) * (y : ℝ) := (div_le_iff₀ hy_pos).mp hε5
    nlinarith
  set A : ℕ → ℝ := fun r => (ψ (y ^ r) y : ℝ)
  have hrec : ∀ r < u, A (r + 1) - A r ≤ ε * A (r + 2) := by
    intro r hr
    have hstep : ∀ i ∈ Finset.range d,
        (y : ℝ) * ((ψ (2 ^ (r * d + i + 1)) y : ℝ) - (ψ (2 ^ (r * d + i)) y : ℝ)) ≤
          16 * c' * A (r + 2) := by
      intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      set j := r * d + i + 1
      have hj1 : 1 ≤ j := by omega
      have hM2 : 2 ≤ 2 ^ j := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
      have hju : j ≤ u * d := by
        have h1 : (r + 1) * d ≤ u * d := Nat.mul_le_mul_right d hr
        dsimp [j]
        nlinarith
      have h2M : 2 * 2 ^ j ≤ n := by
        have hpow : 2 ^ j ≤ y ^ u := by
          calc
            2 ^ j ≤ 2 ^ (u * d) := Nat.pow_le_pow_right (by omega) hju
            _ = (2 ^ d) ^ u := by rw [← pow_mul, mul_comm]
        omega
      obtain ⟨L, hL1, hL_bound, hhd⟩ := scaling_multiples hn hc (2 ^ j) hM2 h2M
      have hdy := smooth_dyadic_step hj1 (by omega) hL1 hL_bound hc'y hhd
      have hj_sub : j - 1 = r * d + i := by omega
      rw [hj_sub] at hdy
      have hle_exp : 2 ^ (r * d + i) * y ≤ y ^ (r + 2) := by
        have h1 : r * d + i ≤ (r + 1) * d := by nlinarith
        have h2 : 2 ^ (r * d + i) ≤ y ^ (r + 1) := by
          calc
            2 ^ (r * d + i) ≤ 2 ^ ((r + 1) * d) := Nat.pow_le_pow_right (by omega) h1
            _ = (2 ^ d) ^ (r + 1) := by rw [← pow_mul, mul_comm]
        calc
          2 ^ (r * d + i) * y ≤ y ^ (r + 1) * y := Nat.mul_le_mul_right y h2
          _ = y ^ (r + 2) := by rw [← pow_succ]
      have hψ_le : (ψ (2 ^ (r * d + i) * y) y : ℝ) ≤ A (r + 2) := by
        dsimp [A]
        exact_mod_cast ψ_mono hle_exp
      nlinarith
    have hsum := Finset.sum_le_sum hstep
    have hlhs : ∑ i ∈ Finset.range d,
        (y : ℝ) * ((ψ (2 ^ (r * d + i + 1)) y : ℝ) - (ψ (2 ^ (r * d + i)) y : ℝ)) =
        (y : ℝ) * (A (r + 1) - A r) := by
      rw [← Finset.mul_sum]
      congr 1
      have htel := Finset.sum_range_sub (fun i => (ψ (2 ^ (r * d + i)) y : ℝ)) d
      have h1 : 2 ^ (r * d + d) = y ^ (r + 1) := by
        rw [show r * d + d = d * (r + 1) by ring, pow_mul]
      have h0 : 2 ^ (r * d) = y ^ r := by
        rw [mul_comm, pow_mul]
      have htel' : ∑ i ∈ Finset.range d,
          ((ψ (2 ^ (r * d + i + 1)) y : ℝ) - (ψ (2 ^ (r * d + i)) y : ℝ)) =
          (ψ (2 ^ (r * d + d)) y : ℝ) - (ψ (2 ^ (r * d)) y : ℝ) := by
        simpa [add_assoc] using htel
      rw [htel', h1, h0]
    rw [hlhs] at hsum
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hgoal : (y : ℝ) * (A (r + 1) - A r) ≤ (y : ℝ) * (ε * A (r + 2)) := by
      have : (y : ℝ) * ε = 16 * c' * (d : ℝ) := by
        dsimp [ε]
        field_simp
      calc
        (y : ℝ) * (A (r + 1) - A r) ≤ (d : ℝ) * (16 * c' * A (r + 2)) := hsum
        _ = (16 * c' * (d : ℝ)) * A (r + 2) := by ring
        _ = (y : ℝ) * ε * A (r + 2) := by rw [this]
        _ = (y : ℝ) * (ε * A (r + 2)) := by ring
    exact le_of_mul_le_mul_left hgoal hy_pos
  set α : ℝ := 1 + 2 * ε
  set B : ℕ → ℝ := fun r => A (r + 1) - α * A r
  have hB0 : 1 ≤ B 0 := by
    have hA0 : A 0 = 1 := by simp [A, ψ_one]
    have hA1 : A 1 = (y : ℝ) := by simp [A, ψ_self]
    have hy4R : (4 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy4
    dsimp [B, α]
    rw [hA0, hA1]
    nlinarith
  have hB_grow : ∀ r ≤ u, (1 / (2 * ε)) ^ r ≤ B r := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa using hB0
    | succ r ih =>
      intro hru
      have hr : r < u := by omega
      have hBr : (1 / (2 * ε)) ^ r ≤ B r := ih (by omega)
      have hBr_nn : 0 ≤ B r := le_trans (by positivity) hBr
      have hAr1_nn : 0 ≤ A (r + 1) := Nat.cast_nonneg _
      have h1 := hrec r hr
      have hα_pos : 0 < α := by dsimp [α]; linarith
      have hα_le2 : α ≤ 2 := by dsimp [α]; linarith
      have hα_alg : 1 ≤ α - ε * α ^ 2 := by
        dsimp [α]
        nlinarith [sq_nonneg ε]
      have hstep1 : B r ≤ ε * α * B (r + 1) := by
        dsimp [B]
        have hmul : α * (A (r + 1) - A r) ≤ α * (ε * A (r + 2)) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hα_pos)
        nlinarith
      have hBr1_nn : 0 ≤ B (r + 1) := by
        by_contra hlt
        push Not at hlt
        have hneg : ε * α * B (r + 1) < 0 := mul_neg_of_pos_of_neg (mul_pos hε_pos hα_pos) hlt
        linarith
      have hstep2 : B r ≤ 2 * ε * B (r + 1) := by
        nlinarith
      have hstep3 : (1 / (2 * ε)) * B r ≤ B (r + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      calc
        (1 / (2 * ε)) ^ (r + 1) = (1 / (2 * ε)) * (1 / (2 * ε)) ^ r := by rw [pow_succ']
        _ ≤ (1 / (2 * ε)) * B r := mul_le_mul_of_nonneg_left hBr (by positivity)
        _ ≤ B (r + 1) := hstep3
  have hBu : (1 / (2 * ε)) ^ u ≤ B u := hB_grow u le_rfl
  have hBu_le : B u ≤ A (u + 1) := by
    dsimp [B, α]
    have hAu_nn : 0 ≤ A u := Nat.cast_nonneg _
    nlinarith
  have hfrac : 1 / (2 * ε) = (y : ℝ) / (32 * c' * (d : ℝ)) := by
    dsimp [ε]
    field_simp
    ring
  rw [← hfrac]
  exact hBu.trans hBu_le

/-! ### Step 5: Rankin's trick (`σ = 1/2`) and Chebyshev prime sum bound -/

private lemma sqrt_factorization_prod {y m : ℕ} (hm : m ∈ smoothSet m y) :
    (Real.sqrt (m : ℝ))⁻¹ =
      ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
        ((Real.sqrt (p : ℝ))⁻¹) ^ (m.factorization p) := by
  set P := (Finset.Icc 1 y).filter Nat.Prime
  obtain ⟨hm1, _, hpr⟩ := mem_smoothSet.mp hm
  have hm0 : m ≠ 0 := by omega
  have hsupp : m.factorization.support ⊆ P := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.1.one_lt.le, hpr p hp.1 hp.2.1⟩, hp.1⟩
  have hprod_nat : ∏ p ∈ P, p ^ (m.factorization p) = m := by
    have h1 := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod] at h1
    rw [← Finset.prod_subset hsupp]
    · exact h1
    · intro p _ hp
      have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [this]
  have hsqrt_prod : Real.sqrt (m : ℝ) =
      ∏ p ∈ P, (Real.sqrt (p : ℝ)) ^ (m.factorization p) := by
    have hm_cast : (m : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (m.factorization p)) := by
      conv_lhs => rw [← hprod_nat]
      push_cast
      rfl
    rw [hm_cast]
    have hgen : ∀ s : Finset ℕ,
        Real.sqrt (∏ p ∈ s, (p : ℝ) ^ (m.factorization p)) =
          ∏ p ∈ s, (Real.sqrt (p : ℝ)) ^ (m.factorization p) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih =>
        rw [Finset.prod_cons, Finset.prod_cons,
          Real.sqrt_mul (by positivity), ih, sqrt_pow_eq (Nat.cast_nonneg a)]
    exact hgen P
  rw [hsqrt_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [inv_pow]

private lemma rankin_upper (X y : ℕ) :
    (ψ X y : ℝ) ≤ Real.sqrt (X : ℝ) *
      ∏ p ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
  set P := (Finset.Icc 1 y).filter Nat.Prime
  have h1 : (ψ X y : ℝ) ≤ Real.sqrt (X : ℝ) * ∑ m ∈ smoothSet X y, (Real.sqrt (m : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    have hcard : (ψ X y : ℝ) = ∑ _m ∈ smoothSet X y, (1 : ℝ) := by simp [ψ]
    rw [hcard]
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hm1, hmX, _⟩ := mem_smoothSet.mp hm
    have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
    have hsq_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (X : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hmX)
    rw [← div_eq_mul_inv, one_le_div hsq_pos]
    exact hsq_le
  set K := X + 1
  let Φ : ℕ → (P → Fin K) := fun m p =>
    ⟨min (m.factorization p.1) X, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hΦ_eq : ∀ m ∈ smoothSet X y, ∀ p : P, (Φ m p : ℕ) = m.factorization p.1 := by
    intro m hm p
    obtain ⟨hm1, hmX, _⟩ := mem_smoothSet.mp hm
    have hfac_le : m.factorization p.1 ≤ X := by
      have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
      have hpow : p.1 ^ (m.factorization p.1) ≤ m :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1)
      have h2pow : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
      have hle : 2 ^ (m.factorization p.1) ≤ p.1 ^ (m.factorization p.1) :=
        Nat.pow_le_pow_left hp2 _
      omega
    exact min_eq_left hfac_le
  have hΦ_inj : Set.InjOn Φ (smoothSet X y : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    obtain ⟨hm1, _, hpr1⟩ := mem_smoothSet.mp hm₁
    obtain ⟨hm2, _, hpr2⟩ := mem_smoothSet.mp hm₂
    have hm1_ne : m₁ ≠ 0 := by omega
    have hm2_ne : m₂ ≠ 0 := by omega
    apply Nat.factorization_inj hm1_ne hm2_ne
    ext p
    by_cases hp : p ∈ P
    · have := congrArg (fun f => (f ⟨p, hp⟩ : ℕ)) heq
      rw [hΦ_eq m₁ hm₁ ⟨p, hp⟩, hΦ_eq m₂ hm₂ ⟨p, hp⟩] at this
      exact this
    · have h01 : m₁.factorization p = 0 := by
        by_contra hne
        have hpf : p ∈ m₁.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hpf
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hpr1 p hpr hd⟩, hpr⟩)
      have h02 : m₂.factorization p = 0 := by
        by_contra hne
        have hpf : p ∈ m₂.primeFactors := by
          rw [← Nat.support_factorization]
          exact Finsupp.mem_support_iff.mpr hne
        obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hpf
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hpr2 p hpr hd⟩, hpr⟩)
      rw [h01, h02]
  have hsum_le : ∑ m ∈ smoothSet X y, (Real.sqrt (m : ℝ))⁻¹ ≤
      ∏ p ∈ P, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
    let g : (P → Fin K) → ℝ := fun f =>
      ∏ p : P, ((Real.sqrt (p.1 : ℝ))⁻¹) ^ (f p : ℕ)
    have hterm : ∀ m ∈ smoothSet X y, (Real.sqrt (m : ℝ))⁻¹ = g (Φ m) := by
      intro m hm
      obtain ⟨hm1, _, hpr⟩ := mem_smoothSet.mp hm
      have hmm : m ∈ smoothSet m y := mem_smoothSet.mpr ⟨hm1, le_rfl, hpr⟩
      rw [sqrt_factorization_prod hmm]
      dsimp [g]
      rw [← Finset.prod_attach P (fun p => ((Real.sqrt (p : ℝ))⁻¹) ^ (m.factorization p))]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [hΦ_eq m hm p]
    have hprod_attach_eq :
        ∏ p : P, ∑ k : Fin K, ((Real.sqrt (p.1 : ℝ))⁻¹) ^ (k : ℕ) =
          ∏ p ∈ P, ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k := by
      rw [← Finset.prod_attach P (fun p => ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k)]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_eq_sum_range]
    have hprod_geom :
        ∏ p ∈ P, ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k ≤
          ∏ p ∈ P, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
      have hpoint : ∀ p ∈ P,
          ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k ≤ (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
        intro p hp
        have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
        set r : ℝ := (Real.sqrt (p : ℝ))⁻¹
        have hr_nn : 0 ≤ r := by positivity
        have hr_lt : r < 1 := by
          dsimp [r]
          rw [inv_lt_one_iff₀]
          right
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ < Real.sqrt (p : ℝ) := Real.sqrt_lt_sqrt (by norm_num) this
        have hgeom : ∑ k ∈ Finset.range K, r ^ k = (1 - r ^ K) / (1 - r) := by
          rw [geom_sum_eq (ne_of_lt hr_lt)]
          have h1 : r - 1 ≠ 0 := by linarith
          have h2 : 1 - r ≠ 0 := by linarith
          field_simp [h1, h2]
          ring
        rw [hgeom, inv_eq_one_div]
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        have : 0 ≤ r ^ K := pow_nonneg hr_nn K
        linarith
      have hgen : ∀ s : Finset ℕ,
          (∀ p ∈ s, ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k ≤
            (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹) →
          ∏ p ∈ s, ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k ≤
            ∏ p ∈ s, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; simp
        | cons p s hps ih =>
          intro hs
          rw [Finset.prod_cons, Finset.prod_cons]
          have hp_le := hs p (Finset.mem_cons_self p s)
          have hs_le := ih (fun q hq => hs q (Finset.mem_cons_of_mem hq))
          have hp_nn : 0 ≤ ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k := by positivity
          have hs_nn : 0 ≤ ∏ q ∈ s, ∑ k ∈ Finset.range K, ((Real.sqrt (q : ℝ))⁻¹) ^ k :=
            Finset.prod_nonneg fun q _ => by positivity
          exact mul_le_mul hp_le hs_le hs_nn (hp_nn.trans hp_le)
      exact hgen P hpoint
    calc
      ∑ m ∈ smoothSet X y, (Real.sqrt (m : ℝ))⁻¹
          = ∑ m ∈ smoothSet X y, g (Φ m) := Finset.sum_congr rfl hterm
      _ = ∑ f ∈ (smoothSet X y).image Φ, g f := (Finset.sum_image hΦ_inj).symm
      _ ≤ ∑ f : P → Fin K, g f := by
        refine Finset.sum_le_univ_sum_of_nonneg fun f => ?_
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = ∏ p : P, ∑ k : Fin K, ((Real.sqrt (p.1 : ℝ))⁻¹) ^ (k : ℕ) := by
        dsimp [g]
        exact (Fintype.prod_sum (fun (p : P) (k : Fin K) => ((Real.sqrt (p.1 : ℝ))⁻¹) ^ (k : ℕ))).symm
      _ = ∏ p ∈ P, ∑ k ∈ Finset.range K, ((Real.sqrt (p : ℝ))⁻¹) ^ k := hprod_attach_eq
      _ ≤ ∏ p ∈ P, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := hprod_geom
  exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _))

private lemma neg_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 3 / 4) :
    -Real.log (1 - t) ≤ 4 * t := by
  have h1t : 0 < 1 - t := by linarith
  have hinv : (1 - t)⁻¹ ≤ Real.exp (4 * t) := by
    have h1 : (1 - t)⁻¹ ≤ 1 + 4 * t := by
      rw [inv_le_iff_one_le_mul₀ h1t]
      nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (4 * t)])
  have hlog : Real.log ((1 - t)⁻¹) ≤ 4 * t := by
    calc
      Real.log ((1 - t)⁻¹) ≤ Real.log (Real.exp (4 * t)) :=
        Real.log_le_log (inv_pos.mpr h1t) hinv
      _ = 4 * t := Real.log_exp _
  simpa [Real.log_inv] using hlog

private lemma dyadic_prime_inv_sqrt_sum {d : ℕ} (hd : 32 ≤ d) :
    ∑ p ∈ (Finset.Icc 1 (2 ^ d)).filter Nat.Prime, (Real.sqrt (p : ℝ))⁻¹ ≤
      50 * Real.sqrt ((2 ^ d : ℕ) : ℝ) / (d : ℝ) := by
  set P := (Finset.Icc 1 (2 ^ d)).filter Nat.Prime
  let B : ℕ → Finset ℕ := fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hcov : P ⊆ insert 2 ((Finset.Ico 1 d).biUnion B) := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hp_le⟩ := Finset.mem_Icc.mp hpI
    by_cases hp2 : p = 2
    · subst hp2
      exact Finset.mem_insert_self 2 _
    · refine Finset.mem_insert_of_mem ?_
      have hp3 : 3 ≤ p := by
        have := hpr.two_le
        omega
      have hp_lt : p < 2 ^ d := by
        rcases eq_or_lt_of_le hp_le with rfl | hlt
        · exfalso
          have h2dvd : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd
          exact hp2 this.symm
        · exact hlt
      set k := Nat.log 2 p
      have hk1 : 1 ≤ k := by
        dsimp [k]
        exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
      have hkd : k < d := by
        dsimp [k]
        exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hp_lt
      have hpow_le : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : 2 ^ k < p := by
        rcases eq_or_lt_of_le hpow_le with heq | hlt
        · exfalso
          have h2dvd : 2 ∣ p := heq ▸ dvd_pow_self 2 (by omega)
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp h2dvd
          exact hp2 this.symm
        · exact hlt
      have hp_le_next : p ≤ 2 ^ (k + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by omega) p)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpow_lt, hp_le_next⟩, hpr⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 d : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by omega) hlt
      omega
    · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by omega) hgt
      omega
  have hblock : ∀ k ≥ 1,
      ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ ≤ 4 * (Real.sqrt 2) ^ k / (k : ℝ) := by
    intro k hk
    have hcard_bound : ((B k).card : ℝ) * ((k : ℝ) * Real.log 2) ≤
        4 * Real.log 2 * ((2 ^ k : ℕ) : ℝ) := by
      have h1 : ((B k).card : ℝ) * ((k : ℝ) * Real.log 2) ≤ ∑ p ∈ B k, Real.log (p : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt : (2 ^ k : ℕ) < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hlog_eq : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
          push_cast
          exact Real.log_pow 2 k
        rw [← hlog_eq]
        exact Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hgt)
      have h2 : ∑ p ∈ B k, Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => Real.log_nonneg (by
          have h1p : 1 ≤ p := (Nat.prime_of_mem_primesLE hp).one_le
          exact_mod_cast h1p))
        intro p hp
        obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hpI).2, hpr⟩
      have h3 : Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) ≤
          4 * Real.log 2 * ((2 ^ k : ℕ) : ℝ) := by
        have h3a := Chebyshev.theta_le_log4_mul_x (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by positivity)
        have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]
          norm_num
        have hpow1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
          rw [pow_succ]
          push_cast
          ring
        calc
          Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ)
              ≤ Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) := h3a
          _ = (2 * Real.log 2) * (2 * ((2 ^ k : ℕ) : ℝ)) := by rw [hlog4, hpow1]
          _ = 4 * Real.log 2 * ((2 ^ k : ℕ) : ℝ) := by ring
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_le : ((B k).card : ℝ) ≤ 4 * ((2 ^ k : ℕ) : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have : ((B k).card : ℝ) * (k : ℝ) * Real.log 2 ≤
          (4 * ((2 ^ k : ℕ) : ℝ)) * Real.log 2 := by linarith
      exact le_of_mul_le_mul_right this hlog2_pos
    have hsq_pow : Real.sqrt ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := by
      push_cast
      exact sqrt_pow_eq (by norm_num) k
    calc
      ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹
          ≤ ∑ _p ∈ B k, ((Real.sqrt 2) ^ k)⁻¹ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt : (2 ^ k : ℕ) < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        rw [← hsq_pow]
        refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
        exact Real.sqrt_le_sqrt (by exact_mod_cast le_of_lt hgt)
      _ = ((B k).card : ℝ) * ((Real.sqrt 2) ^ k)⁻¹ := by simp
      _ ≤ (4 * ((2 ^ k : ℕ) : ℝ) / (k : ℝ)) * ((Real.sqrt 2) ^ k)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (Real.sqrt 2) ^ k / (k : ℝ) := by
        have hsq2 : ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k * (Real.sqrt 2) ^ k := by
          rw [← hsq_pow, Real.mul_self_sqrt (by positivity)]
        rw [hsq2]
        field_simp
  have hsum_cov : ∑ p ∈ P, (Real.sqrt (p : ℝ))⁻¹ ≤
      (Real.sqrt 2)⁻¹ + ∑ k ∈ Finset.Ico 1 d, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ := by
    calc
      ∑ p ∈ P, (Real.sqrt (p : ℝ))⁻¹
          ≤ ∑ p ∈ insert 2 ((Finset.Ico 1 d).biUnion B), (Real.sqrt (p : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity)
      _ ≤ (Real.sqrt (2 : ℕ))⁻¹ + ∑ p ∈ (Finset.Ico 1 d).biUnion B, (Real.sqrt (p : ℝ))⁻¹ := by
        by_cases h2 : 2 ∈ (Finset.Ico 1 d).biUnion B
        · rw [Finset.insert_eq_of_mem h2]
          linarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 : ℕ))]
        · rw [Finset.sum_insert h2]
      _ = (Real.sqrt 2)⁻¹ + ∑ k ∈ Finset.Ico 1 d, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ := by
        rw [Finset.sum_biUnion hdisj]
        norm_num
  have hgeom_bound : ∀ m : ℕ, ∑ k ∈ Finset.range m, (Real.sqrt 2) ^ k ≤ 3 * (Real.sqrt 2) ^ m := by
    intro m
    have hsq2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
      have : (4 / 3 : ℝ) ^ 2 < 2 := by norm_num
      calc
        (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by positivity) this
    have hne : Real.sqrt 2 ≠ 1 := by linarith
    rw [geom_sum_eq hne]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (Real.sqrt_nonneg 2) m]
  set m := d / 2
  have hm1 : 1 ≤ m := by omega
  have hmd : m ≤ d := by omega
  have hsplit : ∑ k ∈ Finset.Ico 1 d, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ =
      (∑ k ∈ Finset.Ico 1 m, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹) +
      (∑ k ∈ Finset.Ico m d, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹) :=
    (Finset.sum_Ico_consecutive _ hm1 hmd).symm
  have hpart1 : ∑ k ∈ Finset.Ico 1 m, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ ≤
      12 * (Real.sqrt 2) ^ m := by
    calc
      ∑ k ∈ Finset.Ico 1 m, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹
          ≤ ∑ k ∈ Finset.Ico 1 m, 4 * (Real.sqrt 2) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hbk := hblock k hk1
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        calc
          ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ ≤ 4 * (Real.sqrt 2) ^ k / (k : ℝ) := hbk
          _ ≤ 4 * (Real.sqrt 2) ^ k / 1 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hkR
          _ = 4 * (Real.sqrt 2) ^ k := div_one _
      _ ≤ ∑ k ∈ Finset.range m, 4 * (Real.sqrt 2) ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      _ = 4 * ∑ k ∈ Finset.range m, (Real.sqrt 2) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * (3 * (Real.sqrt 2) ^ m) := by linarith [hgeom_bound m]
      _ = 12 * (Real.sqrt 2) ^ m := by ring
  have hpart2 : ∑ k ∈ Finset.Ico m d, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ ≤
      36 * (Real.sqrt 2) ^ d / (d : ℝ) := by
    have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    calc
      ∑ k ∈ Finset.Ico m d, ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹
          ≤ ∑ k ∈ Finset.Ico m d, (12 / (d : ℝ)) * (Real.sqrt 2) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkm : m ≤ k := (Finset.mem_Ico.mp hk).1
        have hk1 : 1 ≤ k := by omega
        have hbk := hblock k hk1
        have hk3 : (d : ℝ) / 3 ≤ (k : ℝ) := by
          have : d ≤ 3 * k := by omega
          have : (d : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
          linarith
        calc
          ∑ p ∈ B k, (Real.sqrt (p : ℝ))⁻¹ ≤ 4 * (Real.sqrt 2) ^ k / (k : ℝ) := hbk
          _ ≤ 4 * (Real.sqrt 2) ^ k / ((d : ℝ) / 3) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hk3
          _ = (12 / (d : ℝ)) * (Real.sqrt 2) ^ k := by field_simp; ring
      _ ≤ ∑ k ∈ Finset.range d, (12 / (d : ℝ)) * (Real.sqrt 2) ^ k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      _ = (12 / (d : ℝ)) * ∑ k ∈ Finset.range d, (Real.sqrt 2) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (12 / (d : ℝ)) * (3 * (Real.sqrt 2) ^ d) :=
        mul_le_mul_of_nonneg_left (hgeom_bound d) (by positivity)
      _ = 36 * (Real.sqrt 2) ^ d / (d : ℝ) := by ring
  have hsmall : (Real.sqrt 2)⁻¹ + 12 * (Real.sqrt 2) ^ m ≤
      14 * (Real.sqrt 2) ^ d / (d : ℝ) := by
    have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv2 : (Real.sqrt 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have h1_le_m : (1 : ℝ) ≤ (Real.sqrt 2) ^ m := by
      refine one_le_pow₀ ?_
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have hd_sub : 2 * (d / 4) ≤ d - m := by omega
    have hpow_ratio : (d : ℝ) ≤ ((2 ^ (d / 4) : ℕ) : ℝ) := by
      have hnat : d ≤ 2 ^ (d / 4) := by
        set q := d / 4
        have hq8 : 8 ≤ q := by omega
        have hdq : d ≤ 4 * q + 3 := by omega
        have haux : ∀ k ≥ 8, 4 * k + 3 ≤ 2 ^ k := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
            omega
        exact hdq.trans (haux q hq8)
      exact_mod_cast hnat
    have hsq_dm : ((2 ^ (d / 4) : ℕ) : ℝ) ≤ (Real.sqrt 2) ^ (d - m) := by
      have h1 : ((2 ^ (d / 4) : ℕ) : ℝ) = (Real.sqrt 2) ^ (2 * (d / 4)) := by
        rw [pow_mul, Real.sq_sqrt (by norm_num)]
        push_cast
        rfl
      rw [h1]
      refine pow_le_pow_right₀ ?_ hd_sub
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have hprod_dm : (Real.sqrt 2) ^ m * (Real.sqrt 2) ^ (d - m) = (Real.sqrt 2) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hmd]
    rw [le_div_iff₀ hdR_pos]
    calc
      ((Real.sqrt 2)⁻¹ + 12 * (Real.sqrt 2) ^ m) * (d : ℝ)
          ≤ (13 * (Real.sqrt 2) ^ m) * (d : ℝ) := by nlinarith
      _ ≤ (13 * (Real.sqrt 2) ^ m) * (Real.sqrt 2) ^ (d - m) :=
        mul_le_mul_of_nonneg_left (hpow_ratio.trans hsq_dm) (by positivity)
      _ = 13 * ((Real.sqrt 2) ^ m * (Real.sqrt 2) ^ (d - m)) := by ring
      _ = 13 * (Real.sqrt 2) ^ d := by rw [hprod_dm]
      _ ≤ 14 * (Real.sqrt 2) ^ d := by nlinarith [pow_nonneg (Real.sqrt_nonneg 2) d]
  have hsq_d : Real.sqrt ((2 ^ d : ℕ) : ℝ) = (Real.sqrt 2) ^ d := by
    push_cast
    exact sqrt_pow_eq (by norm_num) d
  have hsum_add : 14 * (Real.sqrt 2) ^ d / (d : ℝ) + 36 * (Real.sqrt 2) ^ d / (d : ℝ) =
      50 * (Real.sqrt 2) ^ d / (d : ℝ) := by ring
  rw [hsq_d]
  linarith

private lemma euler_prod_le {d : ℕ} (hd : 32 ≤ d) :
    ∏ p ∈ (Finset.Icc 1 (2 ^ d)).filter Nat.Prime, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤
      Real.exp (200 * Real.sqrt ((2 ^ d : ℕ) : ℝ) / (d : ℝ)) := by
  set P := (Finset.Icc 1 (2 ^ d)).filter Nat.Prime
  have hterm_pos : ∀ p ∈ P, 0 < (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
    refine inv_pos.mpr ?_
    have : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (p : ℝ) :=
          Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 1 < p))
    have : (Real.sqrt (p : ℝ))⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr this)
    linarith
  have hprod_pos : 0 < ∏ p ∈ P, (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ :=
    Finset.prod_pos hterm_pos
  rw [← Real.exp_log hprod_pos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_prod (fun p hp => ne_of_gt (hterm_pos p hp))]
  calc
    ∑ p ∈ P, Real.log ((1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹)
        = ∑ p ∈ P, -Real.log (1 - (Real.sqrt (p : ℝ))⁻¹) := by
      refine Finset.sum_congr rfl fun p _ => Real.log_inv _
    _ ≤ ∑ p ∈ P, 4 * (Real.sqrt (p : ℝ))⁻¹ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      refine neg_log_one_sub_le (by positivity) ?_
      have hsq : (4 / 3 : ℝ) ≤ Real.sqrt (p : ℝ) := by
        have : (4 / 3 : ℝ) ^ 2 ≤ (p : ℝ) := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          linarith
        calc
          (4 / 3 : ℝ) = Real.sqrt ((4 / 3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt this
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith
    _ = 4 * ∑ p ∈ P, (Real.sqrt (p : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (50 * Real.sqrt ((2 ^ d : ℕ) : ℝ) / (d : ℝ)) := by
      linarith [dyadic_prime_inv_sqrt_sum hd]
    _ = 200 * Real.sqrt ((2 ^ d : ℕ) : ℝ) / (d : ℝ) := by ring

/-! ### Step 6: Main asymptotic lower bounds -/

private lemma log_two_bounds : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor
  · have hexp1 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos (1 / 2 : ℝ)) hexp_half
    simpa using this
  · have : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have := Real.log_lt_log (by norm_num) this
    simpa using this

private lemma sq_log_le_div_32 {t : ℝ} (ht : (2 : ℝ) ^ 18 ≤ t) :
    32 * (Real.log t) ^ 2 ≤ t := by
  have ht_pos : 0 < t := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 18 by positivity]
  have hlog_nn : 0 ≤ Real.log t :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 18 by norm_num])
  have hsqt_ge : (512 : ℝ) ≤ Real.sqrt t := by
    have : (512 : ℝ) ^ 2 ≤ t := by
      have : (512 : ℝ) ^ 2 = (2 : ℝ) ^ 18 := by norm_num
      linarith
    calc
      (512 : ℝ) = Real.sqrt ((512 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt this
  have hlog_q : Real.log t ≤ 4 * Real.sqrt (Real.sqrt t) := by
    have h1 : Real.log (Real.sqrt (Real.sqrt t)) ≤ Real.sqrt (Real.sqrt t) :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht_pos))).trans (by linarith)
    have h2 : Real.log t = 4 * Real.log (Real.sqrt (Real.sqrt t)) := by
      rw [Real.log_sqrt (Real.sqrt_nonneg t), Real.log_sqrt (le_of_lt ht_pos)]
      ring
    linarith
  have hsq_log : (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
    have h1 : (Real.log t) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt t)) ^ 2 :=
      pow_le_pow_left₀ hlog_nn hlog_q 2
    have h2 : (4 * Real.sqrt (Real.sqrt t)) ^ 2 = 16 * Real.sqrt t := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg t)]
      norm_num
    linarith
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht_pos)
  nlinarith

private lemma c_prime_lower_from_params {n d u : ℕ} {c t : ℝ}
    (hn2 : 2 ≤ n) (hc : IsAdmissible n c)
    (hd32 : 32 ≤ d) (hu2 : 2 ≤ u)
    (ht_ge : (2 : ℝ) ^ 18 ≤ t) (hlt_pos : 0 < Real.log t)
    (hy_le : ((2 ^ d : ℕ) : ℝ) ≤ t ^ 2)
    (hy_gt : t ^ 2 / 2 < ((2 ^ d : ℕ) : ℝ))
    (hd_le : (d : ℝ) ≤ 4 * Real.log t)
    (hyu_le : 2 * (2 ^ d) ^ u ≤ n)
    (ht_lt : t < ((u : ℝ) + 2) * ((d : ℝ) * Real.log 2))
    (hlogy : (d : ℝ) * Real.log 2 ≤ 2 * Real.log t) :
    (1 / (512 * Real.exp 400)) * (t / Real.log t) ≤ max c 1 := by
  set c' : ℝ := max c 1
  set E400 : ℝ := Real.exp 400
  have hE400_pos : 0 < E400 := Real.exp_pos 400
  have hE400_ge1 : (1 : ℝ) ≤ E400 := Real.one_le_exp (by norm_num)
  have ht_pos : 0 < t := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 18 by positivity]
  have ht1 : (1 : ℝ) ≤ t := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 18 by norm_num]
  have hc'pos : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right c 1)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have ⟨hlog2_gt, hlog2_lt⟩ := log_two_bounds
  have hu2R : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
  have ht_le_2ud : t ≤ 2 * (u : ℝ) * (d : ℝ) := by nlinarith
  have hmain_bound : t / Real.log t ≤ 512 * E400 * c' := by
    by_cases hε5 : 16 * c' * (d : ℝ) / ((2 ^ d : ℕ) : ℝ) ≤ 1 / 5
    · have hlow := smooth_recurrence_lower hn2 hc (by omega) hyu_le hε5
      have hup1 := rankin_upper ((2 ^ d) ^ (u + 1)) (2 ^ d)
      have hup2 := euler_prod_le hd32
      have hsq_y : Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤ t := by
        calc
          Real.sqrt ((2 ^ d : ℕ) : ℝ) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hy_le
          _ = t := Real.sqrt_sq (le_of_lt ht_pos)
      have h200 : 200 * Real.sqrt ((2 ^ d : ℕ) : ℝ) / (d : ℝ) ≤ 400 * (u : ℝ) := by
        rw [div_le_iff₀ hd_pos]
        nlinarith
      have heuler_u : Real.exp (200 * Real.sqrt ((2 ^ d : ℕ) : ℝ) / (d : ℝ)) ≤ E400 ^ u := by
        dsimp [E400]
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.mpr (by linarith)
      have ht_le_2u : t ≤ (2 : ℝ) ^ u := by
        have h32 : 32 * (Real.log t) ^ 2 ≤ t := sq_log_le_div_32 ht_ge
        have ht_lt_4u : t < 4 * (u : ℝ) * Real.log t := by nlinarith
        have h8 : 8 * Real.log t ≤ (u : ℝ) := by nlinarith
        have hlogt_le : Real.log t ≤ (u : ℝ) * Real.log 2 := by nlinarith
        calc
          t = Real.exp (Real.log t) := (Real.exp_log ht_pos).symm
          _ ≤ Real.exp ((u : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlogt_le
          _ = (2 : ℝ) ^ u := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hsq_X : Real.sqrt (((2 ^ d) ^ (u + 1) : ℕ) : ℝ) ≤ (2 * t) ^ u := by
        have h1 : Real.sqrt (((2 ^ d) ^ (u + 1) : ℕ) : ℝ) =
            Real.sqrt ((2 ^ d : ℕ) : ℝ) * (Real.sqrt ((2 ^ d : ℕ) : ℝ)) ^ u := by
          push_cast
          rw [sqrt_pow_eq (by positivity), pow_succ']
        rw [h1, mul_pow]
        have h2 : (Real.sqrt ((2 ^ d : ℕ) : ℝ)) ^ u ≤ t ^ u :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_y u
        exact mul_le_mul (hsq_y.trans ht_le_2u) h2 (by positivity) (by positivity)
      have hprod_nn : 0 ≤ ∏ p ∈ (Finset.Icc 1 (2 ^ d)).filter Nat.Prime,
          (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := by
        refine Finset.prod_nonneg fun p hp => inv_nonneg.mpr ?_
        have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
        have : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (p : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
        have : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr this)
        linarith
      have hA_upper : (ψ ((2 ^ d) ^ (u + 1)) (2 ^ d) : ℝ) ≤ (2 * E400 * t) ^ u := by
        calc
          (ψ ((2 ^ d) ^ (u + 1)) (2 ^ d) : ℝ)
              ≤ Real.sqrt (((2 ^ d) ^ (u + 1) : ℕ) : ℝ) *
                  ∏ p ∈ (Finset.Icc 1 (2 ^ d)).filter Nat.Prime,
                    (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ := hup1
          _ ≤ (2 * t) ^ u * E400 ^ u :=
            mul_le_mul hsq_X (hup2.trans heuler_u) hprod_nn (by positivity)
          _ = (2 * E400 * t) ^ u := by
            rw [← mul_pow]; congr 1; ring
      have hbase_le : ((2 ^ d : ℕ) : ℝ) / (32 * c' * (d : ℝ)) ≤ 2 * E400 * t :=
        (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : u ≠ 0)).mp
          (hlow.trans hA_upper)
      have hdenom_pos : 0 < 32 * c' * (d : ℝ) := mul_pos (mul_pos (by norm_num) hc'pos) hd_pos
      have hmul : ((2 ^ d : ℕ) : ℝ) ≤ (2 * E400 * t) * (32 * c' * (d : ℝ)) :=
        (div_le_iff₀ hdenom_pos).mp hbase_le
      have hmul2 : ((2 ^ d : ℕ) : ℝ) ≤ 256 * E400 * c' * t * Real.log t := by
        have h1 : (2 * E400 * t) * (32 * c' * (d : ℝ)) ≤
            (2 * E400 * t) * (32 * c' * (4 * Real.log t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hd_le (by positivity)) (by positivity)
        linarith
      have h2 : t ≤ 512 * E400 * c' * Real.log t := by nlinarith
      exact (div_le_iff₀ hlt_pos).mpr (by linarith)
    · push Not at hε5
      have h1 : ((2 ^ d : ℕ) : ℝ) / 5 < 16 * c' * (d : ℝ) := by
        have := (lt_div_iff₀ hy_pos).mp hε5
        linarith
      have h2 : t ^ 2 / 10 < 64 * c' * Real.log t := by
        have : 16 * c' * (d : ℝ) ≤ 16 * c' * (4 * Real.log t) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
        linarith
      rw [div_le_iff₀ hlt_pos]
      nlinarith
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 512 * Real.exp 400)]
  dsimp [E400] at hmain_bound
  linarith

private lemma admissible_lower_of_large {n : ℕ} {c : ℝ}
    (hn4 : 4 ≤ n)
    (hlog_ge : (2 : ℝ) ^ 18 ≤ Real.log (n : ℝ))
    (hloglog_ge : (2 : ℝ) ≤ Real.log (Real.log (n : ℝ)))
    (hratio100 : 100 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)))
    (hC₀_ratio : 1 < (1 / (512 * Real.exp 400)) *
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
    (hc : IsAdmissible n c) :
    (1 / (512 * Real.exp 400)) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ c := by
  set t : ℝ := Real.log (n : ℝ)
  have ht_pos : 0 < t := by linarith [show (0 : ℝ) < (2 : ℝ) ^ 18 by positivity]
  have hlt_pos : 0 < Real.log t := by linarith
  have ⟨hlog2_gt, hlog2_lt⟩ := log_two_bounds
  let Lsq : ℕ := ⌊t ^ 2⌋₊
  have hLsq_ge : 2 ^ 36 ≤ Lsq := by
    refine Nat.le_floor ?_
    have : ((2 : ℝ) ^ 18) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hlog_ge 2
    have h236 : ((2 ^ 36 : ℕ) : ℝ) = ((2 : ℝ) ^ 18) ^ 2 := by norm_num
    linarith
  let d : ℕ := Nat.log 2 Lsq
  have hd36 : 36 ≤ d := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hLsq_ge
  have hd32 : 32 ≤ d := by omega
  have hy_le : ((2 ^ d : ℕ) : ℝ) ≤ t ^ 2 :=
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by positivity))
  have hy_gt : t ^ 2 / 2 < ((2 ^ d : ℕ) : ℝ) := by
    have h1 : Lsq < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) Lsq
    have h2 : t ^ 2 < (Lsq : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (Lsq : ℝ) + 1 ≤ ((2 ^ (d + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : ((2 ^ (d + 1) : ℕ) : ℝ) = 2 * ((2 ^ d : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith
  have hlogy : (d : ℝ) * Real.log 2 ≤ 2 * Real.log t := by
    have h1 : Real.log ((2 ^ d : ℕ) : ℝ) ≤ Real.log (t ^ 2) :=
      Real.log_le_log (by positivity) hy_le
    have h2 : Real.log ((2 ^ d : ℕ) : ℝ) = (d : ℝ) * Real.log 2 := by
      push_cast; exact Real.log_pow 2 d
    have h3 : Real.log (t ^ 2) = 2 * Real.log t := by rw [Real.log_pow]; norm_num
    linarith
  have hd_le : (d : ℝ) ≤ 4 * Real.log t := by nlinarith
  have hy_gt1 : 1 < 2 ^ d := by
    have : 2 ^ 1 < 2 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  let u : ℕ := Nat.log (2 ^ d) (n / 2)
  have hyu_le : 2 * (2 ^ d) ^ u ≤ n := by
    have h1 : (2 ^ d) ^ u ≤ n / 2 := Nat.pow_log_le_self (2 ^ d) (by omega)
    omega
  have hn_lt_yu1 : n < 2 * (2 ^ d) ^ (u + 1) := by
    have h1 : n / 2 < (2 ^ d) ^ (u + 1) := Nat.lt_pow_succ_log_self hy_gt1 (n / 2)
    omega
  have ht_lt : t < ((u : ℝ) + 2) * ((d : ℝ) * Real.log 2) := by
    have h1 : (n : ℝ) < 2 * (((2 ^ d : ℕ) : ℝ) ^ (u + 1)) := by exact_mod_cast hn_lt_yu1
    have h2 : t < Real.log (2 * ((2 ^ d : ℕ) : ℝ) ^ (u + 1)) :=
      Real.log_lt_log (by positivity) h1
    have h3 : Real.log (2 * ((2 ^ d : ℕ) : ℝ) ^ (u + 1)) =
        Real.log 2 + ((u : ℝ) + 1) * ((d : ℝ) * Real.log 2) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hly : Real.log ((2 ^ d : ℕ) : ℝ) = (d : ℝ) * Real.log 2 := by
        push_cast; exact Real.log_pow 2 d
      rw [hly]; push_cast; ring
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hu_ge2 : 2 ≤ u := by
    have h1 : 100 * Real.log t ≤ t := (le_div_iff₀ hlt_pos).mp hratio100
    have huR : (2 : ℝ) ≤ (u : ℝ) := by nlinarith
    exact_mod_cast huR
  have hc'_lower : (1 / (512 * Real.exp 400)) * (t / Real.log t) ≤ max c 1 :=
    c_prime_lower_from_params (by omega) hc hd32 hu_ge2 hlog_ge hlt_pos hy_le hy_gt hd_le
      hyu_le ht_lt hlogy
  have hc_eq : max c 1 = c := by
    apply max_eq_left
    by_contra hlt
    push Not at hlt
    have : max c 1 = 1 := max_eq_right (le_of_lt hlt)
    rw [this] at hc'_lower
    linarith
  rwa [hc_eq] at hc'_lower

private lemma eventually_f_lower :
    ∀ᶠ n : ℕ in atTop,
      (1 / (512 * Real.exp 400)) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤ f n := by
  set C₀ : ℝ := 1 / (512 * Real.exp 400)
  have hC₀_pos : 0 < C₀ := by positivity
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hratio_atTop :
      Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
      have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x := by
        filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
      have hinv : Tendsto (fun x : ℝ => (Real.log x / x)⁻¹) atTop atTop :=
        Filter.Tendsto.inv_tendsto_nhdsGT_zero
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
      exact hinv.congr fun x => inv_div _ _
    exact h2.comp hlog_atTop
  filter_upwards [
    Filter.eventually_ge_atTop (4 : ℕ),
    hlog_atTop.eventually_ge_atTop ((2 : ℝ) ^ 18),
    hloglog_atTop.eventually_ge_atTop (2 : ℝ),
    hratio_atTop.eventually_ge_atTop (max (2 / C₀) 100)
  ] with n hn4 hlog_ge hloglog_ge hratio_ge
  have hratio100 : 100 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
    le_trans (le_max_right _ _) hratio_ge
  have hC₀_ratio : 1 < C₀ * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    have : 2 / C₀ ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) :=
      le_trans (le_max_left _ _) hratio_ge
    have : 2 ≤ C₀ * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
      rwa [div_le_iff₀' hC₀_pos] at this
    linarith
  have hne : {c : ℝ | IsAdmissible n c}.Nonempty := ⟨(n : ℝ), isAdmissible_self n⟩
  exact le_csInf hne fun c hc =>
    admissible_lower_of_large hn4 hlog_ge hloglog_ge hratio100 hC₀_ratio hc

/--
The lower bound here can be improved, using van Doorn's lower bound for [711] from [vD26], to
$$\frac{\log n}{\log\log n}\ll f(n).$$
-/
theorem erdos_709.variants.van_doorn_lower :
    (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) =O[atTop] f := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨512 * Real.exp 400, ?_⟩
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  filter_upwards [
    eventually_f_lower,
    hlog_atTop.eventually_ge_atTop (1 : ℝ),
    hloglog_atTop.eventually_ge_atTop (1 : ℝ)
  ] with n hfn hlog1 hloglog1
  have hratio_nn : 0 ≤ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := by positivity
  have hfn_nn : 0 ≤ f n := le_trans (by positivity) hfn
  rw [Real.norm_of_nonneg hratio_nn, Real.norm_of_nonneg hfn_nn]
  have hC_pos : 0 < 512 * Real.exp 400 := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hC_pos] at hfn
  linarith

/--
A problem of Erdős and Surányi [ErSu59], who proved
$$(\log n)^c \ll f(n) \ll n^{1/2}$$
for some constant $c>0$.

This is the lower bound.
-/
theorem erdos_709.variants.ersu_lower :
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ Real.log n ^ c) =O[atTop] f := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have h1 : (fun n : ℕ ↦ Real.log (n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_atTop : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp hlog_atTop
    filter_upwards [
      hlog_atTop.eventually_ge_atTop (4 : ℝ),
      hloglog_atTop.eventually_ge_atTop (1 : ℝ)
    ] with n hlog4 hloglog1
    set t := Real.log (n : ℝ)
    have ht_pos : 0 < t := by linarith
    have hlogt_pos : 0 < Real.log t := by linarith
    have hrpow : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
    have hlogt_le : Real.log t ≤ 2 * Real.sqrt t := by
      have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)).trans (by linarith)
      rw [Real.log_sqrt (le_of_lt ht_pos)] at h1
      linarith
    rw [hrpow, Real.norm_of_nonneg (Real.sqrt_nonneg t),
      Real.norm_of_nonneg (div_nonneg (le_of_lt ht_pos) (le_of_lt hlogt_pos))]
    rw [mul_div_assoc', le_div_iff₀ hlogt_pos]
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht_pos)
    nlinarith [Real.sqrt_nonneg t]
  exact h1.trans erdos_709.variants.van_doorn_lower

end Erdos709
