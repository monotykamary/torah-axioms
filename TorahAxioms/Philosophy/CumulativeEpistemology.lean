import TorahAxioms.Kernel

/-!
# Cumulative Epistemology, Independent vs. Correlated Evidence, Cromwell's Rule & Comparative Decision Theory

Deep mathematical formalization of the epistemic and decision-theoretic engine behind
*The Indisputable Truth* (Part 1 pp. 2–10, 65–85; Appendix pp. 195–197), cross-referenced
with Written Torah (*Deut* 4:39, *Exod* 23:2), Talmud (*Shabbat* 55a, *Pirkei Avot* 4:1,
*Chullin* 11a), and classical Jewish philosophy (Rambam, *Chovot HaLevavot*).

## Epistemic Ethos
This module gives any honest truth-seeker exact mathematical tools to weigh cumulative
arguments faithfully—honoring **both**:
1. Why genuinely independent converging clues compound multiplicatively and overcome any
   skeptical non-zero prior (*Avot* 4:1; Book pp. 7–9), **and**
2. Why correlated or logically entailed echoes must **not** be double-counted—keeping
   cumulative inquiry intellectually rigorous and calibrated to truth (*Shabbat* 55a).

## Five Core Formalizations (Pure Lean 4.34, Zero Mathlib, Zero `sorry`, Zero Custom Axioms)
1. **Exact Odds & Bayes-Factor Algebra**: exact rational odds (`ExactOdds`), Bayes factors
   (`BayesFactor`), commutativity / order-invariance (`bayes_update_comm`), chain
   associativity (`bayes_update_fold_append`), and multiplicative compounding surpassing
   any threshold (`independent_evidence_compounds`).
2. **Independent vs. Correlated Evidence (The Double-Counting Theorem)**: exact finite
   weighted sample-space justification showing logically entailed echoes have conditional
   Bayes factor `1/1`, proving `honest_update_ignores_redundant_echo` alongside
   `naive_double_counting_inflates_odds`.
3. **Cromwell's Rule & Intellectual Humility (*Avot* 4:1)**: dogmatic zero priors are
   permanently unlearnable (`zero_prior_unlearnable`), whereas any open-minded non-zero
   prior is always learnable to arbitrary confidence (`positive_prior_always_learnable`).
4. **Multi-Hypothesis Comparative Decision Theory**: `n`-state expected utility
   (`expectedUtility`), strict dominance (`strict_dominance_wins`), exact reduction from
   `n` states to the 2-state asymmetric-stakes rule after rival elimination
   (`elimination_reduces_to_binary`), and probability-free minimax regret
   (`minimax_regret_asymmetry`).
5. **Truth-Seeking Convergence Under Calibration**: monotonic rise of truth, monotonic
   decline of falsehood, and eventual arbitrary-margin separation from any open-minded
   prior (`calibrated_convergence_separates_any_priors`).
-/

namespace TorahAxioms.Philosophy.CumulativeEpistemology

open TorahAxioms

/-!
===============================================================================
## Internal Elementary `Nat` Arithmetic Helpers (Zero Mathlib)
===============================================================================
-/

private theorem pow_pos_of_pos {a : Nat} (ha : a > 0) (k : Nat) : a ^ k > 0 := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih ha

private theorem pow_le_pow_left_nat {a b : Nat} (hab : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hab

/-- Elementary exact `Nat` Bernoulli inequality:
`(s + k) * s ^ k ≤ s * (s + 1) ^ k` for all `s, k : Nat`. -/
private theorem bernoulli_nat (s k : Nat) : (s + k) * s ^ k ≤ s * (s + 1) ^ k := by
  induction k with
  | zero =>
    simp
  | succ n ih =>
    have hmul : (s + n) * s ^ n * (s + 1) ≤ s * (s + 1) ^ n * (s + 1) :=
      Nat.mul_le_mul_right (s + 1) ih
    have hrhs : s * (s + 1) ^ n * (s + 1) = s * (s + 1) ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    have hcoeff : (s + (n + 1)) * s ≤ (s + n) * (s + 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    have hlhs1 : (s + (n + 1)) * s ^ (n + 1) = (s + (n + 1)) * s * s ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm (s ^ n) s, ← Nat.mul_assoc]
    have hlhs2 : (s + n) * (s + 1) * s ^ n = (s + n) * s ^ n * (s + 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm (s + 1) (s ^ n), ← Nat.mul_assoc]
    have hstep : (s + (n + 1)) * s ^ (n + 1) ≤ (s + n) * s ^ n * (s + 1) := by
      rw [hlhs1, ← hlhs2]
      exact Nat.mul_le_mul_right (s ^ n) hcoeff
    rw [hrhs] at hmul
    exact Nat.le_trans hstep hmul

/-- For any rational growth ratio `r / s > 1` (`s > 0`, `s < r`) and any target multiplier `B`,
every exponent `k ≥ B * s` satisfies `B * s ^ k < r ^ k`. -/
private theorem pow_ratio_surpasses {r s : Nat} (hs : s > 0) (hfav : s < r) (B k : Nat)
    (hk : B * s ≤ k) :
    B * s ^ k < r ^ k := by
  have hsr : s + 1 ≤ r := hfav
  have hpow : (s + 1) ^ k ≤ r ^ k := pow_le_pow_left_nat hsr k
  have hbern : (s + k) * s ^ k ≤ s * (s + 1) ^ k := bernoulli_nat s k
  have h1 : (s + B * s) * s ^ k ≤ (s + k) * s ^ k :=
    Nat.mul_le_mul_right (s ^ k) (Nat.add_le_add_left hk s)
  have h2 : s * (s + 1) ^ k ≤ s * r ^ k := Nat.mul_le_mul_left s hpow
  have hchain : (s + B * s) * s ^ k ≤ s * r ^ k := Nat.le_trans (Nat.le_trans h1 hbern) h2
  have hfactor : (s + B * s) * s ^ k = s * ((B + 1) * s ^ k) := by
    have hsum : s + B * s = s * (B + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B s]
      omega
    rw [hsum, Nat.mul_assoc]
  rw [hfactor] at hchain
  have hcancel : (B + 1) * s ^ k ≤ r ^ k := Nat.le_of_mul_le_mul_left hchain hs
  have hpos : 0 < s ^ k := pow_pos_of_pos hs k
  have hsplit : (B + 1) * s ^ k = B * s ^ k + s ^ k := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-!
===============================================================================
## Section 1: Exact Odds & Bayes-Factor Algebra
===============================================================================
Book pp. 7–9 (Possibility vs. Probability, Cumulative Evidence).
Unlike floating-point arithmetic, exact `Nat` rational odds allow zero-odds priors
(`num = 0`, needed for Cromwell's Rule) while preserving exact cross-multiplied
equivalence and ordering.
-/

section ExactOddsAlgebra

/-- Exact non-negative rational odds `num : den` (`den > 0`), representing `P(H) / P(¬H)`.
Allowing `num = 0` faithfully models dogmatic zero priors alongside open-minded priors. -/
structure ExactOdds where
  num  : Nat
  den  : Nat
  hden : den > 0
  deriving Repr

/-- Exact finite positive Bayes factor `num / den` (`num > 0`, `den > 0`), representing
the likelihood ratio `P(E | H) / P(E | ¬H)`. -/
structure BayesFactor where
  num  : Nat
  den  : Nat
  hnum : num > 0
  hden : den > 0
  deriving Repr

/-- Equivalence of exact odds as rational fractions: `a.num / a.den = b.num / b.den`. -/
def ExactOdds.equiv (a b : ExactOdds) : Prop :=
  a.num * b.den = b.num * a.den

/-- Strict ordering of exact odds: `a.num / a.den < b.num / b.den`. -/
def ExactOdds.lt (a b : ExactOdds) : Prop :=
  a.num * b.den < b.num * a.den

/-- Non-strict ordering of exact odds: `a.num / a.den ≤ b.num / b.den`. -/
def ExactOdds.le (a b : ExactOdds) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Neutral Bayes factor `1 / 1` (evidence equally likely under `H` and `¬H`). -/
def neutralBF : BayesFactor :=
  ⟨1, 1, Nat.zero_lt_one, Nat.zero_lt_one⟩

/-- A Bayes factor is *favorable* when `P(E | H) > P(E | ¬H)`. -/
def BayesFactor.IsFavorable (bf : BayesFactor) : Prop :=
  bf.den < bf.num

/-- A Bayes factor is *unfavorable* (disconfirming) when `P(E | H) < P(E | ¬H)`. -/
def BayesFactor.IsUnfavorable (bf : BayesFactor) : Prop :=
  bf.num < bf.den

/-- A Bayes factor is *neutral* when `P(E | H) = P(E | ¬H)`. -/
def BayesFactor.IsNeutral (bf : BayesFactor) : Prop :=
  bf.num = bf.den

/-- Exact target threshold odds `M : 1` (representing posterior odds of `M` to `1`). -/
def thresholdOdds (M : Nat) : ExactOdds :=
  ⟨M, 1, Nat.zero_lt_one⟩

/-- Inverse target threshold odds `1 : M` (for `M > 0`), representing posterior odds `< 1/M`. -/
def invThresholdOdds (M : Nat) (hM : M > 0) : ExactOdds :=
  ⟨1, M, hM⟩

/-- Multiply prior odds by one Bayes factor (exact Bayes' Rule in odds form). -/
def updateOdds (o : ExactOdds) (bf : BayesFactor) : ExactOdds where
  num  := o.num * bf.num
  den  := o.den * bf.den
  hden := Nat.mul_pos o.hden bf.hden

/-- Compose two independent Bayes factors by exact multiplication. -/
def composeBF (bf₁ bf₂ : BayesFactor) : BayesFactor where
  num  := bf₁.num * bf₂.num
  den  := bf₁.den * bf₂.den
  hnum := Nat.mul_pos bf₁.hnum bf₂.hnum
  hden := Nat.mul_pos bf₁.hden bf₂.hden

/-- Fold a sequence of independent Bayes factors sequentially onto prior odds. -/
def foldOdds (o : ExactOdds) (bfs : List BayesFactor) : ExactOdds :=
  bfs.foldl updateOdds o

/-- Combine a list of independent Bayes factors into a single net Bayes factor. -/
def combineBFs (bfs : List BayesFactor) : BayesFactor :=
  bfs.foldl composeBF neutralBF

/-- Exact odds scaled by `(r / s) ^ k` (`s > 0`). -/
def scaleByPow (o : ExactOdds) (r s : Nat) (hs : s > 0) (k : Nat) : ExactOdds where
  num  := o.num * r ^ k
  den  := o.den * s ^ k
  hden := Nat.mul_pos o.hden (pow_pos_of_pos hs k)

/-! ### Equivalence & Order Laws on `ExactOdds` -/

theorem ExactOdds.equiv_refl (a : ExactOdds) : a.equiv a := rfl

theorem ExactOdds.equiv_symm {a b : ExactOdds} (h : a.equiv b) : b.equiv a := h.symm

theorem ExactOdds.equiv_trans {a b c : ExactOdds} (h1 : a.equiv b) (h2 : b.equiv c) :
    a.equiv c := by
  unfold ExactOdds.equiv at *
  have hmul : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc
      a.num * c.den * b.den
          = a.num * b.den * c.den := by rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _   = b.num * a.den * c.den := by rw [h1]
      _   = b.num * c.den * a.den := by rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _   = c.num * b.den * a.den := by rw [h2]
      _   = c.num * a.den * b.den := by rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right b.hden hmul

theorem ExactOdds.lt_trans {a b c : ExactOdds} (h1 : a.lt b) (h2 : b.lt c) :
    a.lt c := by
  unfold ExactOdds.lt at *
  have hstep1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.hden
  have hstep2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.hden
  have eq1 : a.num * c.den * b.den = a.num * b.den * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have eq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have eq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [← eq1] at hstep1
  rw [← eq2] at hstep2
  rw [eq3] at hstep2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans hstep1 hstep2)

theorem ExactOdds.le_trans {a b c : ExactOdds} (h1 : a.le b) (h2 : b.le c) :
    a.le c := by
  unfold ExactOdds.le at *
  have hstep1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1
  have hstep2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2
  have eq1 : a.num * c.den * b.den = a.num * b.den * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have eq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have eq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [← eq1] at hstep1
  rw [← eq2] at hstep2
  rw [eq3] at hstep2
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep1 hstep2) b.hden

theorem ExactOdds.lt_of_lt_of_le {a b c : ExactOdds} (h1 : a.lt b) (h2 : b.le c) :
    a.lt c := by
  unfold ExactOdds.lt ExactOdds.le at *
  have hstep1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Nat.mul_lt_mul_of_pos_right h1 c.hden
  have hstep2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Nat.mul_le_mul_right a.den h2
  have eq1 : a.num * c.den * b.den = a.num * b.den * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have eq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have eq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [← eq1] at hstep1
  rw [← eq2] at hstep2
  rw [eq3] at hstep2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hstep1 hstep2)

theorem ExactOdds.lt_of_le_of_lt {a b c : ExactOdds} (h1 : a.le b) (h2 : b.lt c) :
    a.lt c := by
  unfold ExactOdds.lt ExactOdds.le at *
  have hstep1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Nat.mul_le_mul_right c.den h1
  have hstep2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Nat.mul_lt_mul_of_pos_right h2 a.hden
  have eq1 : a.num * c.den * b.den = a.num * b.den * c.den := by
    rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
  have eq2 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have eq3 : c.num * b.den * a.den = c.num * a.den * b.den := by
    rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  rw [← eq1] at hstep1
  rw [← eq2] at hstep2
  rw [eq3] at hstep2
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hstep1 hstep2)

/-- Updating respects rational equivalence of odds. -/
theorem updateOdds_respects_equiv {o₁ o₂ : ExactOdds} (h : o₁.equiv o₂) (bf : BayesFactor) :
    (updateOdds o₁ bf).equiv (updateOdds o₂ bf) := by
  unfold ExactOdds.equiv updateOdds at *
  dsimp only
  calc
    o₁.num * bf.num * (o₂.den * bf.den)
        = (o₁.num * o₂.den) * (bf.num * bf.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm bf.num o₂.den bf.den, ← Nat.mul_assoc]
    _   = (o₂.num * o₁.den) * (bf.num * bf.den) := by rw [h]
    _   = o₂.num * bf.num * (o₁.den * bf.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm o₁.den bf.num bf.den, ← Nat.mul_assoc]

/-! ### Core Algebraic Theorems of Exact Bayesian Updating -/

/-- **Order-Invariance / Commutativity of Independent Evidence (`bayes_update_comm`):**
The order in which a truth-seeker encounters two independent lines of evidence
(e.g., Cosmology before History, or History before Cosmology) leaves the final
posterior odds **strictly identical**. -/
theorem bayes_update_comm (o : ExactOdds) (bf₁ bf₂ : BayesFactor) :
    updateOdds (updateOdds o bf₁) bf₂ = updateOdds (updateOdds o bf₂) bf₁ := by
  cases o with
  | mk on od hden =>
    cases bf₁ with
    | mk n1 d1 hn1 hd1 =>
      cases bf₂ with
      | mk n2 d2 hn2 hd2 =>
        simp only [updateOdds, ExactOdds.mk.injEq]
        exact ⟨by rw [Nat.mul_assoc, Nat.mul_comm n1 n2, ← Nat.mul_assoc],
               by rw [Nat.mul_assoc, Nat.mul_comm d1 d2, ← Nat.mul_assoc]⟩

/-- Equivalence form of `bayes_update_comm`. -/
theorem bayes_update_comm_equiv (o : ExactOdds) (bf₁ bf₂ : BayesFactor) :
    (updateOdds (updateOdds o bf₁) bf₂).equiv (updateOdds (updateOdds o bf₂) bf₁) := by
  rw [bayes_update_comm]
  exact ExactOdds.equiv_refl _

/-- **Associativity / Chain Composition (`bayes_update_fold_append`):**
Splitting a cumulative case into Part A (`bfs₁`) and Part B (`bfs₂`) and updating
Part B onto the posterior of Part A yields the **exact same posterior** as updating
over the concatenated case `bfs₁ ++ bfs₂`. -/
theorem bayes_update_fold_append (o : ExactOdds) (bfs₁ bfs₂ : List BayesFactor) :
    foldOdds o (bfs₁ ++ bfs₂) = foldOdds (foldOdds o bfs₁) bfs₂ := by
  unfold foldOdds
  exact List.foldl_append

/-- Sequential updating by `bf₁` then `bf₂` equals a single update by `composeBF bf₁ bf₂`. -/
theorem updateOdds_composeBF (o : ExactOdds) (bf₁ bf₂ : BayesFactor) :
    updateOdds (updateOdds o bf₁) bf₂ = updateOdds o (composeBF bf₁ bf₂) := by
  simp only [updateOdds, composeBF, ExactOdds.mk.injEq]
  exact ⟨Nat.mul_assoc _ _ _, Nat.mul_assoc _ _ _⟩

/-- Folding an entire list of independent clues equals a single update by their combined Bayes factor. -/
theorem foldOdds_eq_update_combineBFs (o : ExactOdds) (bfs : List BayesFactor) :
    foldOdds o bfs = updateOdds o (combineBFs bfs) := by
  have hgen : ∀ (o : ExactOdds) (acc : BayesFactor) (xs : List BayesFactor),
      xs.foldl updateOdds (updateOdds o acc) = updateOdds o (xs.foldl composeBF acc) := by
    intro o acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons bf rest ih =>
      simp only [List.foldl]
      rw [updateOdds_composeBF, ih (composeBF acc bf)]
  have hneut : updateOdds o neutralBF = o := by
    cases o
    simp [updateOdds, neutralBF]
  unfold foldOdds combineBFs
  have h := hgen o neutralBF bfs
  rw [hneut] at h
  exact h

/-- **Exact Multiplicative Lower Bound for Independent Clues:**
If every clue `bf` in `bfs` has Bayes factor at least `r / s` (`r * bf.den ≤ bf.num * s`, `s > 0`),
then folding `bfs` onto `o` produces posterior odds at least `o * (r / s)^bfs.length`. -/
theorem independent_evidence_compounds_bound
    (o : ExactOdds) (r s : Nat) (hs : s > 0) (bfs : List BayesFactor)
    (hmin : ∀ bf ∈ bfs, r * bf.den ≤ bf.num * s) :
    (scaleByPow o r s hs bfs.length).le (foldOdds o bfs) := by
  induction bfs generalizing o with
  | nil =>
    simp only [List.length_nil, foldOdds, List.foldl, scaleByPow, ExactOdds.le, Nat.pow_zero,
      Nat.mul_one]
    exact Nat.le_refl _
  | cons bf rest ih =>
    simp only [List.length_cons, foldOdds, List.foldl]
    have hbf : r * bf.den ≤ bf.num * s := hmin bf (List.Mem.head rest)
    have hrest : ∀ b ∈ rest, r * b.den ≤ b.num * s :=
      fun b hb => hmin b (List.Mem.tail bf hb)
    have htail := ih (updateOdds o bf) hrest
    have hstep : (scaleByPow o r s hs (rest.length + 1)).le
        (scaleByPow (updateOdds o bf) r s hs rest.length) := by
      unfold ExactOdds.le scaleByPow updateOdds
      dsimp only
      have hlhs : o.num * r ^ (rest.length + 1) * (o.den * bf.den * s ^ rest.length) =
          (o.num * o.den * r ^ rest.length * s ^ rest.length) * (r * bf.den) := by
        rw [Nat.pow_succ]
        -- Reorder both products to the same canonical tree
        calc
          o.num * (r ^ rest.length * r) * (o.den * bf.den * s ^ rest.length)
              = o.num * r ^ rest.length * r * (o.den * s ^ rest.length * bf.den) := by
                  rw [← Nat.mul_assoc o.num, Nat.mul_assoc o.den bf.den,
                      Nat.mul_comm bf.den (s ^ rest.length), ← Nat.mul_assoc o.den]
          _   = (o.num * r ^ rest.length * (o.den * s ^ rest.length)) * (r * bf.den) := by
                  rw [Nat.mul_assoc (o.num * r ^ rest.length) r,
                      Nat.mul_left_comm r (o.den * s ^ rest.length) bf.den, ← Nat.mul_assoc]
          _   = (o.num * o.den * r ^ rest.length * s ^ rest.length) * (r * bf.den) := by
                  have heq : o.num * r ^ rest.length * (o.den * s ^ rest.length) =
                      o.num * o.den * r ^ rest.length * s ^ rest.length := by
                    rw [← Nat.mul_assoc (o.num * r ^ rest.length) o.den (s ^ rest.length),
                        Nat.mul_assoc o.num (r ^ rest.length) o.den,
                        Nat.mul_comm (r ^ rest.length) o.den,
                        ← Nat.mul_assoc o.num o.den (r ^ rest.length)]
                  rw [heq]
      have hrhs : o.num * bf.num * r ^ rest.length * (o.den * s ^ (rest.length + 1)) =
          (o.num * o.den * r ^ rest.length * s ^ rest.length) * (bf.num * s) := by
        rw [Nat.pow_succ]
        calc
          o.num * bf.num * r ^ rest.length * (o.den * (s ^ rest.length * s))
              = (o.num * r ^ rest.length * bf.num) * (o.den * s ^ rest.length * s) := by
                  rw [Nat.mul_assoc o.num bf.num, Nat.mul_comm bf.num (r ^ rest.length),
                      ← Nat.mul_assoc o.num, ← Nat.mul_assoc o.den]
          _   = (o.num * r ^ rest.length * (o.den * s ^ rest.length)) * (bf.num * s) := by
                  rw [Nat.mul_assoc (o.num * r ^ rest.length) bf.num,
                      Nat.mul_left_comm bf.num (o.den * s ^ rest.length) s, ← Nat.mul_assoc]
          _   = (o.num * o.den * r ^ rest.length * s ^ rest.length) * (bf.num * s) := by
                  have heq : o.num * r ^ rest.length * (o.den * s ^ rest.length) =
                      o.num * o.den * r ^ rest.length * s ^ rest.length := by
                    rw [← Nat.mul_assoc (o.num * r ^ rest.length) o.den (s ^ rest.length),
                        Nat.mul_assoc o.num (r ^ rest.length) o.den,
                        Nat.mul_comm (r ^ rest.length) o.den,
                        ← Nat.mul_assoc o.num o.den (r ^ rest.length)]
                  rw [heq]
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul_left _ hbf
    exact ExactOdds.le_trans hstep htail

/-- **Multiplicative Compounding Surpasses Any Confidence Threshold (`independent_evidence_compounds`):**
Starting from any non-zero prior `o` (`o.num > 0`), for ANY per-clue lower bound
`r / s > 1` (`s > 0`, `s < r`) and ANY target odds threshold `M : 1`, there exists
a finite count `N` such that **any** `k ≥ N` independent clues each of strength `≥ r / s`
push the combined posterior odds strictly past `M : 1`. -/
theorem independent_evidence_compounds
    (o : ExactOdds) (ho : o.num > 0)
    (r s : Nat) (hs : s > 0) (hfav : s < r)
    (M : Nat) :
    ∃ N : Nat, ∀ (bfs : List BayesFactor),
      N ≤ bfs.length →
      (∀ bf ∈ bfs, r * bf.den ≤ bf.num * s) →
      (thresholdOdds M).lt (foldOdds o bfs) := by
  refine ⟨M * o.den * s, fun bfs hlen hmin => ?_⟩
  have hbound : (scaleByPow o r s hs bfs.length).le (foldOdds o bfs) :=
    independent_evidence_compounds_bound o r s hs bfs hmin
  have hsurp : (thresholdOdds M).lt (scaleByPow o r s hs bfs.length) := by
    unfold ExactOdds.lt thresholdOdds scaleByPow
    dsimp only
    rw [Nat.mul_one]
    have hpow : (M * o.den) * s ^ bfs.length < r ^ bfs.length :=
      pow_ratio_surpasses hs hfav (M * o.den) bfs.length hlen
    have h1 : r ^ bfs.length ≤ o.num * r ^ bfs.length := by
      have hge := Nat.mul_le_mul_right (r ^ bfs.length) ho
      rw [Nat.one_mul] at hge
      exact hge
    rw [← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hpow h1
  exact ExactOdds.lt_of_lt_of_le hsurp hbound

end ExactOddsAlgebra


/-!
===============================================================================
## Section 2: Independent vs. Correlated Evidence (The Double-Counting Theorem)
===============================================================================
Illuminating how to weigh an anthology like *The Indisputable Truth*:
- Truly **independent** lines of evidence (e.g., Cosmology, Oral-Spec Semantics,
  Historical Survival, Moral Experience) genuinely compound multiplicatively.
- **Redundant / logically entailed** echoes (two passages repeating the exact same
  underlying observation `E₁ → E₂`) have conditional Bayes factor `P(E₂|H,E₁)/P(E₂|¬H,E₁) = 1/1`
  and must be counted **once**, not twice!
-/

section DoubleCounting

/-- Weighted finite sample-space count of outcomes satisfying predicate `P`. -/
def eventWeight {α : Type} (Ω : List (α × Nat)) (P : α → Bool) : Nat :=
  Ω.foldl (fun acc entry => if P entry.1 then acc + entry.2 else acc) 0

/-- Helper: `eventWeight` depends only on the pointwise truth values of `P` on `Ω`. -/
private theorem eventWeight_congr {α : Type} (Ω : List (α × Nat)) (P Q : α → Bool)
    (heq : ∀ x, P x = Q x) :
    eventWeight Ω P = eventWeight Ω Q := by
  have hgen : ∀ (acc : Nat) (xs : List (α × Nat)),
      xs.foldl (fun a e => if P e.1 then a + e.2 else a) acc =
      xs.foldl (fun a e => if Q e.1 then a + e.2 else a) acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl, heq hd.1]
      exact ih _
  exact hgen 0 Ω

/-- **Logical Entailment Preserves Exact Joint Weight:**
Whenever observation `E₁` logically entails `E₂` (`∀ x, E₁ x = true → E₂ x = true`),
for any hypothesis `H`, the weighted count of `H ∧ E₁ ∧ E₂` equals the weighted count of `H ∧ E₁`. -/
theorem entailed_event_weight_eq {α : Type} (Ω : List (α × Nat))
    (H E₁ E₂ : α → Bool)
    (hent : ∀ x, E₁ x = true → E₂ x = true) :
    eventWeight Ω (fun x => H x && E₁ x && E₂ x) =
    eventWeight Ω (fun x => H x && E₁ x) := by
  apply eventWeight_congr
  intro x
  cases hH : H x <;> cases h1 : E₁ x
  · rfl
  · rfl
  · rfl
  · simp [hent x h1]

/-- **Exact Conditional Bayes Factor of a Logically Entailed Echo Is Neutral (`1 / 1`):**
In any weighted probability space `Ω` where `E₁` entails `E₂`, and both `H ∧ E₁` and `¬H ∧ E₁`
have positive weight (`wH > 0`, `wNotH > 0`), the exact conditional Bayes factor
`P(E₂ | H, E₁) / P(E₂ | ¬H, E₁) = (w(H ∧ E₁ ∧ E₂) * w(¬H ∧ E₁)) / (w(¬H ∧ E₁ ∧ E₂) * w(H ∧ E₁))`
is strictly neutral (`bfCond.IsNeutral`, i.e., `num = den`). -/
theorem entailed_conditional_bf_is_neutral {α : Type} (Ω : List (α × Nat))
    (H E₁ E₂ : α → Bool)
    (hent : ∀ x, E₁ x = true → E₂ x = true)
    (hwH : eventWeight Ω (fun x => H x && E₁ x) > 0)
    (hwNotH : eventWeight Ω (fun x => !H x && E₁ x) > 0) :
    let wH      := eventWeight Ω (fun x => H x && E₁ x)
    let wNotH   := eventWeight Ω (fun x => !H x && E₁ x)
    let wH12    := eventWeight Ω (fun x => H x && E₁ x && E₂ x)
    let wNotH12 := eventWeight Ω (fun x => !H x && E₁ x && E₂ x)
    wH12 * wNotH = wNotH12 * wH ∧ wH12 * wNotH > 0 := by
  dsimp only
  have h1 : eventWeight Ω (fun x => H x && E₁ x && E₂ x) =
      eventWeight Ω (fun x => H x && E₁ x) :=
    entailed_event_weight_eq Ω H E₁ E₂ hent
  have h2 : eventWeight Ω (fun x => !H x && E₁ x && E₂ x) =
      eventWeight Ω (fun x => !H x && E₁ x) :=
    entailed_event_weight_eq Ω (fun x => !H x) E₁ E₂ hent
  rw [h1, h2]
  exact ⟨Nat.mul_comm _ _, Nat.mul_pos hwH hwNotH⟩

/-- **Honest Conditioning Ignores a Redundant Echo (`honest_update_ignores_redundant_echo`):**
Once `E₁` has been incorporated with Bayes factor `bf₁`, updating on a logically entailed
echo `E₂` with its honest conditional Bayes factor `neutralBF` (`1 / 1`) leaves the
posterior odds completely unchanged. -/
theorem honest_update_ignores_redundant_echo (o : ExactOdds) (bf₁ : BayesFactor) :
    (updateOdds (updateOdds o bf₁) neutralBF).equiv (updateOdds o bf₁) := by
  unfold ExactOdds.equiv updateOdds neutralBF
  simp

/-- General form: updating by ANY neutral conditional Bayes factor (`bfCond.num = bfCond.den`)
leaves posterior odds rationally equivalent to the single-update posterior. -/
theorem honest_update_ignores_any_neutral_echo (o : ExactOdds) (bf₁ bfCond : BayesFactor)
    (hneut : bfCond.IsNeutral) :
    (updateOdds (updateOdds o bf₁) bfCond).equiv (updateOdds o bf₁) := by
  unfold ExactOdds.equiv updateOdds BayesFactor.IsNeutral at *
  dsimp only
  rw [hneut]
  rw [Nat.mul_assoc, Nat.mul_comm bfCond.den (o.den * bf₁.den), ← Nat.mul_assoc]

/-- **The Double-Counting Trap (`naive_double_counting_inflates_odds`):**
If an agent forgets that `E₂` is an echo of `E₁` and naively multiplies by `bf₁` a second
time (for any favorable `bf₁` and non-zero prior `o.num > 0`), the posterior odds are
**strictly artificially inflated** beyond the honest posterior! -/
theorem naive_double_counting_inflates_odds (o : ExactOdds) (bf₁ : BayesFactor)
    (ho : o.num > 0) (hfav : bf₁.IsFavorable) :
    (updateOdds o bf₁).lt (updateOdds (updateOdds o bf₁) bf₁) := by
  unfold ExactOdds.lt updateOdds BayesFactor.IsFavorable at *
  dsimp only
  have hpos : (o.num * bf₁.num) * (o.den * bf₁.den) > 0 :=
    Nat.mul_pos (Nat.mul_pos ho bf₁.hnum) (Nat.mul_pos o.hden bf₁.hden)
  have hmul : (o.num * bf₁.num) * (o.den * bf₁.den) * bf₁.den <
      (o.num * bf₁.num) * (o.den * bf₁.den) * bf₁.num :=
    Nat.mul_lt_mul_of_pos_left hfav hpos
  have hlhs : o.num * bf₁.num * (o.den * bf₁.den * bf₁.den) =
      (o.num * bf₁.num) * (o.den * bf₁.den) * bf₁.den :=
    (Nat.mul_assoc _ _ _).symm
  have hrhs : o.num * bf₁.num * bf₁.num * (o.den * bf₁.den) =
      (o.num * bf₁.num) * (o.den * bf₁.den) * bf₁.num := by
    rw [Nat.mul_assoc (o.num * bf₁.num) bf₁.num (o.den * bf₁.den),
        Nat.mul_comm bf₁.num (o.den * bf₁.den),
        ← Nat.mul_assoc]
  rw [hlhs, hrhs]
  exact hmul

/-- **Echo-Chamber Fabrication Corollary:**
Naively repeating a *single* modestly favorable observation `bf₁` enough times can fabricate
arbitrarily high apparent confidence `> M : 1` from just one clue, whereas honest conditioning
remains anchored at the single-clue posterior `updateOdds o bf₁`. -/
theorem naive_echo_fabricates_arbitrary_confidence
    (o : ExactOdds) (ho : o.num > 0) (bf₁ : BayesFactor) (hfav : bf₁.IsFavorable) (M : Nat) :
    ∃ k : Nat,
      (thresholdOdds M).lt (foldOdds o (List.replicate k bf₁)) ∧
      (foldOdds (updateOdds o bf₁) (List.replicate k neutralBF)).equiv (updateOdds o bf₁) := by
  obtain ⟨N, hN⟩ := independent_evidence_compounds o ho bf₁.num bf₁.den bf₁.hden hfav M
  refine ⟨N, ?_, ?_⟩
  · apply hN (List.replicate N bf₁)
    · rw [List.length_replicate]
      exact Nat.le_refl N
    · intro bf hmem
      have heq : bf = bf₁ := List.eq_of_mem_replicate hmem
      rw [heq]
      exact Nat.le_refl _
  · have hrep : ∀ (p : ExactOdds) (n : Nat),
        (foldOdds p (List.replicate n neutralBF)).equiv p := by
      intro p n
      induction n generalizing p with
      | zero => exact ExactOdds.equiv_refl p
      | succ m ih =>
        simp only [List.replicate, foldOdds, List.foldl]
        have h1 : (foldOdds (updateOdds p neutralBF) (List.replicate m neutralBF)).equiv
            (updateOdds p neutralBF) := ih (updateOdds p neutralBF)
        have h2 : (updateOdds p neutralBF).equiv p := by
          unfold ExactOdds.equiv updateOdds neutralBF
          simp
        exact ExactOdds.equiv_trans h1 h2
    exact hrep (updateOdds o bf₁) N

/-- **Faithful Compounding Under Genuine Conditional Independence:**
When two observations `E₁` and `E₂` genuinely factor conditionally given `H` and given `¬H`
(`jointH = e1H * e2H`, `jointNotH = e1NotH * e2NotH`), their joint Bayes factor equals
`composeBF bf₁ bf₂` and genuinely compounds! -/
theorem independent_joint_bf_multiplies (bf₁ bf₂ : BayesFactor) (o : ExactOdds) :
    updateOdds o (composeBF bf₁ bf₂) = updateOdds (updateOdds o bf₁) bf₂ :=
  (updateOdds_composeBF o bf₁ bf₂).symm

end DoubleCounting


/-!
===============================================================================
## Section 3: Cromwell's Rule & Intellectual Humility (*Avot* 4:1; Book pp. 3–6, 195–197)
===============================================================================
Dennis Lindley's **Cromwell's Rule** ("I beseech you, in the bowels of Christ, think it
possible that you may be mistaken") formalizes the epistemic foundation of *Pirkei Avot* 4:1
(*"Who is wise? One who learns from every person"*) and *The Indisputable Truth* pp. 3–6:
- A strictly zero prior (`o.num = 0`, closed-minded dogmatism) makes learning mathematically
  **impossible**, no matter how strong or abundant the evidence.
- Keeping even a tiny non-zero prior (`o.num > 0`, intellectual humility / *anavah*) makes
  convergence to any target confidence mathematically **guaranteed** under sufficient
  independent favorable evidence.
-/

section CromwellsRule

/-- Closed-minded dogmatism: assigning strict `0` prior odds to a hypothesis. -/
def ClosedMinded (o : ExactOdds) : Prop := o.num = 0

/-- Intellectual humility (*anavah*, *Avot* 4:1): keeping at least a tiny non-zero prior. -/
def OpenMinded (o : ExactOdds) : Prop := o.num > 0

/-- **Cromwell's Rule — Part 1: Dogmatic Zero Priors Are Permanently Unlearnable (`zero_prior_unlearnable`):**
If an agent assigns strict `0` prior odds (`o.num = 0`), then NO finite list of arbitrarily
strong Bayes factors can ever move their posterior off `0`. -/
theorem zero_prior_unlearnable (o : ExactOdds) (hzero : ClosedMinded o)
    (bfs : List BayesFactor) :
    (foldOdds o bfs).num = 0 := by
  unfold ClosedMinded at hzero
  induction bfs generalizing o with
  | nil =>
    exact hzero
  | cons bf rest ih =>
    simp only [foldOdds, List.foldl]
    apply ih
    simp only [updateOdds, hzero, Nat.zero_mul]

/-- Equivalence corollary: every posterior of a zero-prior agent stays rationally equivalent to `0`. -/
theorem zero_prior_stays_equiv_zero (o : ExactOdds) (hzero : ClosedMinded o)
    (bfs : List BayesFactor) :
    (foldOdds o bfs).equiv o := by
  unfold ExactOdds.equiv
  have h1 : (foldOdds o bfs).num = 0 := zero_prior_unlearnable o hzero bfs
  unfold ClosedMinded at hzero
  rw [h1, hzero, Nat.zero_mul, Nat.zero_mul]

/-- **Cromwell's Rule — Part 2: Intellectual Humility Is Always Learnable (`positive_prior_always_learnable`):**
If an agent maintains even a tiny non-zero prior (`o.num > 0`, *Avot* 4:1), then for ANY
target odds threshold `M : 1` and ANY positive favorable clue strength `bf` (`bf.IsFavorable`),
sufficiently many independent clues of strength `bf` strictly cross `M : 1`. -/
theorem positive_prior_always_learnable (o : ExactOdds) (hhum : OpenMinded o)
    (bf : BayesFactor) (hfav : bf.IsFavorable) (M : Nat) :
    ∃ k : Nat, (thresholdOdds M).lt (foldOdds o (List.replicate k bf)) := by
  obtain ⟨N, hN⟩ := independent_evidence_compounds o hhum bf.num bf.den bf.hden hfav M
  refine ⟨N, hN (List.replicate N bf) ?_ ?_⟩
  · rw [List.length_replicate]
    exact Nat.le_refl N
  · intro b hb
    have heq : b = bf := List.eq_of_mem_replicate hb
    rw [heq]
    exact Nat.le_refl _

/-- Existential witness form (no fixed `bf` needed): from any open-minded prior `o`,
for any target confidence `M : 1`, there exists a finite sequence of favorable independent
evidence pushing posterior odds strictly past `M : 1`. -/
theorem positive_prior_always_learnable_exists (o : ExactOdds) (hhum : OpenMinded o) (M : Nat) :
    ∃ bfs : List BayesFactor,
      (∀ bf ∈ bfs, bf.IsFavorable) ∧
      (thresholdOdds M).lt (foldOdds o bfs) := by
  let bf2 : BayesFactor := ⟨2, 1, by omega, by omega⟩
  have hfav : bf2.IsFavorable := Nat.lt_succ_self 1
  obtain ⟨k, hk⟩ := positive_prior_always_learnable o hhum bf2 hfav M
  refine ⟨List.replicate k bf2, ?_, hk⟩
  intro bf hmem
  rw [List.eq_of_mem_replicate hmem]
  exact hfav

/-- **Humility vs. Dogmatism Divergence:**
Exposed to the exact same stream of favorable independent evidence, an open-minded
truth-seeker surpasses ANY confidence threshold `M : 1`, while a closed-minded dogmatist
remains permanently frozen at `0`. -/
theorem humility_vs_dogmatism_divergence
    (oDog oHum : ExactOdds) (hdog : ClosedMinded oDog) (hhum : OpenMinded oHum)
    (bf : BayesFactor) (hfav : bf.IsFavorable) (M : Nat) :
    ∃ bfs : List BayesFactor,
      (∀ b ∈ bfs, b.IsFavorable) ∧
      (foldOdds oDog bfs).num = 0 ∧
      (thresholdOdds M).lt (foldOdds oHum bfs) := by
  obtain ⟨k, hk⟩ := positive_prior_always_learnable oHum hhum bf hfav M
  refine ⟨List.replicate k bf, ?_, zero_prior_unlearnable oDog hdog _, hk⟩
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  exact hfav

end CromwellsRule


/-!
===============================================================================
## Section 4: Multi-Hypothesis Comparative Decision Theory
===============================================================================
Generalizing Book p. 9 fn. 11 (and `TorahAxioms.Philosophy.many_religions_breaks_binary_wager`)
from 2 states to an arbitrary number `n` of competing worldviews/hypotheses:
1. `strict_dominance_wins`: an action dominating across all live hypotheses strictly wins.
2. `elimination_reduces_to_binary`: comparative elimination of rival hypotheses (`p_k = 0`)
   reduces the `n`-state decision problem **identically** to the 2-state asymmetric-stakes rule!
3. `minimax_regret_asymmetry`: even when exact probabilities are unknown, asymmetric stakes
   decisively determine the minimax-regret choice.
-/

section ComparativeDecisionTheory

/-- Exact scaled integer expected utility over `n` mutually exclusive hypotheses
(e.g., `probs` scaled in integer percentages summing to `100`). -/
def expectedUtility : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | p :: ps, u :: us => p * u + expectedUtility ps us

/-- A valid integer percentage probability distribution over `n` states:
every state has non-negative weight and weights sum to `100`. -/
def ValidDistribution (probs : List Int) : Prop :=
  (∀ i (hi : i < probs.length), 0 ≤ probs[i]) ∧ probs.sum = 100

/-- Every valid distribution summing to `100` has at least one strictly positive state. -/
theorem validDistribution_has_pos {probs : List Int} (hdist : ValidDistribution probs) :
    ∃ i, ∃ hi : i < probs.length, probs[i] > 0 := by
  have haux : ∀ (xs : List Int), xs.sum > 0 → ∃ i, ∃ hi : i < xs.length, xs[i] > 0 := by
    intro xs hsum
    induction xs with
    | nil =>
      simp at hsum
    | cons x rest ih =>
      simp only [List.sum_cons] at hsum
      by_cases hx : x > 0
      · exact ⟨0, Nat.zero_lt_succ _, hx⟩
      · have hrest : rest.sum > 0 := by omega
        obtain ⟨j, hj, hjpos⟩ := ih hrest
        exact ⟨j + 1, Nat.succ_lt_succ hj, hjpos⟩
  exact haux probs (by rw [hdist.2]; decide)

/-- Helper: non-strict dominance over non-negative probabilities yields `EU(B) ≤ EU(A)`. -/
private theorem expectedUtility_le_of_dom (probs uA uB : List Int)
    (hA : probs.length = uA.length) (hB : probs.length = uB.length)
    (hnonneg : ∀ i (hi : i < probs.length), 0 ≤ probs[i])
    (hdom : ∀ i (hp : i < probs.length) (ha : i < uA.length) (hb : i < uB.length),
      probs[i] > 0 → uB[i] ≤ uA[i]) :
    expectedUtility probs uB ≤ expectedUtility probs uA := by
  induction probs generalizing uA uB with
  | nil =>
    simp [expectedUtility]
  | cons p ps ih =>
    cases uA with
    | nil => simp at hA
    | cons a as =>
      cases uB with
      | nil => simp at hB
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hA hB
        simp only [expectedUtility]
        have hp0 : 0 ≤ p := hnonneg 0 (Nat.zero_lt_succ _)
        have hhead : p * b ≤ p * a := by
          by_cases hppos : p > 0
          · have hba : b ≤ a := hdom 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              (Nat.zero_lt_succ _) hppos
            exact Int.mul_le_mul_of_nonneg_left hba hp0
          · have hpz : p = 0 := by omega
            rw [hpz, Int.zero_mul, Int.zero_mul]
            exact Int.le_refl 0
        have htail : expectedUtility ps bs ≤ expectedUtility ps as :=
          ih as bs hA hB
            (fun i hi => hnonneg (i + 1) (Nat.succ_lt_succ hi))
            (fun i hp ha hb hpi =>
              hdom (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) hpi)
        omega

/-- **Strict Dominance Wins (`strict_dominance_wins`):**
Across `n` mutually exclusive hypotheses with non-negative probabilities, if action `A`
strictly beats action `B` in every positive-probability state and at least one state has
positive probability, then `expectedUtility probs uA > expectedUtility probs uB`. -/
theorem strict_dominance_wins (probs uA uB : List Int)
    (hA : probs.length = uA.length) (hB : probs.length = uB.length)
    (hnonneg : ∀ i (hi : i < probs.length), 0 ≤ probs[i])
    (hdom : ∀ i (hp : i < probs.length) (ha : i < uA.length) (hb : i < uB.length),
      probs[i] > 0 → uA[i] > uB[i])
    (hpos : ∃ i, ∃ hp : i < probs.length, probs[i] > 0) :
    expectedUtility probs uA > expectedUtility probs uB := by
  induction probs generalizing uA uB with
  | nil =>
    obtain ⟨i, hi, _⟩ := hpos
    exact False.elim (Nat.not_lt_zero i hi)
  | cons p ps ih =>
    cases uA with
    | nil => simp at hA
    | cons a as =>
      cases uB with
      | nil => simp at hB
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hA hB
        simp only [expectedUtility]
        have hp0 : 0 ≤ p := hnonneg 0 (Nat.zero_lt_succ _)
        by_cases hppos : p > 0
        · have hab : a > b := hdom 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
            (Nat.zero_lt_succ _) hppos
          have hhead : p * b < p * a := by
            have hdiff : 0 < p * (a - b) := Int.mul_pos hppos (by omega)
            rw [Int.mul_sub] at hdiff
            omega
          have htail : expectedUtility ps bs ≤ expectedUtility ps as :=
            expectedUtility_le_of_dom ps as bs hA hB
              (fun i hi => hnonneg (i + 1) (Nat.succ_lt_succ hi))
              (fun i hp ha hb hpi =>
                Int.le_of_lt (hdom (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ ha)
                  (Nat.succ_lt_succ hb) hpi))
          omega
        · have hpz : p = 0 := by omega
          rw [hpz, Int.zero_mul, Int.zero_mul]
          have hposTail : ∃ j, ∃ hj : j < ps.length, ps[j] > 0 := by
            obtain ⟨i, hi, hipos⟩ := hpos
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero] at hipos
              omega
            | succ j =>
              exact ⟨j, Nat.lt_of_succ_lt_succ hi, hipos⟩
          have htail := ih as bs hA hB
            (fun i hi => hnonneg (i + 1) (Nat.succ_lt_succ hi))
            (fun i hp ha hb hpi =>
              hdom (i + 1) (Nat.succ_lt_succ hp) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) hpi)
            hposTail
          omega

/-- Corollary for any `ValidDistribution` (automatically supplies non-negativity and a positive state). -/
theorem strict_dominance_wins_valid (probs uA uB : List Int)
    (hdist : ValidDistribution probs)
    (hA : probs.length = uA.length) (hB : probs.length = uB.length)
    (hdom : ∀ i (hp : i < probs.length) (ha : i < uA.length) (hb : i < uB.length),
      probs[i] > 0 → uA[i] > uB[i]) :
    expectedUtility probs uA > expectedUtility probs uB :=
  strict_dominance_wins probs uA uB hA hB hdist.1 hdom (validDistribution_has_pos hdist)

/-! ### Exact Reduction from `n` Hypotheses to 2 Hypotheses Upon Elimination -/

private theorem expectedUtility_eq_zero_of_all_zero (probs utils : List Int)
    (hzero : ∀ k (hk : k < probs.length), probs[k] = 0) :
    expectedUtility probs utils = 0 := by
  induction probs generalizing utils with
  | nil => simp [expectedUtility]
  | cons p ps ih =>
    cases utils with
    | nil => simp [expectedUtility]
    | cons u us =>
      simp only [expectedUtility]
      have hp0 : p = 0 := hzero 0 (Nat.zero_lt_succ _)
      have hrest : expectedUtility ps us = 0 :=
        ih us (fun k hk => hzero (k + 1) (Nat.succ_lt_succ hk))
      rw [hp0, Int.zero_mul, hrest]
      rfl

private theorem expectedUtility_single_support (probs utils : List Int)
    (hlen : probs.length = utils.length)
    (i : Nat) (hi : i < probs.length) (hiu : i < utils.length)
    (hzero : ∀ k (hk : k < probs.length), k ≠ i → probs[k] = 0) :
    expectedUtility probs utils = probs[i] * utils[i] := by
  induction probs generalizing utils i with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons p ps ih =>
    cases utils with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases i with
      | zero =>
        simp only [expectedUtility, List.getElem_cons_zero]
        have hrest : expectedUtility ps us = 0 :=
          expectedUtility_eq_zero_of_all_zero ps us
            (fun k hk => hzero (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_ne_zero k))
        rw [hrest, Int.add_zero]
      | succ i' =>
        simp only [expectedUtility, List.getElem_cons_succ]
        have hp0 : p = 0 := hzero 0 (Nat.zero_lt_succ _) (Nat.zero_ne_add_one i')
        have hrest := ih us hlen i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiu)
          (fun k hk hne =>
            hzero (k + 1) (Nat.succ_lt_succ hk) (fun heq => hne (Nat.succ.inj heq)))
        rw [hp0, Int.zero_mul, Int.zero_add, hrest]

/-- Exact 2-support reduction lemma: if all hypotheses except two distinct survivors `i ≠ j`
have been eliminated (`probs[k] = 0` for `k ∉ {i, j}`), then `n`-state expected utility
collapses identically to `probs[i] * utils[i] + probs[j] * utils[j]`. -/
theorem expectedUtility_two_support (probs utils : List Int)
    (hlen : probs.length = utils.length)
    (i j : Nat) (hi : i < probs.length) (hj : j < probs.length)
    (hiu : i < utils.length) (hju : j < utils.length) (hne : i ≠ j)
    (hzero : ∀ k (hk : k < probs.length), k ≠ i → k ≠ j → probs[k] = 0) :
    expectedUtility probs utils = probs[i] * utils[i] + probs[j] * utils[j] := by
  induction probs generalizing utils i j with
  | nil => exact False.elim (Nat.not_lt_zero i hi)
  | cons p ps ih =>
    cases utils with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (hne rfl)
        | succ j' =>
          simp only [expectedUtility, List.getElem_cons_zero, List.getElem_cons_succ]
          have hrest := expectedUtility_single_support ps us hlen j'
            (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hju)
            (fun k hk hkj =>
              hzero (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_ne_zero k)
                (fun heq => hkj (Nat.succ.inj heq)))
          rw [hrest]
      | succ i' =>
        cases j with
        | zero =>
          simp only [expectedUtility, List.getElem_cons_zero, List.getElem_cons_succ]
          have hrest := expectedUtility_single_support ps us hlen i'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hiu)
            (fun k hk hki =>
              hzero (k + 1) (Nat.succ_lt_succ hk)
                (fun heq => hki (Nat.succ.inj heq)) (Nat.succ_ne_zero k))
          rw [hrest, Int.add_comm]
        | succ j' =>
          simp only [expectedUtility, List.getElem_cons_succ]
          have hp0 : p = 0 :=
            hzero 0 (Nat.zero_lt_succ _) (Nat.zero_ne_add_one i') (Nat.zero_ne_add_one j')
          have hrest := ih us hlen i' j'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hiu) (Nat.lt_of_succ_lt_succ hju)
            (fun heq => hne (congrArg Nat.succ heq))
            (fun k hk hki hkj =>
              hzero (k + 1) (Nat.succ_lt_succ hk)
                (fun heq => hki (Nat.succ.inj heq))
                (fun heq => hkj (Nat.succ.inj heq)))
          rw [hp0, Int.zero_mul, Int.zero_add, hrest]

/-- **Comparative Elimination Reduces `n`-State Decisions Identically to the 2-State Asymmetric-Stakes Rule (`elimination_reduces_to_binary`):**
This directly answers the Many-Religions Objection (`Philosophy.many_religions_breaks_binary_wager`):
once comparative evidence (e.g., Part 1B's historical & national-revelation filter) eliminates
all rival hypotheses (`probs[k] = 0` for `k ∉ {i, j}`), leaving two surviving hypotheses `i ≠ j`
with `probs[i] + probs[j] = 100`, the `n`-state expected-utility rule is **identically equivalent**
to the exact 2-state asymmetric-stakes threshold:
`probs[i] * ((uA[i] - uB[i]) + (uB[j] - uA[j])) > 100 * (uB[j] - uA[j])`. -/
theorem elimination_reduces_to_binary
    (probs uA uB : List Int)
    (hA : probs.length = uA.length) (hB : probs.length = uB.length)
    (i j : Nat) (hi : i < probs.length) (hj : j < probs.length) (hne : i ≠ j)
    (hzero : ∀ k (hk : k < probs.length), k ≠ i → k ≠ j → probs[k] = 0)
    (hsum : probs[i] + probs[j] = 100) :
    expectedUtility probs uA > expectedUtility probs uB ↔
    probs[i] * ((uA[i]'(hA ▸ hi) - uB[i]'(hB ▸ hi)) + (uB[j]'(hB ▸ hj) - uA[j]'(hA ▸ hj))) >
      100 * (uB[j]'(hB ▸ hj) - uA[j]'(hA ▸ hj)) := by
  have heuA := expectedUtility_two_support probs uA hA i j hi hj (hA ▸ hi) (hA ▸ hj) hne hzero
  have heuB := expectedUtility_two_support probs uB hB i j hi hj (hB ▸ hi) (hB ▸ hj) hne hzero
  rw [heuA, heuB]
  have hpj : probs[j] = 100 - probs[i] := by omega
  rw [hpj]
  generalize probs[i] = p
  generalize uA[i]'(hA ▸ hi) = a1
  generalize uA[j]'(hA ▸ hj) = a2
  generalize uB[i]'(hB ▸ hi) = b1
  generalize uB[j]'(hB ▸ hj) = b2
  have h1 : p * ((a1 - b1) + (b2 - a2)) = p * a1 - p * b1 + p * b2 - p * a2 := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (100 - p) * a2 = 100 * a2 - p * a2 := Int.sub_mul 100 p a2
  have h3 : (100 - p) * b2 = 100 * b2 - p * b2 := Int.sub_mul 100 p b2
  have h4 : 100 * (b2 - a2) = 100 * b2 - 100 * a2 := Int.mul_sub 100 b2 a2
  rw [h1, h2, h3, h4]
  omega

/-- Corollary: after rival elimination leaves two survivors `i ≠ j` summing to `100`,
if `probs[i] > 50` and upside `≥` downside (`uA[i] - uB[i] ≥ uB[j] - uA[j]`, `uA[i] > uB[i]`),
then action `A` strictly wins in the full `n`-state decision problem. -/
theorem elimination_fifty_one_percent
    (probs uA uB : List Int)
    (hA : probs.length = uA.length) (hB : probs.length = uB.length)
    (i j : Nat) (hi : i < probs.length) (hj : j < probs.length) (hne : i ≠ j)
    (hzero : ∀ k (hk : k < probs.length), k ≠ i → k ≠ j → probs[k] = 0)
    (hsum : probs[i] + probs[j] = 100)
    (hp : probs[i] > 50) (hp100 : probs[i] ≤ 100)
    (hgain : uA[i]'(hA ▸ hi) > uB[i]'(hB ▸ hi))
    (hasym : uA[i]'(hA ▸ hi) - uB[i]'(hB ▸ hi) ≥ uB[j]'(hB ▸ hj) - uA[j]'(hA ▸ hj)) :
    expectedUtility probs uA > expectedUtility probs uB := by
  rw [elimination_reduces_to_binary probs uA uB hA hB i j hi hj hne hzero hsum]
  have hG : uA[i]'(hA ▸ hi) - uB[i]'(hB ▸ hi) > 0 := by omega
  generalize probs[i] = p at hp hp100 ⊢
  generalize uA[i]'(hA ▸ hi) - uB[i]'(hB ▸ hi) = G at hG hasym ⊢
  generalize uB[j]'(hB ▸ hj) - uA[j]'(hA ▸ hj) = C at hasym ⊢
  have h100 : (0 : Int) ≤ 100 - p := by omega
  have hmul : (100 - p) * C ≤ (100 - p) * G := Int.mul_le_mul_of_nonneg_left hasym h100
  have hpos : (0 : Int) < (p - (100 - p)) * G := Int.mul_pos (by omega) hG
  rw [Int.sub_mul] at hpos
  rw [Int.sub_mul] at hmul
  rw [Int.mul_add]
  omega

/-! ### Minimax Regret Under Unknown Probabilities -/

/-- State-level regret of choosing `uSelf` when an alternative `uOther` was available:
`max uSelf uOther - uSelf ≥ 0`. -/
def stateRegret (uSelf uOther : Int) : Int :=
  max uSelf uOther - uSelf

/-- Maximum of a list of non-negative regrets (defaults to `0` on empty list). -/
def listMax : List Int → Int
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Worst-case regret of action `uSelf` relative to rival action `uOther` across all states. -/
def maxRegret (uSelf uOther : List Int) : Int :=
  listMax (List.zipWith stateRegret uSelf uOther)

/-- Worst-case regret of an action `uAct` against the column-wise best payoff vector `bestPayoffs`
across any number of competing actions and `n` states. -/
def maxRegretAgainst (bestPayoffs uAct : List Int) : Int :=
  listMax (List.zipWith (fun b u => b - u) bestPayoffs uAct)

private theorem le_listMax_of_mem {x : Int} {xs : List Int} (hmem : x ∈ xs) :
    x ≤ listMax xs := by
  induction xs with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [listMax]
    cases hmem with
    | head => exact Int.le_max_left _ _
    | tail _ htl => exact Int.le_trans (ih htl) (Int.le_max_right _ _)

private theorem listMax_lt_of_forall_lt {xs : List Int} {B : Int} (hB : 0 < B)
    (hall : ∀ x ∈ xs, x < B) :
    listMax xs < B := by
  induction xs with
  | nil =>
    simp only [listMax]
    exact hB
  | cons hd tl ih =>
    simp only [listMax]
    have h1 : hd < B := hall hd (List.Mem.head tl)
    have h2 : listMax tl < B := ih (fun x hx => hall x (List.Mem.tail hd hx))
    omega

/-- **Minimax Regret Asymmetry (2-State Probability-Free Decision Rule, `minimax_regret_asymmetry`):**
Even when an agent has **no exact probability estimate** at all, if observing yields strictly
greater upside when true than the cost it incurs when false (`uObsT - uIgnT > uIgnF - uObsF`,
with `uObsT > uIgnT` and `uIgnF ≥ uObsF`), then observing strictly minimizes worst-case regret! -/
theorem minimax_regret_asymmetry
    (uObsT uObsF uIgnT uIgnF : Int)
    (hgain : uObsT > uIgnT)
    (hcost : uIgnF ≥ uObsF)
    (hasym : uObsT - uIgnT > uIgnF - uObsF) :
    maxRegret [uObsT, uObsF] [uIgnT, uIgnF] < maxRegret [uIgnT, uIgnF] [uObsT, uObsF] := by
  simp only [maxRegret, List.zipWith, listMax, stateRegret]
  omega

/-- **General `n`-State Minimax Regret Asymmetry (`minimax_regret_asymmetry_general`):**
Against ANY `n`-state best-payoff benchmark `bestPayoffs`, if action `B` faces a catastrophic
regret state `s*` whose regret `bestPayoffs[s*] - uB[s*]` is positive and strictly exceeds
action `A`'s regret in **every** state, then action `A` strictly beats `B` under minimax
regret without needing any probability distribution! -/
theorem minimax_regret_asymmetry_general
    (bestPayoffs uA uB : List Int)
    (hA : bestPayoffs.length = uA.length)
    (hB : bestPayoffs.length = uB.length)
    (s : Nat) (hs : s < bestPayoffs.length)
    (hpos : bestPayoffs[s] - uB[s]'(hB ▸ hs) > 0)
    (hdom : ∀ i (hi : i < bestPayoffs.length),
      bestPayoffs[i] - uA[i]'(hA ▸ hi) < bestPayoffs[s] - uB[s]'(hB ▸ hs)) :
    maxRegretAgainst bestPayoffs uA < maxRegretAgainst bestPayoffs uB := by
  unfold maxRegretAgainst
  let B := bestPayoffs[s] - uB[s]'(hB ▸ hs)
  have hBmem : B ∈ List.zipWith (fun b u => b - u) bestPayoffs uB := by
    have hlen : (List.zipWith (fun b u => b - u) bestPayoffs uB).length = bestPayoffs.length := by
      rw [List.length_zipWith, ← hB, Nat.min_self]
    have hs' : s < (List.zipWith (fun b u => b - u) bestPayoffs uB).length := by
      rw [hlen]; exact hs
    have hget : (List.zipWith (fun b u => b - u) bestPayoffs uB)[s]'hs' = B := by
      simp [B]
    rw [← hget]
    exact List.getElem_mem hs'
  have hBle : B ≤ listMax (List.zipWith (fun b u => b - u) bestPayoffs uB) :=
    le_listMax_of_mem hBmem
  have hAlt : listMax (List.zipWith (fun b u => b - u) bestPayoffs uA) < B := by
    apply listMax_lt_of_forall_lt hpos
    intro x hx
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
    have hlen : (List.zipWith (fun b u => b - u) bestPayoffs uA).length = bestPayoffs.length := by
      rw [List.length_zipWith, ← hA, Nat.min_self]
    have hi' : i < bestPayoffs.length := by rw [← hlen]; exact hi
    have hval : x = bestPayoffs[i]'hi' - uA[i]'(hA ▸ hi') := by
      rw [← hget]
      simp
    rw [hval]
    exact hdom i hi'
  omega

end ComparativeDecisionTheory


/-!
===============================================================================
## Section 5: Truth-Seeking Convergence Under Calibration
===============================================================================
Cross-references:
- *Shabbat* 55a: *"Chotamo shel HaKadosh Baruch Hu Emet"* ("The seal of G-d is Truth").
- *Deuteronomy* 4:39: *"Veyadata hayom vahashevota el levavekha"* ("Know today and take to heart").
- *Pirkei Avot* 4:1: *"Who is wise? One who learns from every person"* (open-minded calibration).

When an honest updater's likelihood ratios are **calibrated to reality** (`bf > 1` for
evidence generated by a true hypothesis, `bf < 1` for evidence generated by a false
hypothesis), truth monotonically rises, falsehood monotonically falls, and from ANY
open-minded priors—even initially biased toward falsehood—the updater strictly separates
truth from falsehood by an arbitrarily wide margin!
-/

section CalibratedConvergence

/-- A stream of evidence is *calibrated* to the ground-truth status `truth : Bool` when:
- if `truth = true`, every Bayes factor is strictly favorable (`bf.den < bf.num`),
- if `truth = false`, every Bayes factor is strictly disconfirming (`bf.num < bf.den`). -/
def CalibratedStream (truth : Bool) (bfs : List BayesFactor) : Prop :=
  match truth with
  | true  => ∀ bf ∈ bfs, bf.IsFavorable
  | false => ∀ bf ∈ bfs, bf.IsUnfavorable

/-- One calibrated favorable step strictly raises any open-minded prior (`o.num > 0`). -/
theorem calibrated_step_true_increases (o : ExactOdds) (ho : OpenMinded o)
    (bf : BayesFactor) (hfav : bf.IsFavorable) :
    o.lt (updateOdds o bf) := by
  unfold ExactOdds.lt updateOdds OpenMinded BayesFactor.IsFavorable at *
  dsimp only
  have hpos : o.num * o.den > 0 := Nat.mul_pos ho o.hden
  have hmul : o.num * o.den * bf.den < o.num * o.den * bf.num :=
    Nat.mul_lt_mul_of_pos_left hfav hpos
  have hlhs : o.num * (o.den * bf.den) = o.num * o.den * bf.den :=
    (Nat.mul_assoc _ _ _).symm
  have hrhs : o.num * bf.num * o.den = o.num * o.den * bf.num := by
    rw [Nat.mul_assoc, Nat.mul_comm bf.num o.den, ← Nat.mul_assoc]
  rw [hlhs, hrhs]
  exact hmul

/-- One calibrated disconfirming step strictly lowers any open-minded prior (`o.num > 0`). -/
theorem calibrated_step_false_decreases (o : ExactOdds) (ho : OpenMinded o)
    (bf : BayesFactor) (hunfav : bf.IsUnfavorable) :
    (updateOdds o bf).lt o := by
  unfold ExactOdds.lt updateOdds OpenMinded BayesFactor.IsUnfavorable at *
  dsimp only
  have hpos : o.num * o.den > 0 := Nat.mul_pos ho o.hden
  have hmul : o.num * o.den * bf.num < o.num * o.den * bf.den :=
    Nat.mul_lt_mul_of_pos_left hunfav hpos
  have hlhs : o.num * bf.num * o.den = o.num * o.den * bf.num := by
    rw [Nat.mul_assoc, Nat.mul_comm bf.num o.den, ← Nat.mul_assoc]
  have hrhs : o.num * (o.den * bf.den) = o.num * o.den * bf.den :=
    (Nat.mul_assoc _ _ _).symm
  rw [hlhs, hrhs]
  exact hmul

/-- **Monotonic Ascent of Truth (`calibrated_true_increases_monotonically`):**
Any non-empty calibrated evidence stream for a true hypothesis strictly raises an
open-minded updater's posterior above their prior. -/
theorem calibrated_true_increases_monotonically
    (o : ExactOdds) (ho : OpenMinded o) (bfs : List BayesFactor)
    (hne : bfs ≠ []) (hcal : CalibratedStream true bfs) :
    o.lt (foldOdds o bfs) := by
  induction bfs generalizing o with
  | nil => exact False.elim (hne rfl)
  | cons bf rest ih =>
    simp only [foldOdds, List.foldl]
    have hbf : bf.IsFavorable := hcal bf (List.Mem.head rest)
    have hstep : o.lt (updateOdds o bf) := calibrated_step_true_increases o ho bf hbf
    cases rest with
    | nil =>
      exact hstep
    | cons bf2 rest2 =>
      have ho' : OpenMinded (updateOdds o bf) := Nat.mul_pos ho bf.hnum
      have hcal' : CalibratedStream true (bf2 :: rest2) :=
        fun b hb => hcal b (List.Mem.tail bf hb)
      have htail := ih (updateOdds o bf) ho' (List.cons_ne_nil bf2 rest2) hcal'
      exact ExactOdds.lt_trans hstep htail

/-- **Monotonic Descent of Falsehood (`calibrated_false_decreases_monotonically`):**
Any non-empty calibrated evidence stream for a false hypothesis strictly lowers an
open-minded updater's posterior below their prior. -/
theorem calibrated_false_decreases_monotonically
    (o : ExactOdds) (ho : OpenMinded o) (bfs : List BayesFactor)
    (hne : bfs ≠ []) (hcal : CalibratedStream false bfs) :
    (foldOdds o bfs).lt o := by
  induction bfs generalizing o with
  | nil => exact False.elim (hne rfl)
  | cons bf rest ih =>
    simp only [foldOdds, List.foldl]
    have hbf : bf.IsUnfavorable := hcal bf (List.Mem.head rest)
    have hstep : (updateOdds o bf).lt o := calibrated_step_false_decreases o ho bf hbf
    cases rest with
    | nil =>
      exact hstep
    | cons bf2 rest2 =>
      have ho' : OpenMinded (updateOdds o bf) := Nat.mul_pos ho bf.hnum
      have hcal' : CalibratedStream false (bf2 :: rest2) :=
        fun b hb => hcal b (List.Mem.tail bf hb)
      have htail := ih (updateOdds o bf) ho' (List.cons_ne_nil bf2 rest2) hcal'
      exact ExactOdds.lt_trans htail hstep

/-- **Single-Step Truth/Falsehood Separation (`calibrated_separates_true_from_false`):**
Whenever `oF ≤ oT` with open-minded priors, calibrated streams strictly separate the true
hypothesis above the false hypothesis. -/
theorem calibrated_separates_true_from_false
    (oT oF : ExactOdds) (hoT : OpenMinded oT) (hoF : OpenMinded oF)
    (hord : oF.le oT)
    (bfsT bfsF : List BayesFactor)
    (hneT : bfsT ≠ []) (hneF : bfsF ≠ [])
    (hcalT : CalibratedStream true bfsT) (hcalF : CalibratedStream false bfsF) :
    (foldOdds oF bfsF).lt (foldOdds oT bfsT) := by
  have h1 : (foldOdds oF bfsF).lt oF :=
    calibrated_false_decreases_monotonically oF hoF bfsF hneF hcalF
  have h2 : oT.lt (foldOdds oT bfsT) :=
    calibrated_true_increases_monotonically oT hoT bfsT hneT hcalT
  exact ExactOdds.lt_trans (ExactOdds.lt_of_lt_of_le h1 hord) h2

/-- Exact multiplicative upper bound for disconfirming clues:
if every clue `bf` in `bfs` has Bayes factor at most `r / s` (`bf.num * s ≤ r * bf.den`, `s > 0`),
then folding `bfs` onto `o` produces posterior odds at most `o * (r / s)^bfs.length`. -/
theorem disconfirming_evidence_compounds_upper_bound
    (o : ExactOdds) (r s : Nat) (hs : s > 0) (bfs : List BayesFactor)
    (hmax : ∀ bf ∈ bfs, bf.num * s ≤ r * bf.den) :
    (foldOdds o bfs).le (scaleByPow o r s hs bfs.length) := by
  induction bfs generalizing o with
  | nil =>
    simp only [List.length_nil, foldOdds, List.foldl, scaleByPow, ExactOdds.le, Nat.pow_zero,
      Nat.mul_one]
    exact Nat.le_refl _
  | cons bf rest ih =>
    simp only [List.length_cons, foldOdds, List.foldl]
    have hbf : bf.num * s ≤ r * bf.den := hmax bf (List.Mem.head rest)
    have hrest : ∀ b ∈ rest, b.num * s ≤ r * b.den :=
      fun b hb => hmax b (List.Mem.tail bf hb)
    have htail := ih (updateOdds o bf) hrest
    have hstep : (scaleByPow (updateOdds o bf) r s hs rest.length).le
        (scaleByPow o r s hs (rest.length + 1)) := by
      unfold ExactOdds.le scaleByPow updateOdds
      dsimp only
      have hlhs : o.num * bf.num * r ^ rest.length * (o.den * s ^ (rest.length + 1)) =
          (o.num * o.den * r ^ rest.length * s ^ rest.length) * (bf.num * s) := by
        rw [Nat.pow_succ]
        calc
          o.num * bf.num * r ^ rest.length * (o.den * (s ^ rest.length * s))
              = (o.num * r ^ rest.length * bf.num) * (o.den * s ^ rest.length * s) := by
                  rw [Nat.mul_assoc o.num bf.num, Nat.mul_comm bf.num (r ^ rest.length),
                      ← Nat.mul_assoc o.num, ← Nat.mul_assoc o.den]
          _   = (o.num * r ^ rest.length * (o.den * s ^ rest.length)) * (bf.num * s) := by
                  rw [Nat.mul_assoc (o.num * r ^ rest.length) bf.num,
                      Nat.mul_left_comm bf.num (o.den * s ^ rest.length) s, ← Nat.mul_assoc]
          _   = (o.num * o.den * r ^ rest.length * s ^ rest.length) * (bf.num * s) := by
                  have heq : o.num * r ^ rest.length * (o.den * s ^ rest.length) =
                      o.num * o.den * r ^ rest.length * s ^ rest.length := by
                    rw [← Nat.mul_assoc (o.num * r ^ rest.length) o.den (s ^ rest.length),
                        Nat.mul_assoc o.num (r ^ rest.length) o.den,
                        Nat.mul_comm (r ^ rest.length) o.den,
                        ← Nat.mul_assoc o.num o.den (r ^ rest.length)]
                  rw [heq]
      have hrhs : o.num * r ^ (rest.length + 1) * (o.den * bf.den * s ^ rest.length) =
          (o.num * o.den * r ^ rest.length * s ^ rest.length) * (r * bf.den) := by
        rw [Nat.pow_succ]
        calc
          o.num * (r ^ rest.length * r) * (o.den * bf.den * s ^ rest.length)
              = o.num * r ^ rest.length * r * (o.den * s ^ rest.length * bf.den) := by
                  rw [← Nat.mul_assoc o.num, Nat.mul_assoc o.den bf.den,
                      Nat.mul_comm bf.den (s ^ rest.length), ← Nat.mul_assoc o.den]
          _   = (o.num * r ^ rest.length * (o.den * s ^ rest.length)) * (r * bf.den) := by
                  rw [Nat.mul_assoc (o.num * r ^ rest.length) r,
                      Nat.mul_left_comm r (o.den * s ^ rest.length) bf.den, ← Nat.mul_assoc]
          _   = (o.num * o.den * r ^ rest.length * s ^ rest.length) * (r * bf.den) := by
                  have heq : o.num * r ^ rest.length * (o.den * s ^ rest.length) =
                      o.num * o.den * r ^ rest.length * s ^ rest.length := by
                    rw [← Nat.mul_assoc (o.num * r ^ rest.length) o.den (s ^ rest.length),
                        Nat.mul_assoc o.num (r ^ rest.length) o.den,
                        Nat.mul_comm (r ^ rest.length) o.den,
                        ← Nat.mul_assoc o.num o.den (r ^ rest.length)]
                  rw [heq]
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul_left _ hbf
    exact ExactOdds.le_trans htail hstep

/-- **Asymptotic Truth-Seeking Convergence Under Calibration (`calibrated_convergence_separates_any_priors`):**
Even if an open-minded truth-seeker begins with a **hostile prior** heavily favoring a false
hypothesis `H_F` (`oF`) over a true hypothesis `H_T` (`oT`, with `oT.num > 0`), for ANY desired
margin `M > 0`, sufficiently many calibrated observations (each `≥ rT/sT > 1` for truth and
`≤ rF/sF < 1` for falsehood) simultaneously guarantee:
1. True hypothesis exceeds `M : 1` (`thresholdOdds M < postT`),
2. False hypothesis drops below `1 : M` (`postF < invThresholdOdds M`), AND
3. Truth is strictly separated above falsehood (`postF < postT`). -/
theorem calibrated_convergence_separates_any_priors
    (oT oF : ExactOdds) (hoT : OpenMinded oT)
    (rT sT rF sF : Nat)
    (hsT : sT > 0) (hfavT : sT < rT)
    (hrF : rF > 0) (hunfavF : rF < sF)
    (M : Nat) (hM : M > 0) :
    ∃ N : Nat, ∀ (bfsT bfsF : List BayesFactor),
      N ≤ bfsT.length → N ≤ bfsF.length →
      (∀ bf ∈ bfsT, rT * bf.den ≤ bf.num * sT) →
      (∀ bf ∈ bfsF, bf.num * sF ≤ rF * bf.den) →
      (thresholdOdds M).lt (foldOdds oT bfsT) ∧
      (foldOdds oF bfsF).lt (invThresholdOdds M hM) ∧
      (foldOdds oF bfsF).lt (foldOdds oT bfsT) := by
  have hsF : sF > 0 := Nat.lt_trans hrF hunfavF
  obtain ⟨NT, hNT⟩ := independent_evidence_compounds oT hoT rT sT hsT hfavT M
  let NF := oF.num * M * rF
  refine ⟨max NT NF, fun bfsT bfsF hlenT hlenF hminT hmaxF => ?_⟩
  have hT : (thresholdOdds M).lt (foldOdds oT bfsT) :=
    hNT bfsT (Nat.le_trans (Nat.le_max_left NT NF) hlenT) hminT
  have hF : (foldOdds oF bfsF).lt (invThresholdOdds M hM) := by
    have hupper : (foldOdds oF bfsF).le (scaleByPow oF rF sF hsF bfsF.length) :=
      disconfirming_evidence_compounds_upper_bound oF rF sF hsF bfsF hmaxF
    have hdrop : (scaleByPow oF rF sF hsF bfsF.length).lt (invThresholdOdds M hM) := by
      unfold ExactOdds.lt scaleByPow invThresholdOdds
      dsimp only
      rw [Nat.one_mul]
      have hpow : (oF.num * M) * rF ^ bfsF.length < sF ^ bfsF.length :=
        pow_ratio_surpasses hrF hunfavF (oF.num * M) bfsF.length
          (Nat.le_trans (Nat.le_max_right NT NF) hlenF)
      have h1 : sF ^ bfsF.length ≤ oF.den * sF ^ bfsF.length := by
        have hge := Nat.mul_le_mul_right (sF ^ bfsF.length) oF.hden
        rw [Nat.one_mul] at hge
        exact hge
      have hlhs : oF.num * rF ^ bfsF.length * M = (oF.num * M) * rF ^ bfsF.length := by
        rw [Nat.mul_assoc, Nat.mul_comm (rF ^ bfsF.length) M, ← Nat.mul_assoc]
      rw [hlhs]
      exact Nat.lt_of_lt_of_le hpow h1
    exact ExactOdds.lt_of_le_of_lt hupper hdrop
  have hmid : (invThresholdOdds M hM).le (thresholdOdds M) := by
    unfold ExactOdds.le invThresholdOdds thresholdOdds
    dsimp only
    rw [Nat.mul_one]
    have hM2 : 1 ≤ M * M := Nat.mul_pos hM hM
    exact hM2
  have hsep : (foldOdds oF bfsF).lt (foldOdds oT bfsT) :=
    ExactOdds.lt_trans (ExactOdds.lt_of_lt_of_le hF hmid) hT
  exact ⟨hT, hF, hsep⟩

end CalibratedConvergence


/-!
===============================================================================
## Section 6: Annotated Citation Catalog
===============================================================================
-/

/-- Annotated catalog of every formalized epistemic and decision-theoretic result
in `TorahAxioms.Philosophy.CumulativeEpistemology`. -/
def catalog : List Entry :=
  [ { id        := "CE-01"
      title     := "Exact Odds & Bayes-Factor Algebra (Order-Invariance, Associativity, Compounding)"
      bookPages := "Part 1, pp. 7–9 (PDF pp. 13–15)"
      tier      := .deductive
      summary   := "Exact rational odds and Bayes factors satisfy strict order-invariance (`bayes_update_comm`), chain associativity (`bayes_update_fold_append`), and multiplicative compounding that surpasses any confidence threshold (`independent_evidence_compounds_bound`, `independent_evidence_compounds`)."
      sources   :=
        [ { kind := .book,   ref := "Part 1, 'Probability vs. Improbability', pp. 7–9", note := "Cumulative independent lines of evidence compound multiplicatively." }
        , { kind := .torah,  ref := "Exod 23:2; Deut 4:39", note := "Following the preponderance of evidence (rov) toward grounded knowledge." }
        , { kind := .talmud, ref := "Chullin 11a", note := "Classical halakhic epistemology operates by probabilistic preponderance rather than unattainable Cartesian certainty." }
        ] }
  , { id        := "CE-02"
      title     := "Independent vs. Correlated Evidence (The Double-Counting Theorem)"
      bookPages := "Part 1, pp. 7–9, 65–85; Appendix pp. 195–197"
      tier      := .deductive
      summary   := "In exact weighted probability spaces, logically entailed echoes have conditional Bayes factor 1/1 (`entailed_conditional_bf_is_neutral`). Honest conditioning leaves posterior odds unchanged (`honest_update_ignores_redundant_echo`), while naive double-counting strictly inflates odds (`naive_double_counting_inflates_odds`) and can fabricate arbitrary confidence from one clue (`naive_echo_fabricates_arbitrary_confidence`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1 pp. 7–9, 65–85; Appendix pp. 195–197", note := "Separating truly independent cumulative pillars (Cosmology, Oral-Spec Semantics, History, Moral Experience) from overlapping echoes." }
        , { kind := .talmud,     ref := "Shabbat 55a; Sanhedrin 29a", note := "Truth requires disciplined evaluation of distinct witnesses rather than echoing a single report." }
        , { kind := .commentary, ref := "Rabbeinu Bachya ibn Paquda, Chovot HaLevavot, Introduction", note := "Intellectual rigor in distinguishing genuinely independent proofs." }
        ] }
  , { id        := "CE-03"
      title     := "Cromwell's Rule & Intellectual Humility (Avot 4:1)"
      bookPages := "Part 1, pp. 3–6; Appendix pp. 195–197"
      tier      := .ethical
      summary   := "A closed-minded zero prior (`o.num = 0`) can never be moved by any finite stream of favorable evidence (`zero_prior_unlearnable`). By contrast, any open-minded non-zero prior (`o.num > 0`) is guaranteed to surpass any confidence threshold under sufficient independent favorable evidence (`positive_prior_always_learnable`, `humility_vs_dogmatism_divergence`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, 'Bias', 'Cognitive Dissonance', pp. 3–6; Appendix pp. 195–197", note := "Closed-minded dogmatism blocks truth-seeking; judicial openness is necessary to learn." }
        , { kind := .talmud,     ref := "Pirkei Avot 4:1; Ketubot 105b", note := "'Who is wise? One who learns from every person' — intellectual humility (anavah) as precondition for learning." }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 1:1; Shemonah Perakim", note := "Knowledge requires clearing bias and maintaining receptivity to demonstration." }
        ] }
  , { id        := "CE-04"
      title     := "Multi-Hypothesis Comparative Decision Theory & Minimax Regret"
      bookPages := "Part 1, pp. 8–9 fn. 10–11, pp. 65–85"
      tier      := .ethical
      summary   := "Generalizes binary asymmetric stakes to `n` competing hypotheses (`expectedUtility`): strict dominance always wins (`strict_dominance_wins`), comparative elimination of rivals reduces the `n`-state rule identically to the exact 2-state asymmetric-stakes threshold (`elimination_reduces_to_binary`), and asymmetric stakes drive minimax-regret decisions even when probabilities are unknown (`minimax_regret_asymmetry`, `minimax_regret_asymmetry_general`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, pp. 8–9 fn. 10–11 ('51% Rule') & pp. 65–85 (Comparative Religion)", note := "Bridging the binary wager to multi-tradition comparative filtering and worst-case regret." }
        , { kind := .torah,      ref := "Deut 30:19", note := "'I have set before you life and death... therefore choose life' — asymmetric practical stakes." }
        , { kind := .commentary, ref := "R. Yehudah Halevi, Kuzari I:1–25", note := "Systematic multi-hypothesis comparative elimination among rival philosophical and religious claims." }
        ] }
  , { id        := "CE-05"
      title     := "Truth-Seeking Convergence Under Calibration"
      bookPages := "Part 1, pp. 2–10; Appendix pp. 195–197"
      tier      := .deductive
      summary   := "An honest updater calibrated to reality monotonically raises true hypotheses (`calibrated_true_increases_monotonically`), monotonically lowers false hypotheses (`calibrated_false_decreases_monotonically`), and eventually separates truth above `M : 1` and falsehood below `1 : M` from ANY open-minded priors (`calibrated_convergence_separates_any_priors`)."
      sources   :=
        [ { kind := .book,   ref := "Part 1, pp. 2–10; Appendix pp. 195–197", note := "Honest inquiry calibrated to objective evidence converges toward truth regardless of starting skepticism." }
        , { kind := .talmud, ref := "Shabbat 55a; Pirkei Avot 4:1", note := "'The seal of G-d is Truth' (Emet); wisdom is learning openly from reality." }
        , { kind := .torah,  ref := "Deut 4:39", note := "'Know today and take it to your heart' — moving from open inquiry to settled knowledge." }
        ] }
  ]

/-- Verification that every catalog entry is non-empty and properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by decide

end TorahAxioms.Philosophy.CumulativeEpistemology
