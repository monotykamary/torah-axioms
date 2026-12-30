/-!
# Part 1: Philosophical Core & Hidden-Axiom Audit

Formalizes the persistent philosophical arguments bridging
*The Indisputable Truth* (Part 1 & Appendix) and medieval Jewish philosophy
(Maimonides' *Guide for the Perplexed*, Judah Halevi's *Kuzari*).

For each argument, we prove:
1. **What DOES follow** from the stated axioms.
2. **A concrete countermodel** proving what does NOT follow until an extra
   (often hidden) axiom is supplied.
-/

namespace TorahAxioms.Philosophy

/-! ## 1. First Cause / Cosmological Argument (PDF pp. 10–11; Maimonides) -/

/-- An element `g` is uncaused if nothing causes it. -/
def Uncaused {U : Type} (Causes : U → U → Prop) (g : U) : Prop :=
  ∀ x : U, ¬ Causes x g

/-- Reflexive-transitive closure of `Causes` ("is a causal ancestor of"). -/
inductive Ancestor {U : Type} (Causes : U → U → Prop) : U → U → Prop
  | refl (x : U) : Ancestor Causes x x
  | tail {x y z : U} : Ancestor Causes x y → Causes y z → Ancestor Causes x z

/-- Hidden axiom for uniqueness: every pair of entities shares a causal ancestor. -/
def CommonAncestor {U : Type} (Causes : U → U → Prop) : Prop :=
  ∀ x y : U, ∃ z : U, Ancestor Causes z x ∧ Ancestor Causes z y

/--
**Positive Theorem (Existence):**
If the universe is non-empty and admits no infinite backward causal regress
(`WellFounded Causes`), then at least one uncaused cause exists.
-/
theorem exists_uncaused_cause {U : Type} (Causes : U → U → Prop)
    (hne : Nonempty U) (hwf : WellFounded Causes) :
    ∃ g : U, Uncaused Causes g := by
  let ⟨u₀⟩ := hne
  apply Classical.byContradiction
  intro hno
  have hall : ∀ u : U, False := fun u =>
    hwf.induction u fun y ih =>
      let ⟨x, hx⟩ : ∃ x, Causes x y :=
        Classical.byContradiction fun hnone =>
          hno ⟨y, fun x hx => hnone ⟨x, hx⟩⟩
      ih x hx
  exact hall u₀

/--
**Countermodel 1 (No Uniqueness from Well-Foundedness Alone):**
A two-origin world (`Bool` with no causal links) satisfies `Nonempty` and
`WellFounded`, yet has *two distinct* uncaused causes.
So "no infinite regress" alone does NOT prove monotheism.
-/
theorem uncaused_cause_not_necessarily_unique :
    ∃ (U : Type) (Causes : U → U → Prop),
      Nonempty U ∧ WellFounded Causes ∧
      ∃ g₁ g₂ : U, Uncaused Causes g₁ ∧ Uncaused Causes g₂ ∧ g₁ ≠ g₂ := by
  refine ⟨Bool, fun _ _ => False, ⟨true⟩, ?_, true, false, ?_, ?_, by decide⟩
  · constructor
    intro b
    exact Acc.intro b (fun _ h => False.elim h)
  · intro _ h; exact h
  · intro _ h; exact h

/-- Helper: an uncaused element can only have itself as a causal ancestor. -/
theorem ancestor_of_uncaused_eq {U : Type} {Causes : U → U → Prop} {z g : U}
    (hg : Uncaused Causes g) (hanc : Ancestor Causes z g) : z = g := by
  cases hanc with
  | refl => rfl
  | tail _ hy => exact False.elim (hg _ hy)

/--
**Upgraded Theorem (Monotheistic Uniqueness):**
Once we add the hidden axiom `CommonAncestor`, the uncaused cause is *unique*.
-/
theorem unique_uncaused_cause {U : Type} (Causes : U → U → Prop)
    (hne : Nonempty U) (hwf : WellFounded Causes) (hca : CommonAncestor Causes) :
    ∃ g : U, Uncaused Causes g ∧ ∀ g', Uncaused Causes g' → g' = g := by
  obtain ⟨g, hg⟩ := exists_uncaused_cause Causes hne hwf
  refine ⟨g, hg, fun g' hg' => ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hca g' g
  have h1 : z = g' := ancestor_of_uncaused_eq hg' hz1
  have h2 : z = g := ancestor_of_uncaused_eq hg hz2
  rw [← h1, h2]

/--
**Countermodel 2 (Unique Uncaused Cause Need Not Be Personal/Conscious):**
`(Nat, fun a b => a + 1 = b)` has a *unique* uncaused cause (`0`) and satisfies
`CommonAncestor`, yet an impersonal predicate `IsPersonal := fun _ => False` holds
nowhere. Proving agency/mind requires a separate argument (e.g., Design).
-/
theorem unique_uncaused_not_necessarily_personal :
    ∃ (U : Type) (Causes : U → U → Prop) (IsPersonal : U → Prop),
      Nonempty U ∧ WellFounded Causes ∧ CommonAncestor Causes ∧
      (∃ g : U, Uncaused Causes g ∧ (∀ g', Uncaused Causes g' → g' = g) ∧ ¬ IsPersonal g) := by
  let Causes : Nat → Nat → Prop := fun a b => a + 1 = b
  have hwf : WellFounded Causes := by
    constructor
    intro n
    induction n with
    | zero => exact Acc.intro 0 (fun y hy => by simp [Causes] at hy)
    | succ k ih =>
      exact Acc.intro (k + 1) (fun y hy => by
        have hyk : y = k := Nat.succ.inj hy
        subst hyk
        exact ih)
  have hzero : ∀ n : Nat, Ancestor Causes 0 n := by
    intro n
    induction n with
    | zero => exact Ancestor.refl 0
    | succ k ih => exact Ancestor.tail ih rfl
  have hca : CommonAncestor Causes := fun x y => ⟨0, hzero x, hzero y⟩
  have h0_unc : Uncaused Causes 0 := fun x hx => by simp [Causes] at hx
  refine ⟨Nat, Causes, fun _ => False, ⟨0⟩, hwf, hca, 0, h0_unc, ?_, id⟩
  intro g' hg'
  obtain ⟨z, hz1, hz2⟩ := hca g' 0
  rw [← ancestor_of_uncaused_eq hg' hz1, ancestor_of_uncaused_eq h0_unc hz2]


/-! ## 2. The 51% / Asymmetric-Stakes Decision Rule (PDF p. 9, fn. 11) -/

/-- Scaled expected utility (probabilities in integer percent `0..100`). -/
def eu2 (p : Int) (uTrue uFalse : Int) : Int :=
  p * uTrue + (100 - p) * uFalse

/--
**Positive Theorem (Binary Asymmetric Wager):**
In a 2-state world (`GodExists` vs `NoGod`), if observing pays strictly more
when true (`uObsT > uIgnT`) and the upside of observing when true is at least
as large as the cost of observing when false (`uObsT - uIgnT ≥ uIgnF - uObsF`),
then ANY probability `50 < p ≤ 100` makes observing strictly better.
-/
theorem majority_probability_suffices
    (p uObsT uObsF uIgnT uIgnF : Int)
    (hp : p > 50) (hp100 : p ≤ 100)
    (hgain : uObsT > uIgnT)
    (hasym : uObsT - uIgnT ≥ uIgnF - uObsF) :
    eu2 p uObsT uObsF > eu2 p uIgnT uIgnF := by
  unfold eu2
  have h100 : (0 : Int) ≤ 100 - p := by omega
  have hmul : (100 - p) * (uIgnF - uObsF) ≤ (100 - p) * (uObsT - uIgnT) :=
    Int.mul_le_mul_of_nonneg_left hasym h100
  have hpos : (0 : Int) < (p - (100 - p)) * (uObsT - uIgnT) :=
    Int.mul_pos (by omega) (by omega)
  rw [Int.sub_mul] at hpos
  rw [Int.mul_sub, Int.mul_sub] at hmul hpos
  omega

/-- 3-state expected utility: Religion A vs Exclusive Religion B vs No God. -/
def eu3 (pA pB pNone : Int) (uA uB uNone : Int) : Int :=
  pA * uA + pB * uB + pNone * uNone

/--
**Countermodel (Many-Religions Objection):**
Even when `P(SomeGod) = 80% > 50%` (split 40% Religion A / 40% Religion B / 20% Atheism),
symmetric exclusive religions have identical expected utility (`EU(A) = EU(B)`),
so the 51% binary rule CANNOT select a religion without an extra comparative-religion elimination.
-/
theorem many_religions_breaks_binary_wager :
    let pA : Int := 40
    let pB : Int := 40
    let pNone : Int := 20
    pA + pB > 50 ∧ pA + pB + pNone = 100 ∧
    eu3 pA pB pNone 1000 (-1000) (-10) = eu3 pA pB pNone (-1000) 1000 (-10) := by
  decide


/-! ## 3. Kuzari / National Revelation Argument (PDF pp. 65–68 & p. 200) -/

/--
Model a community's claim-strength over generations `t : Nat`
(`0` = private event / no mass claim; `N` = national mass-revelation claim).
-/
def NoSingleGenHoax (hist : Nat → Nat) : Prop :=
  ∀ t, hist (t + 1) ≤ hist t + 1

/-- Strong transmission invariant ("No Broken Telephone", PDF p. 200). -/
def ZeroDrift (hist : Nat → Nat) : Prop :=
  ∀ t, hist (t + 1) = hist t

/--
**Positive Theorem (Kuzari Under Zero-Drift):**
If transmission has strictly zero drift (`ZeroDrift`) and at generation `t`
the community holds a national-revelation claim of strength `N`, then
the event at generation `0` actually had strength `N`.
-/
theorem kuzari_under_zero_drift (hist : Nat → Nat) (hz : ZeroDrift hist) :
    ∀ t, hist t = hist 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ k ih => rw [hz k, ih]

/--
**Countermodel (Gradual Mythogenesis):**
"No single generation can fabricate a national myth overnight" (`NoSingleGenHoax`)
is NOT strong enough for Kuzari! Starting from `0` (private event) and drifting
by just `+1` per generation reaches any claim strength `N` by generation `N`.
This isolates why the book's Appendix *had* to add "Broken Telephone" (`ZeroDrift`).
-/
theorem gradual_drift_breaks_kuzari (N : Nat) :
    ∃ hist : Nat → Nat, hist 0 = 0 ∧ NoSingleGenHoax hist ∧ hist N = N := by
  refine ⟨fun t => t, rfl, fun t => Nat.le_refl (t + 1), rfl⟩


/-! ## 4. Oral Torah Necessity (PDF pp. 31–33) -/

/-- A written spec permits a set of implementations for each commandment. -/
def UnderSpecified {Cmd Impl : Type} (Permitted : Cmd → Impl → Prop) (c : Cmd) : Prop :=
  ∃ i₁ i₂ : Impl, i₁ ≠ i₂ ∧ Permitted c i₁ ∧ Permitted c i₂

/--
**Positive Theorem (Under-Specified Spec Requires External Semantics):**
If a commandment `c` is under-specified by the Written Text (`tefillin`, `tzitzit`,
`melacha`), then no unique canonical practice `Canonical c` can be equivalent to
the Written Text alone—an external disambiguation rule is mathematically required.
-/
theorem underspecified_requires_external_semantics {Cmd Impl : Type}
    (Permitted Canonical : Cmd → Impl → Prop) (c : Cmd)
    (hunder : UnderSpecified Permitted c)
    (huniq : ∀ i₁ i₂, Canonical c i₁ → Canonical c i₂ → i₁ = i₂) :
    ¬ (∀ i, Permitted c i ↔ Canonical c i) := by
  intro heq
  obtain ⟨i₁, i₂, hne, hp1, hp2⟩ := hunder
  have hc1 : Canonical c i₁ := (heq i₁).mp hp1
  have hc2 : Canonical c i₂ := (heq i₂).mp hp2
  exact hne (huniq i₁ i₂ hc1 hc2)

/--
**Countermodel (External Semantics Need Not Uniquely Identify Its Historical Author):**
Knowing that a written spec (`fun _ _ => True`) admits two distinct valid resolvers
(`true` = e.g. Sinaitic Oral Law, `false` = e.g. later human convention) shows that
under-specification proves *need for an oral/external tradition*, not by itself
which historical source authored it (that requires the Sinai/transmission axioms).
-/
theorem external_semantics_source_underdetermined :
    ∃ (Cmd Impl : Type) (Permitted : Cmd → Impl → Prop) (r₁ r₂ : Cmd → Impl),
      (∀ c, Permitted c (r₁ c)) ∧
      (∀ c, Permitted c (r₂ c)) ∧
      (∃ c, r₁ c ≠ r₂ c) := by
  refine ⟨Unit, Bool, fun _ _ => True, fun _ => true, fun _ => false,
          fun _ => trivial, fun _ => trivial, ⟨(), by decide⟩⟩


/-! ## 5. Rambam's 13 Principles as a Structured Target Axiom Bundle (PDF p. 163) -/

/--
The 3-cluster architecture of Maimonides' 13 Principles (PDF p. 162–163).
Notice how Part 1's arguments attempt to discharge Clusters 1 & 2, while
Cluster 3 rests primarily on prophetic/revelation trust.
-/
structure Rambam13 (U : Type) where
  -- Cluster 1: Existence, Unity, Incorporeality, Eternity, Exclusive Worship
  Creator : U
  causes : U → U → Prop
  p1_exists_and_creates : Uncaused causes Creator
  p2_unique : ∀ g, Uncaused causes g → g = Creator
  p3_incorporeal : Prop
  p4_eternal : Prop
  p5_exclusive_worship : Prop
  -- Cluster 2: Prophecy, Moses' uniqueness, Sinai Divinity, Immutability
  p6_prophecy : Prop
  p7_moses_supreme : Prop
  p8_torah_from_heaven : Prop
  p9_torah_immutable : Prop
  -- Cluster 3: Omniscience, Reward/Punishment, Messiah, Resurrection
  p10_omniscience : Prop
  p11_reward_and_punishment : Prop
  p12_messiah : Prop
  p13_resurrection : Prop

end TorahAxioms.Philosophy
