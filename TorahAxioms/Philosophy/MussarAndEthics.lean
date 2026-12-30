import TorahAxioms.Kernel

/-!
# TorahAxioms.Philosophy.MussarAndEthics

A formalization of six enduring universal ethical architectures spanning the Written Torah,
Mishnah (*Pirkei Avot*, *Sanhedrin*), Midrash (*Bereishit Rabbah*, *Sifra*), and
Talmud (*Shabbat*, *Sanhedrin*, *Pesachim*, *Yoma*, *Yerushalmi Nedarim*):

1. **Rabbi Akiva vs. Ben Azzai** (*Sifra Kedoshim* 2:4; *Yerushalmi Nedarim* 9:4;
   *Bereishit Rabbah* 24:7): The *Reciprocity Loophole* under self-contempt and how
   *Tzelem Elokim* (*Gen.* 5:1) unconditionally closes it.
2. **Hillel's Three-Part Ethical Tension** (*Pirkei Avot* 1:14): Agency, altruism, and
   urgency as simultaneous non-negotiable coordinates of a balanced moral life.
3. **Ben Zoma's Four Definitions** (*Pirkei Avot* 4:1): True wisdom (humble universal
   learning), true might (self-mastery over impulse), true wealth (rejoicing in one's
   portion), and true honor (honoring all creations).
4. **Infinite / Non-Fungible Worth of a Single Human Life** (*Mishnah Sanhedrin* 4:5;
   *Bavli Sanhedrin* 37a): Non-Archimedean superiority of a human life over all finite
   material wealth, and the **Mint-Coin Uniqueness Theorem** justifying
   *"Bishvili nivra ha-olam"* ("For my sake the world was created") without arrogance.
5. ***Pikuach Nefesh* (*Yoma* 85b — *"V'chai Bahem"*) & The 3 Cardinal Boundaries**
   (*Sanhedrin* 74a; *Pesachim* 25b): The Halakhic priority lattice and **Rava's
   Blood-Symmetry Proof** (*"Mai chazit d'dama didach sumak tfei?"*).
6. **Hillel's Golden Rule** (*Shabbat* 31a) & ***V'Ahavta*** (*Leviticus* 19:18):
   Negative reciprocity, irreflexivity, bilateral symmetry, and the structural bridge
   from non-harm to active love (*"the rest is commentary — go study"*).
-/

namespace TorahAxioms.Philosophy.MussarAndEthics

open TorahAxioms

/-! ## 1. Rabbi Akiva vs. Ben Azzai: Reciprocity vs. *Tzelem Elokim*
(*Leviticus* 19:18; *Genesis* 5:1; *Sifra Kedoshim* 2:4; *Yerushalmi Nedarim* 9:4;
 *Bereishit Rabbah* 24:7) -/

/--
Rabbi Akiva's *Kelal Gadol* (*Leviticus* 19:18 — *"Love your neighbor as yourself"*),
modeled in its baseline comparative form: agent `a` must treat every neighbor `b`
at least as well as `a` treats themselves.
-/
def ReciprocityRule {α : Type} (selfTreatment : α → Nat) (treat : α → α → Nat) : Prop :=
  ∀ a b : α, selfTreatment a ≤ treat a b

/--
Self-contempt / loss of self-regard: an agent `a` holds `selfRespect a = false`
and consequently treats themselves with zero dignity (`selfTreatment a = 0`).
-/
def HasSelfContempt {α : Type} (selfRespect : α → Bool) (selfTreatment : α → Nat)
    (a : α) : Prop :=
  selfRespect a = false ∧ selfTreatment a = 0

/--
Ben Azzai's even greater *Kelal Gadol* (*Genesis* 5:1 — *"This is the book of the
generations of Adam... in the likeness of God He made him"*):
treatment of `b` is anchored unconditionally in `b`'s own intrinsic dignity
(`intrinsicDignity b`), independent of `a`'s psychological state or self-regard.
-/
def TzelemElokimRule {α : Type} (intrinsicDignity : α → Nat) (treat : α → α → Nat) : Prop :=
  ∀ a b : α, intrinsicDignity b ≤ treat a b

/--
**The *Bereishit Rabbah* 24:7 Loophole Lemma (Local Form):**
Whenever an agent `a` despises themselves (`selfTreatment a = 0`), degrading `b` to `0`
still satisfies naive reciprocity (`selfTreatment a ≤ 0`).
*"Do not say: Since I have been disgraced, let my neighbor be disgraced along with me!"*
-/
theorem reciprocity_allows_degradation_given_self_contempt {α : Type}
    (selfRespect : α → Bool) (selfTreatment : α → Nat) (a : α)
    (hContempt : HasSelfContempt selfRespect selfTreatment a) :
    selfTreatment a ≤ 0 := by
  rw [hContempt.2]
  exact Nat.le_refl 0

/--
**The *Bereishit Rabbah* 24:7 Loophole Theorem (`reciprocity_loophole_under_self_contempt`):**
There exists a concrete moral system where:
- Naive `ReciprocityRule` holds universally (`∀ x y, selfTreatment x ≤ treat x y`),
- Every person possesses strictly positive intrinsic dignity (`intrinsicDignity y > 0`),
- Yet an agent `a` in self-contempt (`selfRespect a = false`) degrades neighbor `b`
  to zero (`treat a b = 0 < intrinsicDignity b`) without violating `ReciprocityRule`!

This formally demonstrates why *Bereishit Rabbah* 24:7 and *Yerushalmi Nedarim* 9:4
warn that unanchored reciprocity collapses whenever an actor despises themselves.
-/
theorem reciprocity_loophole_under_self_contempt :
    ∃ (α : Type) (selfRespect : α → Bool) (selfTreatment intrinsicDignity : α → Nat)
      (treat : α → α → Nat) (a b : α),
      a ≠ b ∧
      ReciprocityRule selfTreatment treat ∧
      HasSelfContempt selfRespect selfTreatment a ∧
      0 < intrinsicDignity b ∧
      treat a b = 0 ∧
      treat a b < intrinsicDignity b := by
  refine ⟨Bool, fun _ => false, fun _ => 0, fun _ => 1, fun _ _ => 0, true, false,
          by decide, ?_, ⟨rfl, rfl⟩, by decide, rfl, by decide⟩
  intro _ _
  exact Nat.le_refl 0

/--
**Ben Azzai's Closure Theorem (`tzelem_elokim_closes_loophole`):**
Under `TzelemElokimRule` (*Genesis* 5:1; *Bereishit Rabbah* 24:7 — Rabbi Tanchuma:
*"Know Whom you are disgracing: in the likeness of God He made him"*),
even when agent `a` suffers total self-contempt (`selfRespect a = false` and
`selfTreatment a = 0`), every neighbor `b` with positive intrinsic dignity is
strictly protected from degradation (`intrinsicDignity b ≤ treat a b` and `0 < treat a b`).
-/
theorem tzelem_elokim_closes_loophole {α : Type}
    (selfRespect : α → Bool) (selfTreatment intrinsicDignity : α → Nat)
    (treat : α → α → Nat) (a b : α)
    (hTzelem : TzelemElokimRule intrinsicDignity treat)
    (_hContempt : HasSelfContempt selfRespect selfTreatment a)
    (hPos : 0 < intrinsicDignity b) :
    intrinsicDignity b ≤ treat a b ∧ 0 < treat a b := by
  have hBound : intrinsicDignity b ≤ treat a b := hTzelem a b
  exact ⟨hBound, Nat.lt_of_lt_of_le hPos hBound⟩

/--
**Synthesis Theorem (`tzelem_elokim_implies_reciprocity_when_self_respecting`):**
When all humans share equal intrinsic dignity (`∀ x y, intrinsicDignity x = intrinsicDignity y`,
universal *Tzelem Elokim*) and each self-respecting agent calibrates self-treatment to
that shared dignity (`selfTreatment a ≤ intrinsicDignity a`), Ben Azzai's principle
strictly entails Rabbi Akiva's reciprocity (`selfTreatment a ≤ treat a b`).
Thus *Tzelem Elokim* strictly subsumes calibrated reciprocity while closing its loophole.
-/
theorem tzelem_elokim_implies_reciprocity_when_self_respecting {α : Type}
    (selfTreatment intrinsicDignity : α → Nat) (treat : α → α → Nat)
    (hTzelem : TzelemElokimRule intrinsicDignity treat)
    (hEqualDignity : ∀ x y : α, intrinsicDignity x = intrinsicDignity y)
    (hCalibrated : ∀ a : α, selfTreatment a ≤ intrinsicDignity a) :
    ReciprocityRule selfTreatment treat := by
  intro a b
  have h1 : selfTreatment a ≤ intrinsicDignity a := hCalibrated a
  have h2 : intrinsicDignity a = intrinsicDignity b := hEqualDignity a b
  have h3 : intrinsicDignity b ≤ treat a b := hTzelem a b
  rw [h2] at h1
  exact Nat.le_trans h1 h3

/-- The two classical candidates for the *Kelal Gadol BaTorah* (Great Principle of the Torah). -/
inductive KelalGadol where
  | vahavta       -- Leviticus 19:18 ("Love your neighbor as yourself")
  | tzelemElokim  -- Genesis 5:1 ("This is the book of the generations of Adam... in the image of God")
  deriving DecidableEq, Repr

/--
Classical *Machloket* between Rabbi Akiva and Ben Azzai on the foundational principle
of Torah ethics (*Sifra Kedoshim* 2:4; *Yerushalmi Nedarim* 9:4; *Bereishit Rabbah* 24:7).
Both principles stand side by side: *V'Ahavta* supplies felt relational empathy, while
*Tzelem Elokim* supplies the unconditional ontological floor of human dignity.
-/
def akivaVsBenAzzaiMachloket : Machloket KelalGadol :=
  { topic      := "The Foundational Principle of the Torah (Kelal Gadol BaTorah)"
  , authorityA := "Rabbi Akiva"
  , readingA   := .vahavta
  , authorityB := "Ben Azzai"
  , readingB   := .tzelemElokim
  , source     :=
    { kind := .midrash
    , ref  := "Bereishit Rabbah 24:7; Sifra Kedoshim 2:4; Yerushalmi Nedarim 9:4"
    , note := "R. Akiva cites Lev. 19:18 ('Love your neighbor as yourself'); Ben Azzai cites Gen. 5:1 ('in the likeness of God He made him'), closing the self-contempt loophole."
    }
  }


/-! ## 2. Hillel's Three-Part Ethical Tension (*Pirkei Avot* 1:14) -/

/--
An agent's ethical life posture capturing Hillel's three-part aphorism (*Pirkei Avot* 1:14):
- `selfStewardship`: personal moral agency & self-responsibility ("If I am not for myself, who will be for me?")
- `otherCare`: care, service, and responsibility toward others ("When I am [only] for myself, what am I?")
- `delay`: steps of postponement before acting (`0` = acting now: "And if not now, when?")
-/
structure LifePosture where
  selfStewardship : Nat
  otherCare       : Nat
  delay           : Nat
  deriving DecidableEq, Repr

/-- Hillel's First Test (*Im ein ani li, mi li*): nonzero personal moral agency. -/
def passesAgencyTest (p : LifePosture) : Prop :=
  0 < p.selfStewardship

/-- Hillel's Second Test (*U'kheshe'ani l'atzmi, mah ani*): nonzero care for others. -/
def passesAltruismTest (p : LifePosture) : Prop :=
  0 < p.otherCare

/-- Hillel's Third Test (*V'im lo achshav, eimatai*): immediate action without deferral. -/
def passesUrgencyTest (p : LifePosture) : Prop :=
  p.delay = 0

/-- A posture achieves Hillel's ethical equilibrium iff it satisfies all three demands together. -/
def isBalancedPosture (p : LifePosture) : Prop :=
  passesAgencyTest p ∧ passesAltruismTest p ∧ passesUrgencyTest p

/-- Decidable Boolean checker for Hillel's balanced posture. -/
def hillelBalancedB (p : LifePosture) : Bool :=
  (0 < p.selfStewardship) && (0 < p.otherCare) && (p.delay == 0)

theorem hillelBalancedB_iff (p : LifePosture) :
    hillelBalancedB p = true ↔ isBalancedPosture p := by
  unfold hillelBalancedB isBalancedPosture passesAgencyTest passesAltruismTest passesUrgencyTest
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/--
**Theorem (`balanced_posture_characterization`):**
Hillel's ethical equilibrium holds iff `selfStewardship > 0 ∧ otherCare > 0 ∧ delay = 0`.
-/
theorem balanced_posture_characterization (p : LifePosture) :
    isBalancedPosture p ↔ p.selfStewardship > 0 ∧ p.otherCare > 0 ∧ p.delay = 0 := by
  rfl

/--
**Theorem (`self_neglect_fails_hillel`):**
Total self-neglect (`selfStewardship = 0`) fails Hillel's first test — no matter how
large `otherCare` is or how immediate the action (`delay = 0`).
-/
theorem self_neglect_fails_hillel (otherCare : Nat) :
    ¬ isBalancedPosture ⟨0, otherCare, 0⟩ := by
  intro ⟨hAgency, _, _⟩
  exact Nat.lt_irrefl 0 hAgency

/--
**Theorem (`egoism_fails_hillel`):**
Pure self-absorption (`otherCare = 0`) fails Hillel's second test — no matter how
strong `selfStewardship` is or how immediate the action (`delay = 0`).
-/
theorem egoism_fails_hillel (selfStewardship : Nat) :
    ¬ isBalancedPosture ⟨selfStewardship, 0, 0⟩ := by
  intro ⟨_, hAltruism, _⟩
  exact Nat.lt_irrefl 0 hAltruism

/--
**Theorem (`postponement_fails_hillel`):**
Any positive deferral (`delay > 0`) fails Hillel's third test — even when both
`selfStewardship > 0` and `otherCare > 0` are genuinely held in intention.
-/
theorem postponement_fails_hillel (p : LifePosture) (hDelay : 0 < p.delay) :
    ¬ isBalancedPosture p := by
  intro ⟨_, _, hNow⟩
  rw [hNow] at hDelay
  exact Nat.lt_irrefl 0 hDelay

/--
**Theorem (`perpetual_deferral_never_acts`):**
A procrastinator whose policy at every time `t : Nat` maintains a constant positive
delay `d > 0` ("I will begin tomorrow") never reaches a balanced posture at *any* time `t`.
-/
theorem perpetual_deferral_never_acts (s o d : Nat) (hd : 0 < d) :
    ∀ _t : Nat, ¬ isBalancedPosture ⟨s, o, d⟩ := by
  intro _
  exact postponement_fails_hillel ⟨s, o, d⟩ hd

/--
**Theorem (`hillel_tension_is_consistent`):**
Hillel's three demands are a creative tension, not a contradiction: a balanced life
posture exists (`selfStewardship = 1`, `otherCare = 1`, `delay = 0`).
-/
theorem hillel_tension_is_consistent :
    ∃ p : LifePosture, isBalancedPosture p := by
  exact ⟨⟨1, 1, 0⟩, Nat.zero_lt_one, Nat.zero_lt_one, rfl⟩


/-! ## 3. Ben Zoma's Four Definitions (*Pirkei Avot* 4:1) -/

/-! ### 3A. Wise (*Chacham*): Learns from Every Person (*Psalms* 119:99) -/

/--
Total insight gathered from a list of people `people` under a filter `accepts : α → Bool`
(representing whether the learner is humble enough to learn from person `p`).
-/
def gatheredInsight {α : Type} (accepts : α → Bool) (insight : α → Nat) : List α → Nat
  | []      => 0
  | p :: ps => (if accepts p then insight p else 0) + gatheredInsight accepts insight ps

/-- Ben Zoma's *Chacham* accepts insight from every person without status filtering. -/
def chachamFilter {α : Type} : α → Bool := fun _ => true

/-- Single-source dominance: the *Chacham* absorbs at least every individual's insight. -/
def IsChacham {α : Type} (knowledge : Nat) (insight : α → Nat) : Prop :=
  ∀ p : α, insight p ≤ knowledge

/--
**Theorem (`chacham_weakly_dominates_any_filter`):**
For any population `people` and any selective filter `selective` (filtering by prestige,
age, or ego), the *Chacham* who learns from everyone acquires at least as much insight.
-/
theorem chacham_weakly_dominates_any_filter {α : Type}
    (selective : α → Bool) (insight : α → Nat) (people : List α) :
    gatheredInsight selective insight people ≤ gatheredInsight chachamFilter insight people := by
  induction people with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    unfold gatheredInsight chachamFilter
    cases selective p with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      simp only [↓reduceIte]
      exact Nat.add_le_add_left ih (insight p)

/--
**Theorem (`chacham_strictly_dominates_selective_learner` — *Pirkei Avot* 4:1; *Psalms* 119:99):**
Whenever a selective learner rejects even *one* person `p ∈ people` who carries a
positive insight (`insight p > 0`), the *Chacham* who learns from every person
**strictly dominates** the selective learner in total acquired wisdom!
-/
theorem chacham_strictly_dominates_selective_learner {α : Type}
    (selective : α → Bool) (insight : α → Nat) (people : List α)
    (p : α) (hMem : p ∈ people) (hRej : selective p = false) (hPos : 0 < insight p) :
    gatheredInsight selective insight people < gatheredInsight chachamFilter insight people := by
  induction people with
  | nil => cases hMem
  | cons q qs ih =>
    have hWeak := chacham_weakly_dominates_any_filter selective insight qs
    cases hMem with
    | head =>
      simp only [gatheredInsight, hRej, chachamFilter, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add] at hWeak ⊢
      omega
    | tail _ hInTail =>
      have hStrictTail := ih hInTail
      simp only [gatheredInsight, chachamFilter, ↓reduceIte] at hStrictTail ⊢
      cases selective q with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
      | true =>
        simp only [↓reduceIte]
        omega

/--
**Theorem (`chacham_leaves_no_insight_unlearned`):**
A *Chacham* satisfying `IsChacham knowledge insight` never has less knowledge than
any person's insight (`¬ ∃ p, knowledge < insight p`).
-/
theorem chacham_leaves_no_insight_unlearned {α : Type}
    (knowledge : Nat) (insight : α → Nat) (hChacham : IsChacham knowledge insight) :
    ¬ ∃ p : α, knowledge < insight p := by
  intro ⟨p, hlt⟩
  have hle := hChacham p
  omega


/-! ### 3B. Mighty (*Gibbor*): Conquers One's Own Impulse (*Proverbs* 16:32) -/

/--
Strength profile distinguishing Ben Zoma's internal self-mastery (`conqueredImpulse`,
*moshel b'rucho*) from external martial conquest (`citiesConquered`, *loched ir*).
-/
structure StrengthProfile where
  conqueredImpulse : Bool
  citiesConquered  : Nat
  deriving DecidableEq, Repr

/--
Ben Zoma's lexicographic ordering of true might (*Pirkei Avot* 4:1; *Proverbs* 16:32:
*"He who rules his spirit is better than he who captures a city"*):
`a` is strictly outranked by `b` (`benZomaWeaker a b`) whenever `b` has conquered
their own impulse while `a` has not, or they share internal mastery status and `b`
has achieved greater external mastery.
-/
def benZomaWeaker (a b : StrengthProfile) : Prop :=
  (a.conqueredImpulse = false ∧ b.conqueredImpulse = true) ∨
  (a.conqueredImpulse = b.conqueredImpulse ∧ a.citiesConquered < b.citiesConquered)

/--
**Theorem (`self_mastery_outranks_any_external_conquest` — *Pirkei Avot* 4:1; *Proverbs* 16:32):**
For EVERY `n : Nat`, an agent who conquers their own impulse (*Yetzer*) — even having
conquered zero cities — strictly outranks an external conqueror of `n` cities who
remains enslaved to their own impulse.
-/
theorem self_mastery_outranks_any_external_conquest (n : Nat) :
    benZomaWeaker ⟨false, n⟩ ⟨true, 0⟩ := by
  left
  exact ⟨rfl, rfl⟩

/-- `benZomaWeaker` is irreflexive (no one strictly outranks themselves). -/
theorem benZomaWeaker_irrefl (a : StrengthProfile) : ¬ benZomaWeaker a a := by
  intro h
  cases h with
  | inl h1 =>
    rw [h1.1] at h1
    cases h1.2
  | inr h2 =>
    exact Nat.lt_irrefl _ h2.2

/-- `benZomaWeaker` is transitive (forms a strict partial order of moral strength). -/
theorem benZomaWeaker_trans {a b c : StrengthProfile}
    (hab : benZomaWeaker a b) (hbc : benZomaWeaker b c) :
    benZomaWeaker a c := by
  cases hab with
  | inl hab1 =>
    cases hbc with
    | inl hbc1 =>
      rw [hab1.2] at hbc1
      cases hbc1.1
    | inr hbc2 =>
      left
      exact ⟨hab1.1, hbc2.1.symm.trans hab1.2⟩
  | inr hab2 =>
    cases hbc with
    | inl hbc1 =>
      left
      exact ⟨hab2.1.trans hbc1.1, hbc1.2⟩
    | inr hbc2 =>
      right
      exact ⟨hab2.1.trans hbc2.1, Nat.lt_trans hab2.2 hbc2.2⟩


/-! ### 3C. Rich (*Ashir*): Rejoices in One's Portion (*Psalms* 128:2) -/

/-- An agent's material portion vs. perceived desire. -/
structure PortionState where
  portion : Nat
  desire  : Nat
  deriving DecidableEq, Repr

/-- Subjective shortfall (`desire - portion`, saturating at `0`). -/
def subjectiveDeficit (s : PortionState) : Nat :=
  s.desire - s.portion

/-- Ben Zoma's *Ashir* (*HaSameach B'Chelko*): desire does not exceed one's portion. -/
def IsAshir (s : PortionState) : Prop :=
  s.desire ≤ s.portion

/--
**Theorem (`ashir_iff_zero_deficit` — *Pirkei Avot* 4:1):**
Rejoicing in one's portion (`desire ≤ portion`) is necessary and sufficient for
zero subjective poverty (`subjectiveDeficit s = 0`).
-/
theorem ashir_iff_zero_deficit (s : PortionState) :
    IsAshir s ↔ subjectiveDeficit s = 0 := by
  unfold IsAshir subjectiveDeficit
  omega

/--
**Theorem (`content_modesty_beats_insatiable_wealth`):**
A person with modest means `p` who rejoices in their portion (`desire ≤ p`) has strictly
lower subjective deficit than an insatiable magnate with *any* fortune `fortune` whose
desire exceeds their fortune by `gap > 0`.
-/
theorem content_modesty_beats_insatiable_wealth (p d fortune gap : Nat)
    (hContent : d ≤ p) (hGap : 0 < gap) :
    subjectiveDeficit ⟨p, d⟩ < subjectiveDeficit ⟨fortune, fortune + gap⟩ := by
  simp only [subjectiveDeficit]
  omega


/-! ### 3D. Honored (*Mechubad*): Honors All Creations (*1 Samuel* 2:30) -/

/-- Interpersonal posture toward fellow creations (*Pirkei Avot* 4:1; *1 Samuel* 2:30). -/
inductive DignityStance where
  | honor  -- *Mechabed et ha-beriyot*
  | scorn  -- *Bozeh* (disparaging others)
  deriving DecidableEq, Repr

/--
Dignity payoff capturing *1 Samuel* 2:30 (*"For those who honor Me I will honor,
and those who despise Me shall be lightly esteemed"*):
- Mutual honor `(honor, honor)` achieves maximal reciprocal dignity (`3`).
- Honoring another even when met with scorn `(honor, scorn)` preserves integrity (`2`).
- Scorning an honorable person `(scorn, honor)` diminishes the scorner's own standing (`1`).
- Mutual scorn `(scorn, scorn)` collapses into degradation (`0`).
-/
def honorPayoff : DignityStance → DignityStance → Nat
  | .honor, .honor => 3
  | .honor, .scorn => 2
  | .scorn, .honor => 1
  | .scorn, .scorn => 0

/--
**Theorem (`honoring_creations_strictly_dominant` — *Pirkei Avot* 4:1; *1 Samuel* 2:30):**
Honoring fellow creations strictly dominates scorning them against *every* stance
adopted by the other person.
-/
theorem honoring_creations_strictly_dominant (other : DignityStance) :
    honorPayoff .scorn other < honorPayoff .honor other := by
  cases other <;> decide

/--
**Theorem (`mutual_honor_unique_equilibrium`):**
`(.honor, .honor)` is a strict Nash equilibrium and strictly maximizes total
reciprocal dignity (`6`) over all other strategy pairs.
-/
theorem mutual_honor_unique_equilibrium :
    (∀ a : DignityStance, a ≠ .honor → honorPayoff a .honor < honorPayoff .honor .honor) ∧
    (∀ a b : DignityStance, (a, b) ≠ (.honor, .honor) →
      honorPayoff a b + honorPayoff b a < honorPayoff .honor .honor + honorPayoff .honor .honor) := by
  constructor
  · intro a ha
    cases a
    · exact absurd rfl ha
    · decide
  · intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · decide
    · decide
    · decide


/-! ## 4. Infinite / Non-Fungible Worth of a Single Human Life
(*Mishnah Sanhedrin* 4:5; *Bavli Sanhedrin* 37a) -/

/-! ### 4A. Non-Archimedean Value of Human Life vs. Material Wealth -/

/--
Lexicographic valuation pairing human lives (`lives`) with finite material wealth (`material`).
Captures *Mishnah Sanhedrin* 4:5's structural chasm between monetary law (*dinei mamonot*,
where money buys restitution) and capital law (*dinei nefashot*, where a single life
is worth an entire world).
-/
structure LifeValue where
  lives    : Nat
  material : Nat
  deriving DecidableEq, Repr

/-- Strict lexicographic ordering: lives strictly dominate any finite material quantity. -/
def LifeValue.lt (x y : LifeValue) : Prop :=
  x.lives < y.lives ∨ (x.lives = y.lives ∧ x.material < y.material)

/-- Purely material wealth `m` with zero human lives. -/
def materialOnly (m : Nat) : LifeValue := ⟨0, m⟩

/-- A single human life with zero accompanying material possessions. -/
def singleLife : LifeValue := ⟨1, 0⟩

/--
**Non-Archimedean Life Worth Theorem (`material_never_outweighs_single_life`):**
For EVERY finite material wealth `m : Nat` (no matter how astronomically large),
`materialOnly m` is strictly less than `singleLife`.
No sum of money or material possessions can purchase, compensate, or outweigh a single life.
-/
theorem material_never_outweighs_single_life (m : Nat) :
    LifeValue.lt (materialOnly m) singleLife := by
  left
  exact Nat.zero_lt_one

/--
**General Tradeoff Impossibility (`no_material_compensates_life_loss`):**
Losing even one life (`n` vs `n + 1`) can never be offset by gaining any finite
material wealth `m₁` vs `m₂`.
-/
theorem no_material_compensates_life_loss (n m₁ m₂ : Nat) :
    LifeValue.lt ⟨n, m₁⟩ ⟨n + 1, m₂⟩ := by
  left
  exact Nat.lt_succ_self n

/-- `LifeValue.lt` is irreflexive. -/
theorem lifeValue_lt_irrefl (x : LifeValue) : ¬ LifeValue.lt x x := by
  intro h
  cases h with
  | inl h1 => exact Nat.lt_irrefl _ h1
  | inr h2 => exact Nat.lt_irrefl _ h2.2

/-- `LifeValue.lt` is transitive. -/
theorem lifeValue_lt_trans {x y z : LifeValue}
    (hxy : LifeValue.lt x y) (hyz : LifeValue.lt y z) :
    LifeValue.lt x z := by
  cases hxy with
  | inl h1 =>
    cases hyz with
    | inl h2 => left; exact Nat.lt_trans h1 h2
    | inr h2 => left; rw [← h2.1]; exact h1
  | inr h1 =>
    cases hyz with
    | inl h2 => left; rw [h1.1]; exact h2
    | inr h2 => right; exact ⟨h1.1.trans h2.1, Nat.lt_trans h1.2 h2.2⟩


/-! ### 4B. The Mint-Coin Uniqueness Theorem (*Sanhedrin* 37a) -/

/--
A minting process stamping each individual index `i : I` with a resulting identity/form `O`.
-/
structure Mint (I O : Type) where
  stamp : I → O

/--
**Human Mint (*Sanhedrin* 37a):**
A human ruler stamps many coins with one die and all coins come out identical.
-/
def IsHumanMint {I O : Type} (m : Mint I O) : Prop :=
  ∀ i j : I, m.stamp i = m.stamp j

/--
**Divine Stamp of Adam (*Sanhedrin* 37a):**
The Holy One, Blessed be He, stamps every human being with the die of the first Adam,
yet not one individual is identical to another (`stamp` is injective).
-/
def IsDivineStamp {I O : Type} (m : Mint I O) : Prop :=
  ∀ i j : I, i ≠ j → m.stamp i ≠ m.stamp j

/--
**Theorem (`human_mint_coins_fungible`):**
In a human mint, any coin `i` can be perfectly replaced by another coin `j` with
identical stamp (`m.stamp j = m.stamp i`).
-/
theorem human_mint_coins_fungible {I O : Type} (m : Mint I O)
    (hHuman : IsHumanMint m) (i j : I) :
    m.stamp j = m.stamp i :=
  hHuman j i

/--
**The Mint-Coin Uniqueness Theorem (`divine_stamp_irreplaceable` — *Sanhedrin* 37a):**
Under the Divine stamp of Adam (`IsDivineStamp`), every individual `i` bears a soul
signature that NO other individual `j ≠ i` can duplicate — each person is strictly
non-fungible and irreplaceable.
-/
theorem divine_stamp_irreplaceable {I O : Type} (m : Mint I O)
    (hDivine : IsDivineStamp m) (i : I) :
    ¬ ∃ j : I, j ≠ i ∧ m.stamp j = m.stamp i := by
  intro ⟨j, hne, heq⟩
  exact hDivine j i hne heq

/--
**Theorem (`human_and_divine_mints_disjoint`):**
Whenever a population contains at least two distinct individuals, a mint cannot be
simultaneously a human (constant) mint and a Divine (injective) stamp.
-/
theorem human_and_divine_mints_disjoint {I O : Type} (m : Mint I O)
    (i j : I) (hne : i ≠ j) :
    ¬ (IsHumanMint m ∧ IsDivineStamp m) := by
  intro ⟨hHuman, hDivine⟩
  exact hDivine i j hne (hHuman i j)

/--
**Theorem (`bishvili_nivra_haolam_without_arrogance` — *Mishnah Sanhedrin* 4:5; *Sanhedrin* 37a):**
Every human being simultaneously satisfies:
1. **Shared Ancestry / Equal Dignity:** All descend from the single progenitor Adam
   (`progenitor i = progenitor j`, *"so that no one may say: my ancestor is greater than yours"*).
2. **Irreplaceable Cosmic Uniqueness:** Every soul is strictly unique
   (`i ≠ j → soul i ≠ soul j`, *"therefore every person must say: For my sake the world was created"*).

Constructive proof that radical humility (shared root) and cosmic significance
(unique irreplaceable soul) co-exist without contradiction!
-/
theorem bishvili_nivra_haolam_without_arrogance :
    ∃ (Soul Root : Type) (progenitor : Nat → Root) (soul : Nat → Soul),
      (∀ i j : Nat, progenitor i = progenitor j) ∧
      (∀ i j : Nat, i ≠ j → soul i ≠ soul j) := by
  refine ⟨Nat, Unit, fun _ => (), fun i => i, fun _ _ => rfl, fun _ _ hne => hne⟩


/-! ## 5. *Pikuach Nefesh* (*Yoma* 85b — *"V'chai Bahem"*) & The 3 Cardinal Boundaries
(*Sanhedrin* 74a; *Pesachim* 25b) -/

/-- Representative Halakhic domains tested under mortal danger (*Pikuach Nefesh*). -/
inductive MitzvahDomain where
  | shabbat
  | kashrut
  | yomKippurFasting
  | generalRitual
  | idolatry                 -- *Avodah Zarah*
  | forbiddenSexualViolence  -- *Gilui Arayot*
  | murder                   -- *Shefichut Damim*
  deriving DecidableEq, Repr

/-- Whether a domain belongs to the 3 non-negotiable cardinal boundaries (*Sanhedrin* 74a). -/
def isCardinalBoundary : MitzvahDomain → Bool
  | .idolatry                => true
  | .forbiddenSexualViolence => true
  | .murder                  => true
  | _                        => false

/-- Halakhic ruling under mortal danger (*Sanhedrin* 74a — Upper Chamber of Nitza in Lod). -/
inductive MortalDangerRuling where
  | yaavorValYehareg  -- Transgress and do NOT be killed (*Pikuach Nefesh* overrides)
  | yeharegValYaavor  -- Be killed and do NOT transgress (3 cardinal boundaries)
  deriving DecidableEq, Repr

/-- Exact Halakhic priority rank: normal mitzvot (`1`) < saving life (`2`) < cardinal boundaries (`3`). -/
def lifePriority : Nat := 2

def halakhicPriority (m : MitzvahDomain) : Nat :=
  if isCardinalBoundary m then 3 else 1

/-- Halakhic ruling induced by comparing `halakhicPriority m` against `lifePriority`. -/
def pikuachNefeshRuling (m : MitzvahDomain) : MortalDangerRuling :=
  if halakhicPriority m < lifePriority then .yaavorValYehareg else .yeharegValYaavor

/--
**Theorem (`vchai_bahem_overrides_normal_mitzvot` — *Leviticus* 18:5; *Yoma* 85b):**
Shmuel's irrefutable proof (*"And live by them — and NOT die by them"*):
saving a human life strictly overrides Shabbat, Kashrut, Yom Kippur fasting,
and general ritual prohibitions.
-/
theorem vchai_bahem_overrides_normal_mitzvot :
    pikuachNefeshRuling .shabbat = .yaavorValYehareg ∧
    pikuachNefeshRuling .kashrut = .yaavorValYehareg ∧
    pikuachNefeshRuling .yomKippurFasting = .yaavorValYehareg ∧
    pikuachNefeshRuling .generalRitual = .yaavorValYehareg ∧
    halakhicPriority .shabbat < lifePriority ∧
    halakhicPriority .kashrut < lifePriority ∧
    halakhicPriority .yomKippurFasting < lifePriority ∧
    halakhicPriority .generalRitual < lifePriority := by
  decide

/--
**Theorem (`cardinal_boundaries_exact_characterization` — *Sanhedrin* 74a):**
In the priority lattice, *Yehareg v'al Ya'avor* applies if and only if the domain is
one of the three cardinal boundaries: idolatry, forbidden sexual violence, or murder.
-/
theorem cardinal_boundaries_exact_characterization (m : MitzvahDomain) :
    pikuachNefeshRuling m = .yeharegValYaavor ↔
      m = .idolatry ∨ m = .forbiddenSexualViolence ∨ m = .murder := by
  cases m <;> decide

/--
**Theorem (`pikuach_nefesh_priority_dichotomy`):**
Every `MitzvahDomain` falls cleanly on one side of `lifePriority`:
either strictly overridden by saving a life (`yaavorValYehareg`), or strictly
above saving one's own life (`yeharegValYaavor`).
-/
theorem pikuach_nefesh_priority_dichotomy (m : MitzvahDomain) :
    (halakhicPriority m < lifePriority ∧ pikuachNefeshRuling m = .yaavorValYehareg) ∨
    (lifePriority < halakhicPriority m ∧ pikuachNefeshRuling m = .yeharegValYaavor) := by
  cases m <;> decide


/-! ### 5B. Rava's Blood-Symmetry Proof (*Pesachim* 25b; *Sanhedrin* 74a) -/

/--
Exact moral symmetry of human life (*Pesachim* 25b; *Sanhedrin* 74a):
no person's blood is inherently redder / weightier than another's.
-/
def MoralBloodSymmetry {α : Type} (lifeWeight : α → Nat) : Prop :=
  ∀ a b : α, lifeWeight a = lifeWeight b

/--
Sacrificing an innocent person `b` to save `a` requires `a`'s life to strictly outweigh `b`'s
(*"Mai chazit d'dama didach sumak tfei?"* — "What makes you think your blood is redder?").
-/
def JustifiesSacrificingInnocent {α : Type} (lifeWeight : α → Nat) (a b : α) : Prop :=
  lifeWeight a > lifeWeight b

/--
**Rava's Blood-Symmetry Theorem (`symmetry_forbids_sacrificing_innocent` — *Pesachim* 25b; *Sanhedrin* 74a):**
Because all human lives possess equal moral weight (`∀ a b, lifeWeight a = lifeWeight b`),
it is impossible for `a`'s life to strictly outweigh innocent `b`'s (`¬ (lifeWeight a > lifeWeight b)`).
Therefore, one may NEVER murder an innocent person to save oneself.
-/
theorem symmetry_forbids_sacrificing_innocent {α : Type} (lifeWeight : α → Nat)
    (hSym : MoralBloodSymmetry lifeWeight) (a b : α) :
    ¬ JustifiesSacrificingInnocent lifeWeight a b := by
  unfold JustifiesSacrificingInnocent
  rw [hSym a b]
  exact Nat.lt_irrefl (lifeWeight b)

/--
**Rava's Anonymity-Asymmetry Theorem (`anonymous_non_mutual_forbids_sacrifice`):**
Even without assigning numeric weights, Rava's *sevara* ("Perhaps the other person's blood
is redder!") works purely by symmetry of principles:
any moral rule `mayKillToSave : α → α → Prop` that is:
1. **Person-anonymous / symmetric** (if `a` may kill innocent `b` to save `a`, then by
   symmetry `b` may kill innocent `a` to save `b`), and
2. **Non-contradictory / asymmetric** (cannot simultaneously authorize both `a` to murder
   `b` and `b` to murder `a`)
MUST forbid sacrificing an innocent other for *every* pair `(a, b)`!
-/
theorem anonymous_non_mutual_forbids_sacrifice {α : Type}
    (mayKillToSave : α → α → Prop)
    (hAnon : ∀ a b : α, mayKillToSave a b → mayKillToSave b a)
    (hAsym : ∀ a b : α, ¬ (mayKillToSave a b ∧ mayKillToSave b a))
    (a b : α) :
    ¬ mayKillToSave a b := by
  intro hab
  exact hAsym a b ⟨hab, hAnon a b hab⟩


/-! ## 6. Hillel's Golden Rule (*Shabbat* 31a) & *V'Ahavta* (*Leviticus* 19:18) -/

/--
Hillel's Golden Rule (*Shabbat* 31a — *"D'alach sani l'chavrach lo ta'avid"*):
*"That which is hateful to you, do not do to your fellow."*
-/
def HillelGoldenRule {α Act : Type}
    (hatefulTo : α → Act → Prop) (doesTo : α → α → Act → Prop) : Prop :=
  ∀ (a b : α) (x : Act), hatefulTo a x → ¬ doesTo a b x

/--
Positive *V'Ahavta* (*Leviticus* 19:18): in addition to refraining from what is hateful,
agent `a` actively performs at least one beneficial act toward every neighbor `b`.
-/
def ActiveVahavta {α Act : Type}
    (hatefulTo : α → Act → Prop) (beneficial : Act → Prop)
    (doesTo : α → α → Act → Prop) : Prop :=
  HillelGoldenRule hatefulTo doesTo ∧
  ∀ a b : α, ∃ x : Act, beneficial x ∧ doesTo a b x

/--
**Theorem (`golden_rule_irreflexive_on_hateful` — *Shabbat* 31a):**
Under Hillel's Golden Rule, for any action `x` hateful to agent `a`, `a` never inflicts
`x` on themselves (irreflexivity of hateful self-action).
-/
theorem golden_rule_irreflexive_on_hateful {α Act : Type}
    (hatefulTo : α → Act → Prop) (doesTo : α → α → Act → Prop)
    (hRule : HillelGoldenRule hatefulTo doesTo) (a : α) (x : Act)
    (hHate : hatefulTo a x) :
    ¬ doesTo a a x :=
  hRule a a x hHate

/--
**Theorem (`golden_rule_bilateral_symmetry`):**
Whenever an action `x` is mutually hateful to both `a` and `b` (`hatefulTo a x ↔ hatefulTo b x`),
Hillel's Golden Rule establishes exact bilateral restraint: `a` refrains from doing `x` to `b`
if and only if `b` refrains from doing `x` to `a`, and in fact neither commits `x` against
the other whenever either finds it hateful.
-/
theorem golden_rule_bilateral_symmetry {α Act : Type}
    (hatefulTo : α → Act → Prop) (doesTo : α → α → Act → Prop)
    (hRule : HillelGoldenRule hatefulTo doesTo) (a b : α) (x : Act)
    (hShared : hatefulTo a x ↔ hatefulTo b x) (hHateA : hatefulTo a x) :
    ¬ doesTo a b x ∧ ¬ doesTo b a x := by
  exact ⟨hRule a b x hHateA, hRule b a x (hShared.mp hHateA)⟩

/--
**Theorem (`golden_rule_universal_harm_irreflexive_and_symmetric`):**
For any universally hateful action `x` (`∀ a, hatefulTo a x` — e.g., theft, betrayal,
humiliation), Hillel's Golden Rule ensures the relation `R a b := doesTo a b x` is
simultaneously irreflexive (`∀ a, ¬ R a a`) and symmetric (`∀ a b, R a b → R b a`),
because it is eliminated completely across the entire community.
-/
theorem golden_rule_universal_harm_irreflexive_and_symmetric {α Act : Type}
    (hatefulTo : α → Act → Prop) (doesTo : α → α → Act → Prop)
    (hRule : HillelGoldenRule hatefulTo doesTo) (x : Act)
    (hUniv : ∀ a : α, hatefulTo a x) :
    (∀ a : α, ¬ doesTo a a x) ∧
    (∀ a b : α, doesTo a b x → doesTo b a x) := by
  refine ⟨fun a => hRule a a x (hUniv a), fun a b hab => ?_⟩
  exact False.elim (hRule a b x (hUniv a) hab)

/--
**Theorem (`negative_restraint_does_not_entail_active_vahavta` — *Shabbat* 31a; *Leviticus* 19:18):**
Total passive withdrawal (`doesTo _ _ _ := False`) satisfies Hillel's negative rule
vacuously yet fails positive *V'Ahavta* (`ActiveVahavta`).
Conversely, `ActiveVahavta` strictly implies `HillelGoldenRule`.
This formalizes why Hillel declared the negative rule the foundational root, yet
immediately added: *"v'idach peirusha hi, zil gemor"* ("the rest is commentary — go study!").
-/
theorem negative_restraint_does_not_entail_active_vahavta :
    (∃ (α Act : Type) (hatefulTo : α → Act → Prop) (beneficial : Act → Prop)
       (doesTo : α → α → Act → Prop),
       HillelGoldenRule hatefulTo doesTo ∧ ¬ ActiveVahavta hatefulTo beneficial doesTo) ∧
    (∀ {α Act : Type} (hatefulTo : α → Act → Prop) (beneficial : Act → Prop)
       (doesTo : α → α → Act → Prop),
       ActiveVahavta hatefulTo beneficial doesTo → HillelGoldenRule hatefulTo doesTo) := by
  constructor
  · refine ⟨Unit, Unit, fun _ _ => True, fun _ => True, fun _ _ _ => False, ?_, ?_⟩
    · intro _ _ _ _ h; exact h
    · intro ⟨_, hAct⟩
      obtain ⟨_, _, hFalse⟩ := hAct () ()
      exact hFalse
  · intro _ _ _ _ _ hActive
    exact hActive.1


/-! ## 7. Verified Source Catalog -/

/-- Comprehensive cross-referenced catalog of the six Mussar & Ethics architectures. -/
def catalog : List Entry :=
  [ { id        := "ME-01"
    , title     := "Rabbi Akiva vs. Ben Azzai: Reciprocity Loophole & Tzelem Elokim Closure"
    , bookPages := "Classical Primary Sources (Torah, Midrash, Yerushalmi)"
    , tier      := .ethical
    , summary   := "Proves the Bereishit Rabbah 24:7 loophole (naive reciprocity allows degrading a neighbor under self-contempt) and proves Ben Azzai's Tzelem Elokim (Gen. 5:1) unconditionally closes it while subsuming calibrated reciprocity."
    , sources   :=
      [ { kind := .torah,   ref := "Leviticus 19:18; Genesis 5:1", note := "'Love your neighbor as yourself' vs. 'This is the book of the generations of Adam... in the likeness of God He made him.'" }
      , { kind := .midrash, ref := "Bereishit Rabbah 24:7; Sifra Kedoshim 2:4", note := "R. Akiva vs. Ben Azzai machloket on the Kelal Gadol; R. Tanchuma on disgracing the Divine image." }
      , { kind := .talmud,  ref := "Talmud Yerushalmi, Nedarim 9:4", note := "Warns against saying 'since I was disgraced/cursed, let my neighbor be disgraced/cursed along with me.'" }
      ]
    }
  , { id        := "ME-02"
    , title     := "Hillel's Three-Part Ethical Tension (Pirkei Avot 1:14)"
    , bookPages := "Classical Primary Sources (Mishnah)"
    , tier      := .ethical
    , summary   := "Formalizes Hillel's triadic posture (selfStewardship, otherCare, delay), proving balanced moral life requires all three simultaneously while self-neglect, egoism, and perpetual deferral each violate one of Hillel's three tests."
    , sources   :=
      [ { kind := .talmud,     ref := "Mishnah Pirkei Avot 1:14", note := "'If I am not for myself, who will be for me? And when I am [only] for myself, what am I? And if not now, when?'" }
      , { kind := .commentary, ref := "Rambam & Rabbeinu Yonah on Pirkei Avot 1:14", note := "Personal moral agency, communal duty, and urgency of ethical action in one's finite lifetime." }
      ]
    }
  , { id        := "ME-03"
    , title     := "Ben Zoma's Four Definitions of Wisdom, Might, Wealth, and Honor (Pirkei Avot 4:1)"
    , bookPages := "Classical Primary Sources (Tanakh & Mishnah)"
    , tier      := .ethical
    , summary   := "Proves universal humble learning strictly dominates selective ego-filtered learning, internal self-mastery strictly outranks any external conquest, contentment yields zero deficit, and honoring all creations is a strictly dominant strategy."
    , sources   :=
      [ { kind := .talmud, ref := "Mishnah Pirkei Avot 4:1", note := "Ben Zoma's four definitions: Chacham, Gibbor, Ashir, and Mechubad." }
      , { kind := .torah,  ref := "Psalms 119:99; Proverbs 16:32; Psalms 128:2; 1 Samuel 2:30", note := "Scriptural proofs for universal learning, ruling one's spirit, enjoying one's labor, and reciprocal honor." }
      ]
    }
  , { id        := "ME-04"
    , title     := "Infinite Non-Fungible Worth of a Single Human Life & Mint-Coin Uniqueness"
    , bookPages := "Classical Primary Sources (Mishnah & Bavli)"
    , tier      := .deductive
    , summary   := "Models human life as non-Archimedean over all finite material wealth and proves the Sanhedrin 37a Mint-Coin Uniqueness Theorem: human mints stamp fungible duplicates whereas the Divine stamp of Adam yields injective, irreplaceable souls with shared ancestry."
    , sources   :=
      [ { kind := .talmud, ref := "Mishnah Sanhedrin 4:5; Talmud Bavli, Sanhedrin 37a", note := "Whoever destroys/saves a single life destroys/saves an entire world; human mint vs. Divine die of Adam; 'Bishvili nivra ha-olam.'" }
      , { kind := .torah,  ref := "Genesis 4:10; Genesis 1:27", note := "'The voice of your brother's bloods [demei, plural] cries out'; creation of humanity in the Divine image." }
      ]
    }
  , { id        := "ME-05"
    , title     := "Pikuach Nefesh (V'chai Bahem), 3 Cardinal Boundaries & Rava's Blood-Symmetry Proof"
    , bookPages := "Classical Primary Sources (Torah & Bavli)"
    , tier      := .halakhic
    , summary   := "Formalizes the exact Halakhic priority lattice (normal mitzvot < life < 3 cardinal boundaries) and proves Rava's sevara (Pesachim 25b; Sanhedrin 74a): exact blood symmetry (and anonymous non-mutual ethics) forbids murdering an innocent person to save oneself."
    , sources   :=
      [ { kind := .torah,  ref := "Leviticus 18:5", note := "'You shall keep My statutes and My ordinances, which a person shall do and live by them' — and not die by them." }
      , { kind := .talmud, ref := "Talmud Bavli, Yoma 85b", note := "Shmuel's irrefutable V'chai Bahem derivation endorsed by Rava." }
      , { kind := .talmud, ref := "Talmud Bavli, Sanhedrin 74a; Pesachim 25b", note := "Upper Chamber of Nitza ruling on the 3 cardinal boundaries (idolatry, forbidden sexual violence, bloodshed) and Rava's blood-symmetry proof ('Mai chazit d'dama didach sumak tfei?')." }
      ]
    }
  , { id        := "ME-06"
    , title     := "Hillel's Golden Rule (Shabbat 31a) & Active V'Ahavta"
    , bookPages := "Classical Primary Sources (Torah & Bavli)"
    , tier      := .ethical
    , summary   := "Formalizes negative reciprocity ('That which is hateful to you, do not do to your fellow'), proving irreflexivity, bilateral symmetry, and why positive V'Ahavta strictly strengthens passive restraint ('the rest is commentary — go study')."
    , sources   :=
      [ { kind := .talmud, ref := "Talmud Bavli, Shabbat 31a", note := "Hillel to the prospective convert standing on one foot: 'That which is hateful to you do not do to another; that is the entire Torah, and the rest is its interpretation. Go study.'" }
      , { kind := .torah,  ref := "Leviticus 19:18", note := "Positive command of loving one's neighbor as oneself." }
      ]
    }
  ]

/-- Verification that the Mussar & Ethics catalog is non-empty and every entry is well-cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Philosophy.MussarAndEthics
