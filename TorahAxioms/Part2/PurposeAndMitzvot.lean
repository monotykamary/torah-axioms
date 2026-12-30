import TorahAxioms.Kernel

/-!
# TorahAxioms.Part2.PurposeAndMitzvot

Formalization of **Part 2A** (*The Indisputable Truth*, Book pp. 103–141 / PDF pp. 109–147):
the teleology of human life, Torah study and the 613 mitzvot, character refinement
(*Tikkun HaMiddot*), the relational benefits of Torah living, the finitude of time,
Shabbat as a foretaste of the World to Come, and the Messianic closure of the
free-will testing window.

Cross-referenced with Written Torah, Mishnah & Talmud (*Avot*, *Makkot*, *Pesachim*,
*Kiddushin*, *Peah*, *Berakhot*, *Shabbat*, *Yoma*, *Yevamot*, *Sanhedrin*,
*Avodah Zarah*, *Yerushalmi Orlah*), and classical Jewish thought (*Ramchal*'s
*Derech Hashem* and *Mesillat Yesharim*, *Rambam*'s *Mishneh Torah*, *Kuzari*,
and *R. Eliyahu Dessler*'s *Michtav MeEliyahu*).
-/

namespace TorahAxioms.Part2.PurposeAndMitzvot

open TorahAxioms

/-! ## 1. The Purpose of Life & "Bread of Shame" (*Nahama D'Kisufa*) (Book pp. 103–109) -/

/--
Whether good received by a created being is unearned (a pure handout, *Nahama D'Kisufa*)
or earned through genuine moral choice and effort.
-/
inductive GoodOrigin where
  | unearned
  | earned
  deriving DecidableEq, Repr

/--
An abstract teleological model of Creation capturing *Ramchal*'s derivation
(*Derech Hashem* I.2.1–2; *Mesillat Yesharim* Ch. 1; *Yerushalmi Orlah* 1:3; Book pp. 104–108):
1. The Creator is self-sufficient and gains nothing from Creation (*Hatavah* is pure altruism).
2. Earned good strictly exceeds unearned good ("Bread of Shame").
3. Earning good requires genuine moral choice (free will + real challenge).
-/
structure TeleologicalModel where
  creatorGain       : Nat
  goodValue         : GoodOrigin → Nat
  chosenOrigin      : GoodOrigin
  hasFreeWill       : Prop
  hasChallenge      : Prop
  /-- An infinite, self-sufficient Creator gains nothing from Creation (Book p. 104). -/
  hSelfSufficient   : creatorGain = 0
  /-- Premise 1 (*Hatavah*): Creation is designed to bestow the maximal possible good. -/
  hMaximalBestowal  : ∀ o : GoodOrigin, goodValue o ≤ goodValue chosenOrigin
  /-- Premise 2 (*Nahama D'Kisufa*): Earned good strictly exceeds unearned good. -/
  hBreadOfShame     : goodValue .unearned < goodValue .earned
  /-- Premise 3: Earning good requires both genuine free will and moral challenge. -/
  hEarningNeedsTest : chosenOrigin = .earned → hasFreeWill ∧ hasChallenge

/--
**Theorem (`creator_acts_for_creations_alone`):**
Because an infinite Creator lacks nothing (`creatorGain = 0`), Creation cannot add
to the Creator's perfection; any positive good generated is strictly for the recipient.
-/
theorem creator_acts_for_creations_alone (M : TeleologicalModel)
    (hPos : 0 < M.goodValue M.chosenOrigin) :
    M.creatorGain < M.goodValue M.chosenOrigin := by
  rw [M.hSelfSufficient]
  exact hPos

/--
**Theorem (`maximal_good_requires_earned_origin`):**
Given *Hatavah* (maximal bestowal) and *Nahama D'Kisufa* (earned > unearned),
the optimal design of Creation must bestow *earned* good rather than unearned good.
-/
theorem maximal_good_requires_earned_origin (M : TeleologicalModel) :
    M.chosenOrigin = .earned := by
  cases h : M.chosenOrigin with
  | earned => rfl
  | unearned =>
    have hMax := M.hMaximalBestowal .earned
    rw [h] at hMax
    have hStrict := M.hBreadOfShame
    omega

/--
**Theorem (`ramchal_teleological_derivation`):**
Ramchal's central theorem (*Derech Hashem* I.2.2; *Avot* 4:16):
Maximal bestowal of good strictly necessitates creating an arena of both
free will and genuine challenge — explaining why This World (*Olam HaZeh*)
exists as a corridor (*prozdor*) to the World to Come (*Olam HaBa*).
-/
theorem ramchal_teleological_derivation (M : TeleologicalModel) :
    M.chosenOrigin = .earned ∧ M.hasFreeWill ∧ M.hasChallenge := by
  have hEarned := maximal_good_requires_earned_origin M
  have hTest := M.hEarningNeedsTest hEarned
  exact ⟨hEarned, hTest.1, hTest.2⟩

/-- Two realms in Jewish teleology (*Avot* 4:16–17; Book pp. 107–108, 139–140). -/
inductive WorldRealm where
  | olamHaZeh  -- This World: corridor (*prozdor*), arena of action (*Olam Ha'Asiyah*)
  | olamHaBa   -- World to Come: banquet hall (*traklin*), arena of eternal reward
  deriving DecidableEq, Repr

/-- Whether an agent can still perform mitzvot and acquire new merits in a realm. -/
def canAcquireMerit : WorldRealm → Bool
  | .olamHaZeh => true
  | .olamHaBa  => false

/-- Whether a realm delivers unbounded eternal spiritual pleasure. -/
def hasEternalReward : WorldRealm → Bool
  | .olamHaZeh => false
  | .olamHaBa  => true

/--
**Theorem (`corridor_banquet_asymmetry` — *Avot* 4:16–17):**
Captures the twin declarations of *Pirkei Avot* 4:17:
- Only *Olam HaZeh* allows acquiring merit through repentance and good deeds.
- Only *Olam HaBa* delivers the unbounded eternal reward prepared in the corridor.
Hence neither realm is redundant, and preparation must occur strictly before transition.
-/
theorem corridor_banquet_asymmetry :
    (∀ w : WorldRealm, canAcquireMerit w = true ↔ w = .olamHaZeh) ∧
    (∀ w : WorldRealm, hasEternalReward w = true ↔ w = .olamHaBa) := by
  constructor
  · intro w; cases w <;> decide
  · intro w; cases w <;> decide

/--
**Diminishing Physical Pleasure vs. Non-Diminishing Spiritual Pleasure (Book pp. 105–106):**
- A physical pleasure with initial enjoyment `p₀` that decays by 1 per repetition
  eventually hits zero (`satPoint`) and yields bounded total enjoyment.
- A spiritual pleasure (e.g., Torah learning) whose per-step enjoyment is non-decreasing
  with initial floor `s₀ ≥ 1` grows linearly or faster without bound.
-/
def diminishingPleasure (p₀ step : Nat) : Nat :=
  p₀ - step

def cumulativeSum (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => cumulativeSum f n + f n

/--
**Theorem (`physical_pleasure_saturates`):**
Repeated physical consumption reaches zero marginal enjoyment once `step ≥ p₀`.
-/
theorem physical_pleasure_saturates (p₀ step : Nat) (h : p₀ ≤ step) :
    diminishingPleasure p₀ step = 0 := by
  unfold diminishingPleasure
  omega

/--
**Theorem (`physical_pleasure_bounded`):**
Cumulative enjoyment of a diminishing physical pleasure is bounded above by `p₀ * p₀`
regardless of how many times `n` it is repeated.
-/
theorem physical_pleasure_bounded (p₀ n : Nat) :
    cumulativeSum (diminishingPleasure p₀) n ≤ p₀ * p₀ := by
  suffices h : ∀ k, cumulativeSum (diminishingPleasure p₀) k ≤ min k p₀ * p₀ by
    have hk := h n
    have hmin : min n p₀ ≤ p₀ := Nat.min_le_right n p₀
    have hmul : min n p₀ * p₀ ≤ p₀ * p₀ := Nat.mul_le_mul_right p₀ hmin
    omega
  intro k
  induction k with
  | zero => simp [cumulativeSum]
  | succ m ih =>
    simp only [cumulativeSum]
    by_cases hm : m < p₀
    · have h1 : min m p₀ = m := Nat.min_eq_left (Nat.le_of_lt hm)
      have h2 : min (m + 1) p₀ = m + 1 := Nat.min_eq_left hm
      rw [h1] at ih
      rw [h2]
      have hval : diminishingPleasure p₀ m ≤ p₀ := by unfold diminishingPleasure; omega
      have hmul : (m + 1) * p₀ = m * p₀ + p₀ := Nat.succ_mul m p₀
      omega
    · have hzero : diminishingPleasure p₀ m = 0 := physical_pleasure_saturates p₀ m (by omega)
      have h1 : min m p₀ = p₀ := Nat.min_eq_right (by omega)
      have h2 : min (m + 1) p₀ = p₀ := Nat.min_eq_right (by omega)
      rw [h1] at ih
      rw [h2, hzero]
      omega

/--
**Theorem (`spiritual_pleasure_unbounded`):**
If a spiritual pursuit (such as Torah study, Book p. 106) yields at least `s₀ ≥ 1`
at every step (non-diminishing / growing pleasure), then its cumulative pleasure
exceeds any finite threshold `B` (including any capped physical pleasure).
-/
theorem spiritual_pleasure_unbounded (f : Nat → Nat) (s₀ : Nat)
    (hFloor : ∀ k, s₀ ≤ f k) (hPos : 0 < s₀) (B : Nat) :
    ∃ n, B < cumulativeSum f n := by
  have hLin : ∀ n, n * s₀ ≤ cumulativeSum f n := by
    intro n
    induction n with
    | zero => simp [cumulativeSum]
    | succ m ih =>
      simp only [cumulativeSum]
      have hf := hFloor m
      have hmul : (m + 1) * s₀ = m * s₀ + s₀ := Nat.succ_mul m s₀
      omega
  refine ⟨B + 1, ?_⟩
  have h1 := hLin (B + 1)
  have h2 : B + 1 ≤ (B + 1) * s₀ := Nat.le_mul_of_pos_right (B + 1) hPos
  omega

/--
**Non-Ascetic Elevation Principle (Book pp. 109, 112–113):**
Judaism rejects both unrestrained hedonism (physicality as end-in-itself) and
asceticism (forbidding permitted physical life); it sanctifies physical enjoyment
as an *instrument* (*means*) directed toward spiritual purpose.
-/
inductive PhysicalOrientation where
  | asceticRejection   -- Abstain from permitted physical joy
  | unbridledHedonism  -- Physical pleasure as ultimate end ("live to eat")
  | elevatedMeans      -- Permitted physical joy fueling mitzvot ("eat to live")
  deriving DecidableEq, Repr

def honorsPhysicalBody : PhysicalOrientation → Bool
  | .asceticRejection  => false
  | .unbridledHedonism => true
  | .elevatedMeans     => true

def alignedWithPurpose : PhysicalOrientation → Bool
  | .asceticRejection  => false
  | .unbridledHedonism => false
  | .elevatedMeans     => true

/--
**Theorem (`torah_elevation_uniquely_integrates`):**
Only `elevatedMeans` simultaneously affirms physical life and aligns it with spiritual purpose.
-/
theorem torah_elevation_uniquely_integrates (o : PhysicalOrientation) :
    (honorsPhysicalBody o = true ∧ alignedWithPurpose o = true) ↔ o = .elevatedMeans := by
  cases o <;> decide


/-! ## 2. Torah Study & Mitzvot Architecture (Book pp. 109–122) -/

/-- Positive commandments (*Mitzvot Aseh*), corresponding to the 248 limbs (*Makkot* 23b). -/
def mitzvotAseh : Nat := 248

/-- Negative commandments (*Mitzvot Lo Ta'aseh*), corresponding to the 365 solar days (*Makkot* 23b). -/
def mitzvotLoTaaseh : Nat := 365

/-- Total count of Biblical commandments (*Taryag* = 613). -/
def taryag : Nat := mitzvotAseh + mitzvotLoTaaseh

/-- Numerical value (*gematria*) of the word *Torah* (ת=400, ו=6, ר=200, ה=5 = 611; *Makkot* 23b). -/
def torahGematria : Nat := 400 + 6 + 200 + 5

/-- The first two commandments heard directly from G-d at Sinai (*Anochi* and *Lo Yihyeh*; *Makkot* 23b). -/
def sinaiDirectCommandments : Nat := 2

/--
**Theorem (`taryag_structure` — *Makkot* 23b; Book p. 116):**
`248` positive commandments + `365` negative commandments = `613`,
matching *Torah* (`611`) + the `2` direct Sinai utterances = `613`.
-/
theorem taryag_structure :
    mitzvotAseh + mitzvotLoTaaseh = 613 ∧
    torahGematria + sinaiDirectCommandments = 613 ∧
    taryag = torahGematria + sinaiDirectCommandments := by
  decide

/-- Polarity of a mitzvah: positive obligation (*Aseh*) vs. prohibition (*Lo Ta'aseh*). -/
inductive MitzvahPolarity where
  | aseh     -- Positive commandment (248)
  | loTaaseh -- Negative commandment (365)
  deriving DecidableEq, Repr

/--
Three-way classical functional classification of mitzvot
(*Yoma* 67b; *Saadia Gaon* *Emunot VeDeot* 3:1–2; *Rambam* *Me'ilah* 8:8; Book pp. 117, 121–122).
-/
inductive MitzvahCategory where
  | mishpatim -- Rational / civil & ethical laws society would recognize
  | edot      -- Testimonial / commemorative laws (e.g., Shabbat, Pesach, Tefillin)
  | chukim    -- Supra-rational divine statutes (e.g., Kashrut, Shatnez, Parah Adumah)
  deriving DecidableEq, Repr

/--
Two-way relational axis of mitzvot (*Yoma* 8:9; Book pp. 116, 118).
-/
inductive RelationalAxis where
  | beinAdamLaMakom    -- Between a person and G-d
  | beinAdamLaChaveiro -- Between a person and fellow human beings
  deriving DecidableEq, Repr

/-- A classified mitzvah exemplar carrying its polarity, functional category, and relational axis. -/
structure MitzvahSpec where
  name     : String
  polarity : MitzvahPolarity
  category : MitzvahCategory
  axis     : RelationalAxis
  deriving DecidableEq, Repr

/-- Canonical exemplars from Book pp. 116–122 spanning all categories and both axes. -/
def canonicalMitzvot : List MitzvahSpec :=
  [ { name := "Tzedakah (Charity)",    polarity := .aseh,     category := .mishpatim, axis := .beinAdamLaChaveiro }
  , { name := "Lo Tignov (No Theft)",  polarity := .loTaaseh, category := .mishpatim, axis := .beinAdamLaChaveiro }
  , { name := "Shabbat (Sabbath)",     polarity := .aseh,     category := .edot,      axis := .beinAdamLaMakom }
  , { name := "Kashrut (Kosher)",      polarity := .loTaaseh, category := .chukim,    axis := .beinAdamLaMakom }
  , { name := "Shatnez (Wool+Linen)",  polarity := .loTaaseh, category := .chukim,    axis := .beinAdamLaMakom }
  , { name := "Kibbud Av va'Em",       polarity := .aseh,     category := .mishpatim, axis := .beinAdamLaChaveiro }
  ]

/--
**Theorem (`canonical_mitzvot_span_taxonomy`):**
Our canonical sample from Part 2A witnesses both polarities, all three functional
categories (`mishpatim`, `edot`, `chukim`), and both relational axes.
-/
theorem canonical_mitzvot_span_taxonomy :
    (canonicalMitzvot.any (·.category == .mishpatim)) = true ∧
    (canonicalMitzvot.any (·.category == .edot)) = true ∧
    (canonicalMitzvot.any (·.category == .chukim)) = true ∧
    (canonicalMitzvot.any (·.axis == .beinAdamLaMakom)) = true ∧
    (canonicalMitzvot.any (·.axis == .beinAdamLaChaveiro)) = true := by
  decide

/--
**Completeness of "Being a Good Person" (Deut. 6:18; Micah 6:8; Book p. 118):**
The Ten Commandments divide symmetrically into `5` *Bein Adam LaMakom* and `5`
*Bein Adam LaChaveiro*. Goodness in the Torah's framework requires both axes.
-/
def isTorahGoodPerson (honorsMakom honorsChaveiro : Bool) : Prop :=
  honorsMakom = true ∧ honorsChaveiro = true

theorem decalogue_two_tablets_symmetry :
    (5 : Nat) + 5 = 10 := by
  decide

theorem good_person_requires_both_axes (m c : Bool) :
    isTorahGoodPerson m c → m = true ∧ c = true := by
  intro h; exact h

theorem single_axis_observance_incomplete :
    ¬ isTorahGoodPerson true false ∧ ¬ isTorahGoodPerson false true := by
  unfold isTorahGoodPerson
  decide

/--
**Divine Command Stability vs. Contingent Rationale Fragility (Book pp. 117, 122):**
Suppose an agent's observance rule in world-state `s : State` is determined either:
- **Contingently:** observes iff a perceived secondary benefit `benefit s` holds (e.g.,
  "kosher is healthier" or "my parents treated me nicely"), OR
- **Categorically (Divine Command):** observes because it is commanded (`commanded = true`).
-/
def observesByBenefit {State : Type} (benefit : State → Prop) (s : State) : Prop :=
  benefit s

def observesByCommand {State : Type} (commanded : Prop) (_s : State) : Prop :=
  commanded

/--
**Theorem (`contingent_rationale_fragile`):**
Whenever observance rests purely on a contingent benefit `benefit`, any counterexample
state `s₀` where `¬ benefit s₀` causes observance to collapse.
-/
theorem contingent_rationale_fragile {State : Type} (benefit : State → Prop)
    (s₀ : State) (hFail : ¬ benefit s₀) :
    ¬ observesByBenefit benefit s₀ := by
  exact hFail

/--
**Theorem (`command_grounding_invariant`):**
Observance grounded in Divine command remains invariant across every state `s`,
including states where secondary benefits are absent or hidden (Book pp. 117, 122).
-/
theorem command_grounding_invariant {State : Type} (commanded : Prop)
    (hCmd : commanded) :
    ∀ s : State, observesByCommand commanded s := by
  intro _; exact hCmd


/-! ### 2B. Motivation Dynamics (*Mitokh Shelo Lishmah Ba Lishmah* — Pesachim 50b) -/

/--
Qualitative motivation stage of a Torah/mitzvah practitioner
(*Pesachim* 50b; *Sanhedrin* 105b; *Rambam Hilchot Teshuvah* 10:5).
-/
inductive MotivationStage where
  | extrinsic  -- *Shelo Lishmah*: motivated by reward, habit, social benefit, or fear
  | transitional -- Mixed motivation: growing awareness alongside external incentives
  | intrinsic  -- *Lishmah*: serving G-d and learning Torah purely for its own sake
  deriving DecidableEq, Repr

/-- Single practice transition under sincere, consistent Torah & mitzvah engagement. -/
def practiceTransition : MotivationStage → MotivationStage
  | .extrinsic    => .transitional
  | .transitional => .intrinsic
  | .intrinsic    => .intrinsic

/-- Iterate a state transition `n` times. -/
def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => iterate f n (f x)

/--
**Theorem (`lishmah_is_absorbing_fixed_point`):**
Once an agent reaches *Lishmah* (`intrinsic`), continued practice preserves it.
-/
theorem lishmah_is_absorbing_fixed_point (n : Nat) :
    iterate practiceTransition n .intrinsic = .intrinsic := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

/--
**Theorem (`shelo_lishmah_converges_to_lishmah_stages` — *Pesachim* 50b):**
Starting from *any* initial motivation stage (even purely `extrinsic`),
two or more sustained practice transitions reach and remain in `intrinsic` (*Lishmah*).
-/
theorem shelo_lishmah_converges_to_lishmah_stages (m : MotivationStage) (n : Nat) (hn : 2 ≤ n) :
    iterate practiceTransition n m = .intrinsic := by
  match n, hn with
  | k + 2, _ =>
    cases m with
    | extrinsic    => exact lishmah_is_absorbing_fixed_point k
    | transitional => exact lishmah_is_absorbing_fixed_point (k + 1)
    | intrinsic    => exact lishmah_is_absorbing_fixed_point (k + 2)

/--
Quantitative internalization model of *Mitokh Shelo Lishmah Ba Lishmah*:
An agent starts at internalization level `lvl₀ : Nat` (possibly `0`), gains `gain ≥ 1`
per period of Torah/mitzvah practice, and achieves *Lishmah* once `lvl ≥ threshold`.
-/
def motivationLevel (lvl₀ gain steps : Nat) : Nat :=
  lvl₀ + steps * gain

def isLishmah (threshold lvl : Nat) : Prop :=
  threshold ≤ lvl

/--
**Theorem (`motivation_monotone`):**
Consistent practice is monotonically non-decreasing in internalization.
-/
theorem motivation_monotone (lvl₀ gain n₁ n₂ : Nat) (h : n₁ ≤ n₂) :
    motivationLevel lvl₀ gain n₁ ≤ motivationLevel lvl₀ gain n₂ := by
  unfold motivationLevel
  have hmul : n₁ * gain ≤ n₂ * gain := Nat.mul_le_mul_right gain h
  omega

/--
**Theorem (`shelo_lishmah_reaches_lishmah` — Quantitative *Pesachim* 50b):**
From *any* starting level `lvl₀` (even `0`, completely *shelo lishmah*), with any
strictly positive per-step internalization `gain ≥ 1`, there exists a finite horizon
`N` after which the practitioner achieves and permanently maintains *Lishmah*.
-/
theorem shelo_lishmah_reaches_lishmah (lvl₀ gain threshold : Nat) (hGain : 0 < gain) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → isLishmah threshold (motivationLevel lvl₀ gain n) := by
  refine ⟨threshold, ?_⟩
  intro n hn
  unfold isLishmah motivationLevel
  have h1 : threshold ≤ n := hn
  have h2 : n ≤ n * gain := Nat.le_mul_of_pos_right n hGain
  omega


/-! ### 2C. Torah Study vs. Action (*Kiddushin* 40b; *Peah* 1:1; Book pp. 114–115) -/

/-- The classical debate in *Kiddushin* 40b: which is greater, Torah study or action? -/
inductive PriorityChoice where
  | actionFirst -- Rabbi Tarfon's opening position: Action (*Ma'aseh*) is greater
  | studyFirst  -- Rabbi Akiva's position & unanimous conclusion: Study (*Talmud*) is greater
  deriving DecidableEq, Repr

/-- Explicit *machloket* record from *Kiddushin* 40b (Lydda attic assembly). -/
def kiddushin40bDebate : Machloket PriorityChoice :=
  { topic      := "Is Torah study (*Talmud*) or practical deed (*Ma'aseh*) greater?"
  , authorityA := "Rabbi Tarfon"
  , readingA   := .actionFirst
  , authorityB := "Rabbi Akiva (and final unanimous consensus of the Elders)"
  , readingB   := .studyFirst
  , source     := { kind := .talmud
                  , ref  := "Talmud Bavli, Kiddushin 40b"
                  , note := "Resolved unanimously: 'Study is greater, because study leads to action' (Talmud mevi lidei ma'aseh)." }
  }

/--
An agent's achieved goods (`hasStudy`, `hasAction`) under a choice of primary commitment.
When `studyLeadsToAction` holds, committing to study secures *both* study and action;
committing to action alone secures action without study.
-/
structure StudyActionOutcome where
  hasStudy  : Bool
  hasAction : Bool
  deriving DecidableEq, Repr

def outcomeValue (studyWeight actionWeight : Nat) (o : StudyActionOutcome) : Nat :=
  (if o.hasStudy then studyWeight else 0) + (if o.hasAction then actionWeight else 0)

def outcomeOfActionOnly : StudyActionOutcome :=
  { hasStudy := false, hasAction := true }

def outcomeOfStudyWithBridge (studyLeadsToAction : Bool) : StudyActionOutcome :=
  { hasStudy := true, hasAction := studyLeadsToAction }

/--
**Theorem (`kiddushin_40b_study_dominates_when_leading_to_action`):**
When Torah study genuinely leads to action (`studyLeadsToAction = true`),
its combined value strictly exceeds action alone for *any* positive weight of study
and *any* weight of action (even if action itself were weighted higher than study!).
-/
theorem kiddushin_40b_study_dominates_when_leading_to_action
    (studyWeight actionWeight : Nat) (hStudyPos : 0 < studyWeight) :
    outcomeValue studyWeight actionWeight outcomeOfActionOnly <
    outcomeValue studyWeight actionWeight (outcomeOfStudyWithBridge true) := by
  simp [outcomeValue, outcomeOfActionOnly, outcomeOfStudyWithBridge]
  exact hStudyPos

/--
**Theorem (`study_without_action_loses_dominance` — *Avot* 1:17; *Avot* 3:9):**
Conversely, if study is *divorced* from action (`studyLeadsToAction = false`) while
action carries greater weight than bare unlived knowledge (`studyWeight < actionWeight`),
action strictly beats unlived study — capturing *Avot* 1:17 ("Not study, but deed is chief").
-/
theorem study_without_action_loses_dominance
    (studyWeight actionWeight : Nat) (hDeedWeight : studyWeight < actionWeight) :
    outcomeValue studyWeight actionWeight (outcomeOfStudyWithBridge false) <
    outcomeValue studyWeight actionWeight outcomeOfActionOnly := by
  simp [outcomeValue, outcomeOfActionOnly, outcomeOfStudyWithBridge]
  exact hDeedWeight

/--
**Propositional Bridge Version (`study_implies_both`):**
If `Study → Action` (*Talmud mevi lidei ma'aseh*), then `Study` entails `Study ∧ Action`.
-/
theorem study_implies_both (Study Action : Prop) (hBridge : Study → Action) (hS : Study) :
    Study ∧ Action :=
  ⟨hS, hBridge hS⟩


/-! ## 3. Refining Character (*Middot*) & Benefits of Torah Life (Book pp. 123–134) -/

/-! ### 3A. The Happiness & Contentment Theorem (*Avot* 4:1; *Kohelet* 5:9; Book pp. 105, 123, 126–128) -/

/-- State of an agent's possessions (`portion`, Hebrew *chelek*) and perceived desires (`desire`). -/
structure DesireState where
  portion : Nat
  desire  : Nat
  deriving DecidableEq, Repr

/--
Ben Zoma's definition of true wealth (*Pirkei Avot* 4:1):
"Who is rich? One who rejoices in his portion" (*HaSameach b'Chelko*) —
modeled as having at least as much as one desires (`desire ≤ portion`).
-/
def isContent (s : DesireState) : Prop :=
  s.desire ≤ s.portion

/-- Emotional/hedonic deficit: how far short one's portion falls of one's desires. -/
def desireDeficit (s : DesireState) : Nat :=
  s.desire - s.portion

/--
**Theorem (`content_iff_zero_deficit`):**
Contentment holds if and only if the desire deficit is zero.
-/
theorem content_iff_zero_deficit (s : DesireState) :
    isContent s ↔ desireDeficit s = 0 := by
  unfold isContent desireDeficit
  omega

/--
**Theorem (`contentment_via_desire_reduction` — *Avot* 4:1):**
For *any* fixed external asset level `h` (even modest or minimal assets),
refining character to bring `desire` down to `d' ≤ h` achieves true wealth/contentment
without acquiring a single additional unit of material wealth.
-/
theorem contentment_via_desire_reduction (h d' : Nat) (hMod : d' ≤ h) :
    isContent { portion := h, desire := d' } := by
  exact hMod

/--
**Theorem (`unbounded_desire_guarantees_dissatisfaction` — *Kohelet* 5:9):**
"He who loves silver will never be satisfied with silver."
If an agent's desire policy always stays strictly ahead of current possessions
(`∀ h, h < desirePolicy h`), then *no* finite level of wealth `h` can ever produce contentment.
-/
theorem unbounded_desire_guarantees_dissatisfaction
    (desirePolicy : Nat → Nat)
    (hInflating : ∀ h : Nat, h < desirePolicy h) :
    ∀ h : Nat, ¬ isContent { portion := h, desire := desirePolicy h } := by
  intro h hCont
  simp only [isContent] at hCont
  have hGt := hInflating h
  omega

/--
**Corollary (`kohelet_rabbah_doubling_treadmill` — *Kohelet Rabbah* 1:34; Book pp. 105, 126):**
"One who has 100 wants 200; one who has 200 wants 400."
Under the doubling desire function `desire(h) = 2 * h`, every strictly positive wealth
level `h > 0` leaves a strictly positive deficit equal to `h` itself — the wealthier
one gets, the *larger* the unfulfilled gap becomes!
-/
theorem kohelet_rabbah_doubling_treadmill (h : Nat) (hPos : 0 < h) :
    ¬ isContent { portion := h, desire := 2 * h } ∧
    desireDeficit { portion := h, desire := 2 * h } = h := by
  simp only [isContent, desireDeficit]
  omega

/--
**Theorem (`jealousy_destroys_contentment` — *Avot* 4:28; Book p. 123):**
When an agent's benchmark desire is set by envying a richer neighbor (`neighborWealth > ownWealth`),
the envious agent suffers dissatisfaction regardless of how substantial `ownWealth` already is.
-/
theorem jealousy_destroys_contentment (ownWealth neighborWealth : Nat)
    (hBigger : ownWealth < neighborWealth) :
    ¬ isContent { portion := ownWealth, desire := neighborWealth } := by
  simp only [isContent]
  omega

/--
**Dual Nourishment Model (Body & Soul, Book p. 127):**
A person has two essential components: physical (`bodyFed`) and spiritual (`soulFed`).
Flourishing requires nourishing *both*.
-/
structure PersonNourishment where
  bodyFed : Bool
  soulFed : Bool
  deriving DecidableEq, Repr

def fullyNourished (p : PersonNourishment) : Prop :=
  p.bodyFed = true ∧ p.soulFed = true

theorem body_alone_is_incomplete :
    ¬ fullyNourished { bodyFed := true, soulFed := false } ∧
    fullyNourished { bodyFed := true, soulFed := true } := by
  unfold fullyNourished
  decide


/-! ### 3B. Marriage & Mutual Giving Equilibrium (Book pp. 124–126) -/

/--
Two relational postures in marriage (*R. Eliyahu Dessler*, *Kuntres HaChesed*; Book pp. 124–126):
`give` (investing in one's spouse through refined *middot*) vs. `take` (self-centered extraction).
-/
inductive MaritalStrategy where
  | give
  | take
  deriving DecidableEq, Repr

/--
Parametric symmetric marriage payoff matrix:
- `receivedGift`: value received when one's spouse gives (`g`).
- `givingCost`: effort cost of giving (`c`).
- `mutualSynergy`: bond/trust surplus created when *both* spouses give (`s`).
- `intrinsicGivingJoy`: internal spiritual/character joy of giving cultivated by *Tikkun HaMiddot* (`j`).
- `conflictFloor`: baseline utility under mutual taking (`b`).
-/
structure MarriagePayoffParams where
  receivedGift       : Nat
  givingCost         : Nat
  mutualSynergy      : Nat
  intrinsicGivingJoy : Nat
  conflictFloor      : Nat
  /-- Receiving a spouse's giving + mutual trust exceeds the effort cost of giving. -/
  hMutualPositive    : givingCost < receivedGift + mutualSynergy
  /-- Mutual synergy strictly exceeds the isolated extraction temptation. -/
  hSynergyStrong     : givingCost < mutualSynergy

/-- Player 1's integer payoff given `(myStrategy, spouseStrategy)`. -/
def maritalPayoff (P : MarriagePayoffParams) : MaritalStrategy → MaritalStrategy → Int
  | .give, .give => (P.conflictFloor + P.receivedGift + P.mutualSynergy + P.intrinsicGivingJoy : Int) - P.givingCost
  | .give, .take => (P.conflictFloor + P.intrinsicGivingJoy : Int) - P.givingCost
  | .take, .give => (P.conflictFloor + P.receivedGift : Int)
  | .take, .take => (P.conflictFloor : Int)

/-- Combined household welfare of a strategy profile `(s₁, s₂)`. -/
def jointMaritalWelfare (P : MarriagePayoffParams) (s₁ s₂ : MaritalStrategy) : Int :=
  maritalPayoff P s₁ s₂ + maritalPayoff P s₂ s₁

/--
**Theorem (`mutual_giving_pareto_dominates_mutual_taking`):**
`(Give, Give)` strictly Pareto-dominates `(Take, Take)` for both spouses:
each spouse receives strictly greater welfare under mutual giving than mutual taking.
-/
theorem mutual_giving_pareto_dominates_mutual_taking (P : MarriagePayoffParams) :
    maritalPayoff P .take .take < maritalPayoff P .give .give := by
  simp only [maritalPayoff]
  have h := P.hMutualPositive
  omega

/--
**Theorem (`mutual_giving_maximizes_joint_welfare`):**
Across all four possible strategy profiles, `(Give, Give)` strictly maximizes
total household welfare whenever `2 * givingCost < 2 * receivedGift + 2 * mutualSynergy`
(already guaranteed by `P.hMutualPositive` and `P.hSynergyStrong`).
-/
theorem mutual_giving_maximizes_joint_welfare (P : MarriagePayoffParams)
    (s₁ s₂ : MaritalStrategy) (hNe : (s₁, s₂) ≠ (.give, .give)) :
    jointMaritalWelfare P s₁ s₂ < jointMaritalWelfare P .give .give := by
  have h1 := P.hMutualPositive
  have h2 := P.hSynergyStrong
  cases s₁ <;> cases s₂
  · exact absurd rfl hNe
  · simp only [jointMaritalWelfare, maritalPayoff]; omega
  · simp only [jointMaritalWelfare, maritalPayoff]; omega
  · simp only [jointMaritalWelfare, maritalPayoff]; omega

/--
**Theorem (`refined_middot_makes_mutual_giving_nash`):**
When Torah character refinement (*Tikkun HaMiddot*) cultivates internal joy in giving
(`P.givingCost ≤ P.mutualSynergy + P.intrinsicGivingJoy`), `(Give, Give)` is a
**Nash equilibrium** — neither spouse gains by unilaterally defecting to `take`!
And if `P.givingCost < P.intrinsicGivingJoy` (true *ba'al chesed*), giving becomes a
**strictly dominant strategy** regardless of the other's move.
-/
theorem refined_middot_makes_mutual_giving_nash (P : MarriagePayoffParams) :
    maritalPayoff P .take .give < maritalPayoff P .give .give := by
  simp only [maritalPayoff]
  have h2 := P.hSynergyStrong
  omega

theorem baal_chesed_giving_strictly_dominant (P : MarriagePayoffParams)
    (hChesed : P.givingCost < P.intrinsicGivingJoy) (other : MaritalStrategy) :
    maritalPayoff P .take other < maritalPayoff P .give other := by
  have h2 := P.hSynergyStrong
  cases other <;> simp only [maritalPayoff] <;> omega


/-! ### 3C. Community & *Chesed* (Kindness) Risk-Pooling Network (Book pp. 130–134) -/

/--
A mutual-aid *chesed* community (*Gemach*, *Hatzalah*, *Tomchei Shabbat*, *Chaverim*;
*Shevuot* 39a "All of Israel are guarantors for one another"; Book pp. 130–132):
`n` members, each with personal liquid reserve `reserve`, facing an idiosyncratic shock `shock`.
-/
structure ChesedCommunity where
  members : Nat
  reserve : Nat
  deriving DecidableEq, Repr

/-- Total emergency capacity pooled by the community. -/
def ChesedCommunity.poolCapacity (c : ChesedCommunity) : Nat :=
  c.members * c.reserve

/-- Whether an isolated individual can absorb an emergency shock of magnitude `shock`. -/
def individualCovers (reserve shock : Nat) : Prop :=
  shock ≤ reserve

/-- Whether a *chesed* community can absorb an emergency shock of magnitude `shock`. -/
def communityCovers (c : ChesedCommunity) (shock : Nat) : Prop :=
  shock ≤ c.poolCapacity

/--
**Theorem (`chesed_network_strictly_beats_isolation`):**
Whenever a shock exceeds an individual's personal reserve (`reserve < shock`) but lies
within the collective pool (`shock ≤ members * reserve`), an isolated individual fails
while the *chesed* community fully absorbs the shock.
-/
theorem chesed_network_strictly_beats_isolation (c : ChesedCommunity) (shock : Nat)
    (hOverwhelmsOne : c.reserve < shock)
    (hWithinPool : shock ≤ c.poolCapacity) :
    ¬ individualCovers c.reserve shock ∧ communityCovers c shock := by
  exact ⟨by unfold individualCovers; omega, hWithinPool⟩

/--
**Theorem (`chesed_shared_burden_keeps_donors_solvent`):**
If `members` households each contribute a modest share `perMemberShare ≤ reserve`
such that `shock ≤ members * perMemberShare`, then the crisis is fully covered
AND no single donor is bankrupted (`perMemberShare ≤ reserve`).
-/
theorem chesed_shared_burden_keeps_donors_solvent
    (c : ChesedCommunity) (shock perMemberShare : Nat)
    (hAffordable : perMemberShare ≤ c.reserve)
    (hCovers : shock ≤ c.members * perMemberShare) :
    communityCovers c shock ∧ perMemberShare ≤ c.reserve := by
  refine ⟨?_, hAffordable⟩
  unfold communityCovers ChesedCommunity.poolCapacity
  have hmul : c.members * perMemberShare ≤ c.members * c.reserve :=
    Nat.mul_le_mul_left c.members hAffordable
  omega

/--
**Theorem (`community_growth_monotone`):**
Adding another contributing household (`reserve > 0`) strictly increases the
maximum shock a *chesed* network can cover.
-/
theorem community_growth_monotone (c : ChesedCommunity) (hRes : 0 < c.reserve) :
    c.poolCapacity < ({ members := c.members + 1, reserve := c.reserve } : ChesedCommunity).poolCapacity := by
  simp only [ChesedCommunity.poolCapacity]
  have hmul : (c.members + 1) * c.reserve = c.members * c.reserve + c.reserve :=
    Nat.succ_mul c.members c.reserve
  omega


/-! ## 4. Time, Shabbat & Heaven, and the Messiah (Book pp. 135–141) -/

/-! ### 4A. Significance of Finite Time (*Avot* 2:15; Psalm 90:10; Book pp. 135–139) -/

/--
Finite time budget allocation (*Avot* 2:15 "The day is short, the work is great";
Psalm 90:10; King's Vault parable on Book pp. 136–138).
-/
structure TimeBudget where
  horizon      : Nat  -- Total finite waking/available time `T`
  eternalWork  : Nat  -- Time invested in Torah, mitzvot, and *middot*
  distractions : Nat  -- Time spent on non-eternal distractions
  hFeasible    : eternalWork + distractions ≤ horizon
  deriving Repr

/--
**Theorem (`distraction_crowds_out_eternal_capacity`):**
Every strictly positive expenditure of time on non-eternal distractions (`distractions > 0`)
strictly reduces the maximum possible eternal investment below the full horizon `T`.
-/
theorem distraction_crowds_out_eternal_capacity (tb : TimeBudget)
    (hDist : 0 < tb.distractions) :
    tb.eternalWork < tb.horizon := by
  have h := tb.hFeasible
  omega

/--
**Theorem (`total_distraction_leaves_zero_for_vault`):**
If distractions consume the entire horizon (`distractions = horizon`), zero time
remains for eternal preparation.
-/
theorem total_distraction_leaves_zero_for_vault (tb : TimeBudget)
    (hFull : tb.distractions = tb.horizon) :
    tb.eternalWork = 0 := by
  have h := tb.hFeasible
  omega

/--
**Theorem (`sleep_consumes_one_third_of_day` — Book p. 136):**
8 hours of sleep out of a 24-hour day equals exactly `1/3` of total lifespan,
leaving `16` waking hours (`2/3`) to steward carefully.
-/
theorem sleep_consumes_one_third_of_day :
    3 * 8 = 24 ∧ 24 - 8 = 16 := by
  decide

/--
**Theorem (`kings_vault_parable_budget` — Book pp. 137–138):**
In the King's Treasury Vault parable (1 hour = `3600` seconds), spending
`10 + 10 + 20 + 10 = 50` minutes (`3000` s) on food, concert, massage, and games
plus `9.5` minutes (`570` s) on phone notifications leaves only `30` seconds —
strictly less than `1%` of the allotted window (`100 * 30 < 3600`).
-/
theorem kings_vault_parable_budget :
    let totalSec : Nat := 60 * 60
    let distractedSec : Nat := (10 + 10 + 20 + 10) * 60 + 570
    let remainingSec : Nat := totalSec - distractedSec
    remainingSec = 30 ∧ 100 * remainingSec < totalSec := by
  decide


/-! ### 4B. Shabbat as 1/60th of *Olam HaBa* (*Berakhot* 57b; Book pp. 119–121, 139–140) -/

/-- The 39 creative labors (*Avot Melachot*) refrained from on Shabbat (*Shabbat* 7:2; Book p. 119). -/
def shabbatMelachotCount : Nat := 39

/--
The Talmudic `1/60` ratio linking Shabbat to the World to Come (*Berakhot* 57b):
"Shabbat is one-sixtieth of *Olam HaBa*" (*Shabbat ehad mi-shishim le-Olam HaBa*).
-/
def shabbatOlamHabaRatio : Nat := 60

/-- Total measure of *Olam HaBa* corresponding to a unit Shabbat experience `s`. -/
def olamHabaFromShabbat (shabbatTaste : Nat) : Nat :=
  shabbatOlamHabaRatio * shabbatTaste

/--
**Theorem (`shabbat_is_one_sixtieth_olam_haba` — *Berakhot* 57b):**
1. Exact arithmetic scaling: `60 * shabbatTaste = olamHabaFromShabbat shabbatTaste`.
2. Strict dominance: for any positive Shabbat delight (`shabbatTaste > 0`),
   *Olam HaBa* is strictly 60-fold greater.
-/
theorem shabbat_is_one_sixtieth_olam_haba (shabbatTaste : Nat) (hPos : 0 < shabbatTaste) :
    60 * shabbatTaste = olamHabaFromShabbat shabbatTaste ∧
    shabbatTaste < olamHabaFromShabbat shabbatTaste := by
  unfold olamHabaFromShabbat shabbatOlamHabaRatio
  omega

/--
**Structural Link to Talmudic *Bitul b'Shishim* (*Chullin* 98a; *Berakhot* 57b):**
In Halakha, a flavor component of volume `x` mixed into permitting bulk `y` is
nullified (*batel*, imperceptible taste) iff `60 * x ≤ y` (i.e., ratio ≤ `1/60` against bulk,
meaning strictly less than `1/60` of the total `x + y`!).
At `1` part in `60` *total* (`x = 1`, other bulk `y = 59`), `¬ (60 * 1 ≤ 59)` — the
flavor is at the **exact threshold of perceptibility** (*ta'am* is still tasted)!
Thus *Berakhot* 57b's `1/60` is not arbitrary folklore: it is the exact halakhic
boundary at which a genuine taste (*mei'ein Olam HaBa*) remains perceptible!
-/
def isFlavorNullified (flavor otherBulk : Nat) : Prop :=
  60 * flavor ≤ otherBulk

theorem sixtieth_is_exact_perception_threshold :
    ¬ isFlavorNullified 1 59 ∧ isFlavorNullified 1 60 := by
  unfold isFlavorNullified
  decide

/--
**Erev Shabbat Preparation Invariant (*Avodah Zarah* 3a; Book p. 139):**
"He who toils on Erev Shabbat will eat on Shabbat."
Whatever is consumed/enjoyed in the rest phase (`Olam HaBa` / `Shabbat`) is bounded
by what was prepared during the action phase (`Olam HaZeh` / the 6 weekdays),
since zero new preparation occurs once rest begins (`postSunsetPrep = 0`).
-/
structure ShabbatPreparation where
  weekdayPrep    : Nat
  postSunsetPrep : Nat
  shabbatEnjoyed : Nat
  hNoShabbatWork : postSunsetPrep = 0
  hBoundedByPrep : shabbatEnjoyed ≤ weekdayPrep + postSunsetPrep
  deriving Repr

theorem shabbat_enjoyment_bounded_by_weekday_prep (sp : ShabbatPreparation) :
    sp.shabbatEnjoyed ≤ sp.weekdayPrep := by
  have h0 := sp.hNoShabbatWork
  have h1 := sp.hBoundedByPrep
  omega

theorem zero_prep_yields_zero_enjoyment (sp : ShabbatPreparation)
    (hNone : sp.weekdayPrep = 0) :
    sp.shabbatEnjoyed = 0 := by
  have h := shabbat_enjoyment_bounded_by_weekday_prep sp
  omega


/-! ### 4C. Messiah & Free-Will Closure (*Yevamot* 24b; *Sanhedrin* 97a–98a; Isaiah 11:9; Book pp. 140–141) -/

/--
Epistemic environment of a historical era:
- `truthSelfEvident`: whether Divine sovereignty and Torah truth are universally undeniable
  (Isaiah 11:9; Zechariah 14:9; Book p. 141).
- `temptationActive`: whether the *Yetzer HaRa* / moral struggle remains active.
-/
structure EpistemicEra where
  truthSelfEvident : Bool
  temptationActive : Bool
  deriving DecidableEq, Repr

/-- This World prior to Messianic revelation: hiddenness allows genuine moral struggle. -/
def currentWorldEra : EpistemicEra :=
  { truthSelfEvident := false, temptationActive := true }

/-- The Messianic era / *Olam HaBa*: universal clarity ("Hashem will be One and His Name One"). -/
def messianicEra : EpistemicEra :=
  { truthSelfEvident := true, temptationActive := false }

/--
A moral free-will testing window is open iff truth is *not* overwhelmingly self-evident
and genuine moral temptation/challenge exists (*Yevamot* 24b; Book pp. 139–141).
-/
def freeWillWindowOpen (e : EpistemicEra) : Prop :=
  e.truthSelfEvident = false ∧ e.temptationActive = true

/--
Conversion (*Geirut*) for pure merit requires an open free-will testing window
(*Yevamot* 24b; *Rambam Hilchot Issurei Biah* 13:15).
-/
def acceptsMeritoriousConverts (e : EpistemicEra) : Prop :=
  freeWillWindowOpen e

/--
**Theorem (`current_era_open_for_moral_choice`):**
In the present world, the free-will testing window is open, enabling genuine choice and conversion.
-/
theorem current_era_open_for_moral_choice :
    freeWillWindowOpen currentWorldEra ∧ acceptsMeritoriousConverts currentWorldEra := by
  unfold acceptsMeritoriousConverts freeWillWindowOpen currentWorldEra
  decide

/--
**Theorem (`messianic_clarity_closes_free_will_window` — *Yevamot* 24b; Isaiah 11:9):**
In *any* era where Divine truth becomes universally self-evident (`truthSelfEvident = true`),
the free-will testing window is closed — formally explaining both why converts are not
accepted in the Messianic era (*Yevamot* 24b) and why no new merits can be earned after
entering *Olam HaBa* (Book pp. 139–140).
-/
theorem messianic_clarity_closes_free_will_window (e : EpistemicEra)
    (hClear : e.truthSelfEvident = true) :
    ¬ freeWillWindowOpen e ∧ ¬ acceptsMeritoriousConverts e := by
  unfold acceptsMeritoriousConverts freeWillWindowOpen
  constructor <;> (intro h; rw [hClear] at h; exact Bool.noConfusion h.1)

/--
**Corollary (`no_converts_in_messianic_era` — *Yevamot* 24b):**
Instantiates the closure theorem directly to `messianicEra`.
-/
theorem no_converts_in_messianic_era :
    ¬ acceptsMeritoriousConverts messianicEra :=
  (messianic_clarity_closes_free_will_window messianicEra rfl).2

/--
**Unifying Theorem (`epistemic_hiddenness_needed_for_maximal_good`):**
Connects Section 1 (Ramchal's *Nahama D'Kisufa*) with Section 4C (*Yevamot* 24b):
If a teleological creation requires a free-will challenge (`M.hasChallenge ↔ freeWillWindowOpen e`),
then maximal bestowal of good *strictly requires* an initial era of epistemic hiddenness
(`e.truthSelfEvident = false`) before final Messianic disclosure!
-/
theorem epistemic_hiddenness_needed_for_maximal_good
    (M : TeleologicalModel) (e : EpistemicEra)
    (hLink : M.hasChallenge → freeWillWindowOpen e) :
    e.truthSelfEvident = false := by
  have ⟨_, _, hChal⟩ := ramchal_teleological_derivation M
  exact (hLink hChal).1

/--
**Two-Track Messianic Redemption (*Achishenah* vs. *Be'itah* — *Sanhedrin* 97a–98a; Book p. 141):**
- If Israel merits redemption through *teshuvah*, it is hastened (`t < deadline`, *Achishenah*).
- Otherwise, it arrives at the fixed upper bound (`t = deadline`, *Be'itah*, before year `6000`).
In both branches, redemption occurs within the finite horizon (`t ≤ deadline`).
-/
inductive RedemptionMode where
  | achishenah -- Hastened through collective merit & *teshuvah*
  | beitah     -- Arrives at the appointed deadline regardless
  deriving DecidableEq, Repr

def messianicDeadlineYear : Nat := 6000

def redemptionBounded (mode : RedemptionMode) (arrivalYear : Nat) : Prop :=
  match mode with
  | .achishenah => arrivalYear < messianicDeadlineYear
  | .beitah     => arrivalYear = messianicDeadlineYear

theorem redemption_always_within_horizon (mode : RedemptionMode) (arrivalYear : Nat)
    (h : redemptionBounded mode arrivalYear) :
    arrivalYear ≤ messianicDeadlineYear := by
  cases mode with
  | achishenah => exact Nat.le_of_lt h
  | beitah     => exact Nat.le_of_eq h

/-- Book's calendar span note (Book p. 141; *Sanhedrin* 97a): year 5781 leaves 219 years to 6000. -/
theorem remaining_span_from_5781 :
    messianicDeadlineYear - 5781 = 219 ∧ 5781 < messianicDeadlineYear := by
  unfold messianicDeadlineYear
  decide


/-! ## 5. Catalog of Formalized Claims & Cross-References -/

/-- Comprehensive citation catalog for Part 2A (Book pp. 103–141). -/
def catalog : List Entry :=
  [ { id        := "P2A-01"
    , title     := "Ramchal's Teleological Derivation & Bread of Shame (Nahama D'Kisufa)"
    , bookPages := "pp. 103–109"
    , tier      := .ethical
    , summary   := "From Creator self-sufficiency (Hatavah), strict dominance of earned over unearned good (Nahama D'Kisufa), and choice as the precondition for earning, maximal bestowal of good necessitates creating an arena of free will and challenge (Olam HaZeh as corridor to Olam HaBa)."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 103–109", note := "The Purpose of Life; infinite Giver; corridor to Olam HaBa; elevating physical pleasure." }
      , { kind := .torah,      ref := "Deuteronomy 8:16", note := "'In order to test you... to do good for you in your end.'" }
      , { kind := .talmud,     ref := "Mishnah Avot 4:16–17; Yerushalmi Orlah 1:3", note := "This world is a corridor (*prozdor*) to the World to Come; unearned gift produces 'bread of shame'." }
      , { kind := .commentary, ref := "Ramchal, Derech Hashem I.2.1–2; Mesillat Yesharim Ch. 1", note := "Classical derivation of Creation's purpose as bestowing maximal earned closeness to G-d." }
      ]
    }
  , { id        := "P2A-02"
    , title     := "Diminishing Physical Pleasure vs. Unbounded Spiritual Pleasure"
    , bookPages := "pp. 105–106"
    , tier      := .deductive
    , summary   := "Proves that decaying physical pleasure saturates with bounded total utility, whereas non-diminishing spiritual pleasure (e.g., Torah study) surpasses every finite bound."
    , sources   :=
      [ { kind := .book,    ref := "The Indisputable Truth, pp. 105–106", note := "Steak-house diminishing returns vs. Talmud learning enjoyment increasing over 2,711 folios." }
      , { kind := .midrash, ref := "Kohelet Rabbah 1:34", note := "No person leaves the world with half their physical desires fulfilled." }
      , { kind := .talmud,  ref := "Mishnah Avot 4:17", note := "One moment of spiritual bliss in Olam HaBa surpasses all life in this world." }
      ]
    }
  , { id        := "P2A-03"
    , title     := "613 Mitzvot Architecture (Taryag), Taxonomy, and Command Stability"
    , bookPages := "pp. 115–122"
    , tier      := .halakhic
    , summary   := "Verifies 248 positive + 365 negative = 613 = Torah (611) + 2 Sinai utterances, models the 3-way (Mishpatim/Edot/Chukim) and 2-way (Bein Adam LaMakom/LaChaveiro) taxonomies, and proves that Divine command grounding is invariant where contingent rationales collapse."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 115–122", note := "613 Mitzvot, Mishpatim vs. Chukim, Shabbat, Kashrut, and 'Why Be Religious? I'm a Good Person!'" }
      , { kind := .torah,      ref := "Deuteronomy 6:18; Leviticus 11:44; Micah 6:8", note := "Doing what is good in Hashem's eyes; holiness through Kashrut; objective definition of good." }
      , { kind := .talmud,     ref := "Talmud Bavli, Makkot 23b; Yoma 67b; Yoma 39a; Mishnah Yoma 8:9", note := "613 = 248 + 365 = 611 + 2; Mishpatim vs. Chukim; spiritual effect of forbidden foods." }
      , { kind := .commentary, ref := "Rambam, Hilchot Me'ilah 8:8; Saadia Gaon, Emunot VeDeot 3:1–2", note := "Threefold classification of mitzvot and submission to divine decree." }
      ]
    }
  , { id        := "P2A-04"
    , title     := "Motivation Dynamics: Mitokh Shelo Lishmah Ba Lishmah"
    , bookPages := "pp. 114, 134"
    , tier      := .ethical
    , summary   := "Formalizes monotone convergence from extrinsic motivation (*Shelo Lishmah*) to intrinsic devotion (*Lishmah*) under sustained Torah/mitzvah practice in both discrete stage and quantitative threshold models."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, p. 134", note := "Starting observance for its tangible benefits while aiming toward full commitment to Hashem." }
      , { kind := .talmud,     ref := "Talmud Bavli, Pesachim 50b; Sanhedrin 105b", note := "A person should always engage in Torah and mitzvot even *shelo lishmah*, for from *shelo lishmah* one arrives at *lishmah*." }
      , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Teshuvah 10:5", note := "Gradual pedagogical ascent from external incentives to pure love of G-d." }
      ]
    }
  , { id        := "P2A-05"
    , title     := "Torah Study vs. Action (Talmud Mevi Lidei Ma'aseh)"
    , bookPages := "pp. 109–115"
    , tier      := .halakhic
    , summary   := "Formalizes the Kiddushin 40b assembly debate as a Machloket and proves why study strictly dominates action whenever study leads to deed, while unlived study loses superiority."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 109–115", note := "Torah as Instruction Manual (*Hora'ah*); Peah 1:1; Rambam on fixed study times." }
      , { kind := .torah,      ref := "Deuteronomy 32:46–47; Joshua 1:8", note := "'For it is your life'; 'Recite it day and night so that you may observe to do all written in it.'" }
      , { kind := .talmud,     ref := "Talmud Bavli, Kiddushin 40b; Shabbat 31a; Mishnah Peah 1:1; Avot 1:17", note := "Study is greater because it leads to action; first judgment question on fixed Torah study." }
      , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Talmud Torah 3:7", note := "Make Torah study primary and do not defer until 'free time'." }
      ]
    }
  , { id        := "P2A-06"
    , title     := "Happiness & Contentment Theorem (HaSameach B'Chelko)"
    , bookPages := "pp. 123, 126–128"
    , tier      := .ethical
    , summary   := "Models contentment as `desire ≤ portion`: proves desire reduction achieves wealth without adding assets, whereas inflating desires (Kohelet 5:9; Kohelet Rabbah 1:34) and jealousy (Avot 4:28) guarantee perpetual deficit."
    , sources   :=
      [ { kind := .book,    ref := "The Indisputable Truth, pp. 123, 126–128", note := "Refining character traits; jealousy; happiness, meaning, and nourishing both body and soul." }
      , { kind := .torah,   ref := "Ecclesiastes (Kohelet) 5:9", note := "'A lover of money will never be satisfied with money.'" }
      , { kind := .talmud,  ref := "Mishnah Avot 4:1; Mishnah Avot 4:28", note := "'Who is rich? One who rejoices in his portion'; 'Jealousy, lust, and honor remove a person from the world.'" }
      , { kind := .midrash, ref := "Kohelet Rabbah 1:34", note := "One who has 100 wants 200; one who has 200 wants 400." }
      ]
    }
  , { id        := "P2A-07"
    , title     := "Marriage & Mutual Giving Equilibrium"
    , bookPages := "pp. 124–126"
    , tier      := .ethical
    , summary   := "Formalizes a 2-player symmetric marriage game (Give vs. Take): proves `(Give, Give)` strictly Pareto-dominates `(Take, Take)`, maximizes joint household welfare, and becomes a Nash equilibrium (and dominant strategy for a *ba'al chesed*) via character refinement."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 124–126", note := "Torah marital preparation, *middot* refinement, mutual giving, and *Hilchot Niddah* renewal." }
      , { kind := .talmud,     ref := "Talmud Bavli, Yevamot 62b; Kiddushin 30b", note := "Loving and honoring one's spouse more than oneself." }
      , { kind := .commentary, ref := "R. Eliyahu Dessler, Michtav MeEliyahu I ('Kuntres HaChesed')", note := "Love is the result of giving rather than taking." }
      ]
    }
  , { id        := "P2A-08"
    , title     := "Community & Chesed (Kindness) Risk-Pooling Network"
    , bookPages := "pp. 130–134"
    , tier      := .ethical
    , summary   := "Formalizes mutual-aid risk pooling (*Gemach*, *Hatzalah*, *Tomchei Shabbat*, *Chaverim*): proves a *chesed* community absorbs shocks that overwhelm isolated individuals while keeping every contributing member solvent."
    , sources   :=
      [ { kind := .book,   ref := "The Indisputable Truth, pp. 130–134", note := "Jewish communal unity, *Gemachs*, *Hatzalah*, *Bikur Cholim*, *Chaverim*, and charity." }
      , { kind := .torah,  ref := "Leviticus 19:18; Deuteronomy 15:7–8", note := "'Love your neighbor as yourself'; open-handed support for a brother in need." }
      , { kind := .talmud, ref := "Talmud Bavli, Shevuot 39a; Sukkah 49b", note := "'All of Israel are guarantors for one another'; *Gemilut Chasadim* surpasses even charity." }
      ]
    }
  , { id        := "P2A-09"
    , title     := "Significance of Finite Time & Vault Budget Allocation"
    , bookPages := "pp. 135–139"
    , tier      := .deductive
    , summary   := "Formalizes finite-horizon time allocation (Avot 2:15; King's Vault parable): proves every non-eternal distraction strictly crowds out eternal capacity, and verifies the parable's <1% remaining window."
    , sources   :=
      [ { kind := .book,   ref := "The Indisputable Truth, pp. 135–139", note := "Everything is Recorded; Significance of Time; King's Treasury Vault distractions parable." }
      , { kind := .torah,  ref := "Psalm 90:9–10; Ecclesiastes 9:12", note := "Life is 70–80 years and passes swiftly; man does not know his time." }
      , { kind := .talmud, ref := "Mishnah Avot 2:1; Mishnah Avot 2:15; Taanit 11a", note := "Watching eye and recorded book; 'The day is short, the work is great.'" }
      ]
    }
  , { id        := "P2A-10"
    , title     := "Shabbat as 1/60th of Olam HaBa & Perception Threshold"
    , bookPages := "pp. 119–121, 139–140"
    , tier      := .halakhic
    , summary   := "Verifies the exact 1/60 arithmetic ratio linking Shabbat to Olam HaBa (Berakhot 57b), connects it structurally to the Bitul b'Shishim flavor-perception boundary (Chullin 98a), and proves the Erev Shabbat preparation bound (Avodah Zarah 3a)."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 119–121, 139–140", note := "39 Melachot, Shabbat as a gift, and the Erev Shabbat / Olam HaBa preparation parallel." }
      , { kind := .torah,      ref := "Exodus 20:11; Deuteronomy 5:15", note := "Shabbat testifies to Creation and liberation from slavery." }
      , { kind := .talmud,     ref := "Talmud Bavli, Berakhot 57b; Chullin 98a; Shabbat 10b; Avodah Zarah 3a", note := "Shabbat is 1/60th of Olam HaBa; 1/60 flavor threshold; 'He who toils on Erev Shabbat eats on Shabbat.'" }
      , { kind := .commentary, ref := "Rambam, Hilchot Shabbat 30:15; Sefer HaKuzari 3:10", note := "Reward of Shabbat in both worlds and its role in preserving Israel." }
      ]
    }
  , { id        := "P2A-11"
    , title     := "Messiah, Universal Clarity & Free-Will Closure"
    , bookPages := "pp. 139–141"
    , tier      := .ethical
    , summary   := "Proves that self-evident Messianic/Olam HaBa clarity closes the free-will testing window (explaining Yevamot 24b's bar on Messianic-era converts), links epistemic hiddenness back to Ramchal's Nahama D'Kisufa theorem, and verifies the Achishenah/Be'itah bounded horizon."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 139–141", note := "Clarity in Olam HaBa ends the test; the Messiah; Achishenah vs. Be'itah; year 6,000 horizon." }
      , { kind := .torah,      ref := "Isaiah 11:9; Isaiah 60:22; Zechariah 14:9", note := "Universal knowledge of Hashem; 'In its time I will hasten it'; 'On that day Hashem will be One.'" }
      , { kind := .talmud,     ref := "Talmud Bavli, Yevamot 24b; Sanhedrin 97a–98a", note := "Converts are not accepted in the days of Mashiach; 6,000-year horizon and two redemption modes." }
      , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Issurei Biah 13:15; Hilchot Melachim 12", note := "Halakhic codification of Messianic-era conversion rules and universal knowledge." }
      ]
    }
  ]

/-- Verification that the Part 2A catalog is non-empty and every entry is well-cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Part2.PurposeAndMitzvot
