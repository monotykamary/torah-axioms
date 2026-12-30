import TorahAxioms.Kernel

/-!
# Part 2B: Theodicy, Jewish Continuity, 13 Principles, and Torah Practice

Formalizes Book pages 142–185 (PDF pages 148–191) of *The Indisputable Truth*,
cross-referenced with the Written Torah, Mishnah, Talmud, Midrash, and Rambam.

Sections:
1. **Theodicy ("Why Do Bad Things Happen to Good People?")** (pp. 142–153)
   - Two-Horizon Fairness Theorem (*Berakhot* 7a, *Kiddushin* 39b, *Avot* 4:16, *Deut* 7:10)
   - This-World Purification & Difficulty-Amplified Reward (*Ps* 94:12–13, *Avot* 5:23)
   - Free-Will Constraint on Moral Evil & Delayed Enforcement (*Deut* 30:19, *Berakhot* 33b, *Eccl* 8:11–13)
   - Partial-Information / Perspective Model & Wake-Up Escalation (*Berakhot* 60b, *Chullin* 7b, *Eccl* 7:14)
2. **Jewish Mission, Assimilation/Intermarriage & Education** (pp. 154–162)
   - Generational Continuity Recursion (*Deut* 6:7, *Deut* 11:19, *Exod* 19:6, *Kiddushin* 29a)
   - Exact Retention Monotonicity & 3–4 Generation Decay Bounds (Gordon–Horowitz / Pew model)
   - Foundational Stability (*Avot* 2:14)
3. **Rambam's 13 Fundamental Principles of Jewish Faith** (pp. 163–164)
   - Complete 13-element enumeration partitioned into 3 classical clusters (Commentary on Mishnah Sanhedrin Ch. 10)
4. ***Kavanah*, Practical *Halacha*, *Mussar*, Misconceptions, *Teshuvah*, Community & Rabbi** (pp. 165–185)
   - *Mitzvot Tzrichot Kavanah* vs. *Ein Tzrichot Kavanah* (*Machloket*: *Rosh Hashanah* 28a, *Berakhot* 13a, *SA OC* 60:4)
   - "Not All-or-Nothing" Monotonicity & Spiritual Ladder (*Avot* 2:1, *Kiddushin* 40b, *Sanhedrin* 74a, *Avot* 2:4)
   - *Teshuvah* 4-Step State Machine + Interpersonal Prerequisite + Resh Lakish's Theorem (*Yoma* 85b–86b, Rambam *Teshuvah* 2:2)
   - Community, *Minyan* (≥ 10), Personal Rabbi (*Avot* 1:6, 2:4, *Berakhot* 6a), and Immersive Study ("Boiling Pot")
5. **Cross-Referenced Catalog** verified by `catalogWellCited`.
-/

namespace TorahAxioms.Part2.TheodicyAndPractice

open TorahAxioms

/-! ============================================================================
    SECTION 1: WHY DO BAD THINGS HAPPEN TO GOOD PEOPLE? — THEODICY (pp. 142–153)
    ============================================================================ -/

/-- A two-horizon moral ledger separating finite earthly outcomes (*Olam HaZeh*)
    from eternal outcomes (*Olam HaBa*). Cf. *Kiddushin* 39b (*"Schar mitzvah
    b'hai alma leika"* — reward for mitzvot is not primarily in this world) and
    *Avot* 4:16 (this world as vestibule before the banquet hall). -/
structure TwoHorizonLedger where
  thisWorldPayoff : Int
  nextWorldPayoff : Int
  deriving DecidableEq, Repr

/-- Total justice across both horizons. -/
def TwoHorizonLedger.totalPayoff (l : TwoHorizonLedger) : Int :=
  l.thisWorldPayoff + l.nextWorldPayoff

/--
**Theorem (`two_horizon_fairness_general`, Berakhot 7a; Kiddushin 39b; Avot 4:16):**
Even when the finite earthly ledger exhibits apparent injustice
(`righteous.thisWorldPayoff < wicked.thisWorldPayoff`), global justice strictly
holds (`righteous.totalPayoff > wicked.totalPayoff`) whenever the eternal-horizon
differential exceeds the earthly gap.
-/
theorem two_horizon_fairness_general (righteous wicked : TwoHorizonLedger)
    (hEternalGap : wicked.thisWorldPayoff - righteous.thisWorldPayoff <
                   righteous.nextWorldPayoff - wicked.nextWorldPayoff) :
    righteous.totalPayoff > wicked.totalPayoff := by
  unfold TwoHorizonLedger.totalPayoff
  omega

/--
**Concrete Witness (`apparent_injustice_compatible_with_global_justice`):**
Formalizes the book's 95%/5% account (pp. 147, 149; *Deut* 7:10; *Psalms* 92:8):
- A righteous person (`95%` merit, `5%` debt) discharges the small debt in this
  world (`-5`) and receives eternal reward (`+9500`).
- A wicked person (`5%` merit, `95%` debt) receives earthly compensation
  ("Cash to the Face", `+5`) and faces the eternal deficit (`-9500`).
Locally `righteous < wicked`, yet globally `righteous > wicked`.
-/
theorem apparent_injustice_compatible_with_global_justice :
    ∃ (righteous wicked : TwoHorizonLedger),
      righteous.thisWorldPayoff < wicked.thisWorldPayoff ∧
      righteous.totalPayoff > wicked.totalPayoff := by
  refine ⟨⟨-5, 9500⟩, ⟨5, -9500⟩, ?_, ?_⟩ <;> decide

/--
**Theorem (`this_world_purification_strictly_better`, Psalms 94:12–13; Ramban on Job):**
Book p. 147: If the spiritual intensity of the World to Come strictly exceeds
earthly intensity (`nextWeight > thisWeight`), then discharging an unrepented
moral debt `debt > 0` in this world produces a strictly higher total outcome than
deferring that same debt to the next world.
-/
theorem this_world_purification_strictly_better
    (baseNextReward : Int) (debt thisWeight nextWeight : Int)
    (hDebt : debt > 0) (hWeight : nextWeight > thisWeight) :
    let paidHere : TwoHorizonLedger :=
      ⟨-(thisWeight * debt), baseNextReward⟩
    let paidNext : TwoHorizonLedger :=
      ⟨0, baseNextReward - nextWeight * debt⟩
    paidHere.totalPayoff > paidNext.totalPayoff := by
  dsimp only [TwoHorizonLedger.totalPayoff]
  have hDiff : (nextWeight - thisWeight) * debt > 0 :=
    Int.mul_pos (by omega) hDebt
  have hMul : nextWeight * debt > thisWeight * debt := by
    have hDist : (nextWeight - thisWeight) * debt = nextWeight * debt - thisWeight * debt :=
      Int.sub_mul nextWeight thisWeight debt
    omega
  omega

/-- Reward model reflecting *Avot* 5:23 (*"L'fum tza'ara agra"* — "According to the
    pain/effort is the reward") and *Deut* 8:16 (Book pp. 152–153). -/
def effortScaledReward (baseReward difficulty : Nat) : Nat :=
  baseReward * (1 + difficulty)

/--
**Theorem (`difficulty_amplifies_reward`, Avot 5:23; Deut 8:16):**
For any mitzvah with positive base value (`baseReward > 0`), overcoming strictly
greater hardship (`d₁ > d₂`) yields strictly greater eternal reward.
-/
theorem difficulty_amplifies_reward (baseReward d₁ d₂ : Nat)
    (hBase : baseReward > 0) (hDiff : d₁ > d₂) :
    effortScaledReward baseReward d₁ > effortScaledReward baseReward d₂ := by
  unfold effortScaledReward
  exact Nat.mul_lt_mul_of_pos_left (by omega) hBase


/-! ### 1.2 Free-Will Constraint on Moral Evil (pp. 153–154; Deut 30:19; Berakhot 33b) -/

/-- Fundamental moral choice polarity (*Deut* 30:19: "Life and death I have set
    before you... choose life"). -/
inductive MoralChoice where
  | good
  | harm
  deriving DecidableEq, Repr

/-- Capability profile of a moral agent in a given world architecture. -/
structure MoralAgency where
  canChoose : MoralChoice → Prop

/-- Genuine free moral choice (*Bechirah Chofshit*): both good and harm are live options
    within the agent's will (*Berakhot* 33b: *"Hakol b'yedei Shamayim chutz mi'yirat Shamayim"*). -/
def HasFreeMoralChoice (a : MoralAgency) : Prop :=
  a.canChoose .good ∧ a.canChoose .harm

/-- A world constraint that guarantees zero chosen harm by removing the capacity to choose harm. -/
def GuaranteesZeroChosenHarm (a : MoralAgency) : Prop :=
  ¬ a.canChoose .harm

/--
**Theorem (`zero_chosen_harm_eliminates_free_choice`, Deut 30:19; Berakhot 33b):**
Guaranteeing zero chosen moral harm structurally eliminates free moral choice.
-/
theorem zero_chosen_harm_eliminates_free_choice (a : MoralAgency) :
    GuaranteesZeroChosenHarm a → ¬ HasFreeMoralChoice a := by
  intro hZero hFree
  exact hZero hFree.2

/-- Contrapositive: genuine free moral choice entails the real possibility of chosen harm. -/
theorem free_choice_entails_possibility_of_harm (a : MoralAgency) :
    HasFreeMoralChoice a → ¬ GuaranteesZeroChosenHarm a := by
  intro hFree hZero
  exact hZero hFree.2

/-- Immediate payoff model explaining why God delays reward and punishment
    (Book pp. 153–154; *Ecclesiastes* 8:11–13). -/
structure ConsequenceRegime where
  immediateGoodPayoff : Int
  immediateHarmPayoff : Int
  deriving DecidableEq, Repr

/-- Under immediate payoff dominance (`immediateHarmPayoff < 0 ≤ immediateGoodPayoff`),
    pure self-interest already compels outward compliance without moral choice. -/
def CoercivelyCompelled (r : ConsequenceRegime) : Prop :=
  r.immediateHarmPayoff < 0 ∧ 0 ≤ r.immediateGoodPayoff

/-- Under delayed enforcement, both options remain immediately viable to a shortsighted
    agent, preserving room for genuine inner choice (*Yirat Shamayim*). -/
def PreservesDecisionSpace (r : ConsequenceRegime) : Prop :=
  r.immediateHarmPayoff ≥ 0

/--
**Theorem (`instant_punishment_destroys_noncoerced_choice`, Eccl 8:11–13):**
A regime of instant overwhelming punishment (`harmTemp - instantPenalty < 0`)
forces outward compliance and is incompatible with an uncoerced decision space.
-/
theorem instant_punishment_destroys_noncoerced_choice
    (goodPayoff harmTemptation instantPenalty : Int)
    (hGood : 0 ≤ goodPayoff)
    (hOverwhelm : instantPenalty > harmTemptation) :
    let r : ConsequenceRegime := ⟨goodPayoff, harmTemptation - instantPenalty⟩
    CoercivelyCompelled r ∧ ¬ PreservesDecisionSpace r := by
  dsimp only [CoercivelyCompelled, PreservesDecisionSpace]
  exact ⟨⟨by omega, hGood⟩, by omega⟩

/--
**Theorem (`delayed_enforcement_preserves_decision_space`, Eccl 8:11–13):**
When earthly consequence is delayed (`instantPenalty = 0`) and temptation is
non-negative, the immediate decision space stays open for genuine free choice.
-/
theorem delayed_enforcement_preserves_decision_space
    (goodPayoff harmTemptation : Int) (hTemp : 0 ≤ harmTemptation) :
    PreservesDecisionSpace ⟨goodPayoff, harmTemptation⟩ :=
  hTemp


/-! ### 1.3 Perspective / Partial-Information Model & Introspection (pp. 143–145, 149–152) -/

/-- An event viewed across a local/short window vs. the full providential arc
    (Book pp. 143–145: "one minute of a two-hour movie", car dent avoiding a fatal crash,
    elevator delay leading to marriage; *Berakhot* 60b *"Kol d'avid Rachmana l'tav avid"*). -/
structure ProvidentialEvent where
  localImpact     : Int
  longTermBenefit : Int
  deriving DecidableEq, Repr

/-- The event's net value once the full picture is revealed. -/
def ProvidentialEvent.globalImpact (e : ProvidentialEvent) : Int :=
  e.localImpact + e.longTermBenefit

/--
**Theorem (`locally_negative_can_be_globally_positive`, Berakhot 60b; Micah 7:8):**
An event that is genuinely painful locally (`localImpact < 0`) is strictly positive
globally (`globalImpact > 0`) whenever its downstream benefit exceeds the local loss.
-/
theorem locally_negative_can_be_globally_positive (e : ProvidentialEvent)
    (hNeg : e.localImpact < 0) (hBenefit : e.longTermBenefit > -e.localImpact) :
    e.localImpact < 0 ∧ e.globalImpact > 0 := by
  unfold ProvidentialEvent.globalImpact
  exact ⟨hNeg, by omega⟩

/--
**Theorem (`locally_positive_can_be_globally_negative`):**
Book p. 144 (the lottery-win counterexample): conversely, a locally pleasant windfall
(`localImpact > 0`) can produce a strictly negative net outcome (`globalImpact < 0`).
-/
theorem locally_positive_can_be_globally_negative (e : ProvidentialEvent)
    (hPos : e.localImpact > 0) (hHarm : e.longTermBenefit < -e.localImpact) :
    e.localImpact > 0 ∧ e.globalImpact < 0 := by
  unfold ProvidentialEvent.globalImpact
  exact ⟨hPos, by omega⟩

/-- Concrete witness of both sign inversions under partial observation
    (e.g., dented car `-2000` saving a life `+1000000`; sudden windfall `+10000`
    causing family collapse `-50000`). -/
theorem partial_window_sign_inversions :
    (ProvidentialEvent.mk (-2000) 1000000).localImpact < 0 ∧
    (ProvidentialEvent.mk (-2000) 1000000).globalImpact > 0 ∧
    (ProvidentialEvent.mk 10000 (-50000)).localImpact > 0 ∧
    (ProvidentialEvent.mk 10000 (-50000)).globalImpact < 0 := by
  decide

/-- Escalating wake-up call intensity (Book pp. 149–152; *Eccl* 7:14; *Lam* 3:40;
    *Berakhot* 5a; *Deut* 8:5): waking up after `k₁ < k₂` warnings strictly limits
    cumulative affliction compared to ignoring earlier signals. -/
def cumulativeWakeupCost : Nat → Nat
  | 0     => 0
  | n + 1 => cumulativeWakeupCost n + (n + 1)

/--
**Theorem (`early_introspection_reduces_suffering`, Eccl 7:14; Berakhot 5a):**
Performing *Cheshbon HaNefesh* (introspection) after fewer wake-up signals (`k₁ < k₂`)
incurs strictly lower cumulative affliction than delaying repentance.
-/
theorem early_introspection_reduces_suffering {k₁ k₂ : Nat} (h : k₁ < k₂) :
    cumulativeWakeupCost k₁ < cumulativeWakeupCost k₂ := by
  induction k₂ with
  | zero => omega
  | succ m ih =>
    simp only [cumulativeWakeupCost]
    by_cases hEq : k₁ = m
    · subst hEq; omega
    · have hPrev := ih (by omega)
      omega


/-! ============================================================================
    SECTION 2: JEWISH MISSION, ASSIMILATION & EDUCATION (pp. 154–162)
    ============================================================================ -/

/-- Exact scaled generational continuity recursion without floating-point rounding.
    Given initial cohort `pop0` and per-generation retention rate `r` (out of `100`),
    `survivingNum pop0 r g` is the exact numerator of `pop0 * (r / 100)^g` over
    the common denominator `100^g`.
    Cross-ref: *Deut* 6:7 (*"V'shinantam l'vanecha"*), *Deut* 11:19, *Exod* 19:6,
    *Kiddushin* 29a. -/
def survivingNum (pop0 r : Nat) : Nat → Nat
  | 0     => pop0
  | g + 1 => survivingNum pop0 r g * r

/-- Closed form of the generational continuity recursion: `survivingNum pop0 r g = pop0 * r^g`. -/
theorem survivingNum_closed_form (pop0 r g : Nat) :
    survivingNum pop0 r g = pop0 * r ^ g := by
  induction g with
  | zero => simp [survivingNum]
  | succ k ih =>
    simp [survivingNum, ih, Nat.pow_succ, Nat.mul_assoc]

/-- Strict monotonicity of positive powers on `Nat`. -/
theorem nat_pow_strict_mono {a b g : Nat} (hab : a < b) (hg : g ≥ 1) :
    a ^ g < b ^ g := by
  induction g with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using hab
    | succ m =>
      have hk : a ^ (m + 1) < b ^ (m + 1) := ih (by omega)
      have hPosB : b > 0 := by omega
      have hStep1 : a ^ (m + 1) * a ≤ a ^ (m + 1) * b :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
      have hStep2 : a ^ (m + 1) * b < b ^ (m + 1) * b :=
        Nat.mul_lt_mul_of_pos_right hk hPosB
      simpa [Nat.pow_succ] using Nat.lt_of_le_of_lt hStep1 hStep2

/--
**Theorem (`retention_monotone_in_education`, Deut 6:7; Deut 11:19; Kiddushin 29a):**
For any non-empty starting community (`pop0 > 0`) and any number of future
generations (`g ≥ 1`), strictly higher educational/communal retention (`r₁ > r₂`)
strictly increases surviving Jewish identity across generations.
-/
theorem retention_monotone_in_education (pop0 r₁ r₂ g : Nat)
    (hPop : pop0 > 0) (hEdu : r₁ > r₂) (hGen : g ≥ 1) :
    survivingNum pop0 r₁ g > survivingNum pop0 r₂ g := by
  rw [survivingNum_closed_form, survivingNum_closed_form]
  exact Nat.mul_lt_mul_of_pos_left (nat_pow_strict_mono hEdu hGen) hPop

/-- Exact percentage of a starting cohort surviving after `g` generations at retention `r%`,
    rounded down: `(100 * r^g) / 100^g`. -/
def survivingPercent (r g : Nat) : Nat :=
  (100 * r ^ g) / (100 ^ g)

/--
**Theorem (`low_retention_rapid_decay`, Book pp. 155–160, Gordon–Horowitz / Pew model):**
Using the book's empirical retention figures (`15%` retention for 85% intermarriage;
`21%` for 79%; `76%` for 24%; `98%` for 2% Modern Orthodox):
1. At `r = 15%`, after 3 generations less than `0.4%` survives (`15^3 < 4000` of `100^3`)
   and after 4 generations less than `0.1%` survives (`15^4 < 100000` of `100^4`).
2. At `r = 21%`, after 3 generations less than `1%` survives (`21^3 < 10000` of `100^3`).
3. At `r = 98%` (strong Jewish day-school / communal education), after 3 generations
   over `94%` survives and after 4 generations over `92%` survives.
4. After 3 generations, `98%` retention preserves more than `270×` the affiliated
   descendants of `15%` retention.
-/
theorem low_retention_rapid_decay :
    survivingNum 1 15 3 * 250 < 100 ^ 3 ∧
    survivingNum 1 15 4 * 1000 < 100 ^ 4 ∧
    survivingNum 1 21 3 * 100 < 100 ^ 3 ∧
    survivingPercent 98 3 ≥ 94 ∧
    survivingPercent 98 4 ≥ 92 ∧
    survivingNum 1 98 3 > 270 * survivingNum 1 15 3 := by
  decide

/-- Skyscraper foundation model (Book pp. 161–162; *Avot* 2:14 *"Da mah shetashiv l'apikorus"*):
    accumulated Torah superstructure (`stories`) stays resilient under external challenge
    only when supported by sufficient foundational depth (`foundationDepth`). -/
structure KnowledgeEdifice where
  foundationDepth : Nat  -- Mastery of core foundations (13 Principles, proofs, rationale)
  storiesBuilt    : Nat  -- Breadth of Talmud/Halacha/practice built atop it
  deriving DecidableEq, Repr

/-- An edifice withstands a challenge of intensity `c` when its foundation meets `c`. -/
def KnowledgeEdifice.withstands (e : KnowledgeEdifice) (challenge : Nat) : Bool :=
  e.foundationDepth ≥ challenge

/--
**Theorem (`foundation_required_under_challenge`, Avot 2:14):**
No amount of superstructure (`storiesBuilt`) compensates for a zero foundation
when confronting any positive ideological challenge (`challenge > 0`).
-/
theorem foundation_required_under_challenge (stories challenge : Nat) (hChal : challenge > 0) :
    (KnowledgeEdifice.mk 0 stories).withstands challenge = false := by
  unfold KnowledgeEdifice.withstands
  simp
  omega


/-! ============================================================================
    SECTION 3: RAMBAM'S 13 FUNDAMENTAL PRINCIPLES OF JEWISH FAITH (pp. 163–164)
    ============================================================================ -/

/-- The 3 thematic clusters organizing Rambam's 13 Principles (Book pp. 162–165):
    1. God's Nature (Principles 1–5)
    2. Prophecy & Divinity of Torah (Principles 6–9)
    3. Providence, Reward/Punishment & Eschatology (Principles 10–13) -/
inductive PrincipleCluster where
  | godsNature
  | prophecyAndTorah
  | providenceAndEschatology
  deriving DecidableEq, Repr

/-- Rambam's 13 Fundamental Principles of Jewish Faith (*Ikarei HaEmunah*),
    from his *Commentary on the Mishnah*, Sanhedrin Ch. 10 (*Perek Chelek*),
    presented on Book pp. 163–165. -/
inductive Principle13 where
  | creatorAndGuide      -- 1. God exists, creates, and guides all beings (Hashgachah Pratit)
  | unity                -- 2. God's absolute, indivisible Unity
  | incorporeality       -- 3. God is incorporeal and free of physical form
  | eternalityExNihilo   -- 4. God is First and Last, creating Ex Nihilo
  | exclusiveWorship     -- 5. God alone is worthy of worship and prayer
  | prophecy             -- 6. All words of the Prophets are true
  | mosesProphecy        -- 7. Moses is the greatest and unique prophet
  | divinityOfTorah      -- 8. The entire Written & Oral Torah was given to Moses from God
  | immutabilityOfTorah  -- 9. The Torah is eternal and will never be replaced or altered
  | omniscience          -- 10. God knows all human deeds and thoughts
  | rewardAndPunishment  -- 11. God rewards obedience and punishes transgression
  | messianicEra         -- 12. The coming of the Messiah (Moshiach)
  | resurrectionOfDead   -- 13. The resurrection of the dead (Techiyat HaMetim)
  deriving DecidableEq, Repr

/-- Canonical ordered list of all 13 Principles. -/
def allPrinciples : List Principle13 :=
  [ .creatorAndGuide
  , .unity
  , .incorporeality
  , .eternalityExNihilo
  , .exclusiveWorship
  , .prophecy
  , .mosesProphecy
  , .divinityOfTorah
  , .immutabilityOfTorah
  , .omniscience
  , .rewardAndPunishment
  , .messianicEra
  , .resurrectionOfDead
  ]

/-- Ordinal number (`1..13`) of each Principle. -/
def Principle13.number : Principle13 → Nat
  | .creatorAndGuide     => 1
  | .unity               => 2
  | .incorporeality      => 3
  | .eternalityExNihilo  => 4
  | .exclusiveWorship    => 5
  | .prophecy            => 6
  | .mosesProphecy       => 7
  | .divinityOfTorah     => 8
  | .immutabilityOfTorah => 9
  | .omniscience         => 10
  | .rewardAndPunishment => 11
  | .messianicEra        => 12
  | .resurrectionOfDead  => 13

/-- Cluster assignment of each Principle (matching Book pp. 162–165). -/
def Principle13.cluster : Principle13 → PrincipleCluster
  | .creatorAndGuide     => .godsNature
  | .unity               => .godsNature
  | .incorporeality      => .godsNature
  | .eternalityExNihilo  => .godsNature
  | .exclusiveWorship    => .godsNature
  | .prophecy            => .prophecyAndTorah
  | .mosesProphecy       => .prophecyAndTorah
  | .divinityOfTorah     => .prophecyAndTorah
  | .immutabilityOfTorah => .prophecyAndTorah
  | .omniscience         => .providenceAndEschatology
  | .rewardAndPunishment => .providenceAndEschatology
  | .messianicEra        => .providenceAndEschatology
  | .resurrectionOfDead  => .providenceAndEschatology

/-- Primary Torah/Talmud source for each of Rambam's 13 Principles
    (anchored in Rambam's Commentary on Mishnah Sanhedrin Ch. 10). -/
def Principle13.source : Principle13 → Citation
  | .creatorAndGuide =>
      ⟨.torah, "Genesis 1:1; Exodus 20:2",
       "Creator and Guide of all existence; Hashgachah Pratit (Mishnah Sanhedrin 10:1 comm.)."⟩
  | .unity =>
      ⟨.torah, "Deuteronomy 6:4",
       "Shema Yisrael: absolute, indivisible divine Unity (Rambam, Yesodei HaTorah 1:7)."⟩
  | .incorporeality =>
      ⟨.torah, "Deuteronomy 4:15; Berakhot 31b",
       "No physical form; anthropomorphic idioms are 'the Torah speaking in human language'."⟩
  | .eternalityExNihilo =>
      ⟨.torah, "Isaiah 44:6; Deuteronomy 33:27",
       "God precedes all existence as First and Last, creating Ex Nihilo."⟩
  | .exclusiveWorship =>
      ⟨.torah, "Exodus 20:3; Exodus 22:19",
       "Worship and prayer are directed exclusively to God with no intermediaries."⟩
  | .prophecy =>
      ⟨.torah, "Numbers 12:6; Deuteronomy 18:15",
       "Authenticity and truth of prophetic revelation."⟩
  | .mosesProphecy =>
      ⟨.torah, "Deuteronomy 34:10; Numbers 12:7–8",
       "Moses' direct, unparalleled prophecy ('face to face')."⟩
  | .divinityOfTorah =>
      ⟨.talmud, "Sanhedrin 99a; Exodus 24:12",
       "Torah Min HaShamayim: both Written and Oral Torah communicated to Moses from Heaven."⟩
  | .immutabilityOfTorah =>
      ⟨.torah, "Deuteronomy 13:1; Deuteronomy 29:28",
       "Neither add nor subtract; the Torah is eternal and never superseded."⟩
  | .omniscience =>
      ⟨.torah, "Psalms 33:15; Jeremiah 32:19",
       "God fashions every heart and perceives all human thoughts and deeds."⟩
  | .rewardAndPunishment =>
      ⟨.torah, "Exodus 32:32–33; Deuteronomy 7:9–10",
       "Divine justice rewarding mitzvot and holding transgressions accountable."⟩
  | .messianicEra =>
      ⟨.talmud, "Sanhedrin 97b–99a; Deuteronomy 30:1–5; Numbers 24:17",
       "Anticipation of the Davidic Messiah and the universal era of peace and knowledge of God."⟩
  | .resurrectionOfDead =>
      ⟨.talmud, "Mishnah Sanhedrin 10:1; Daniel 12:2",
       "Techiyat HaMetim: resurrection of the dead and ultimate judgment."⟩

/-- **Theorem (`allPrinciples_length`):** Exactly 13 fundamental principles exist. -/
theorem allPrinciples_length : allPrinciples.length = 13 := by
  decide

/-- **Theorem (`allPrinciples_complete`):** Every `Principle13` appears in `allPrinciples`. -/
theorem allPrinciples_complete (p : Principle13) : p ∈ allPrinciples := by
  cases p <;> decide

/-- **Theorem (`allPrinciples_unique_occurrence`):** Every principle appears exactly once. -/
theorem allPrinciples_unique_occurrence (p : Principle13) : allPrinciples.count p = 1 := by
  cases p <;> decide

/-- **Theorem (`cluster_partition_sizes`):**
    The 13 principles partition cleanly into 5 (God's Nature) + 4 (Prophecy & Torah) +
    4 (Providence & Eschatology) = 13. -/
theorem cluster_partition_sizes :
    (allPrinciples.filter (fun p => p.cluster == .godsNature)).length = 5 ∧
    (allPrinciples.filter (fun p => p.cluster == .prophecyAndTorah)).length = 4 ∧
    (allPrinciples.filter (fun p => p.cluster == .providenceAndEschatology)).length = 4 := by
  decide

/-- **Theorem (`allPrinciples_well_sourced`):** Every principle carries a non-empty citation. -/
theorem allPrinciples_well_sourced (p : Principle13) :
    !p.source.ref.isEmpty = true := by
  cases p <;> decide

/-- Rambam's completeness criterion (Book p. 163; Commentary on Mishnah Sanhedrin 10:1):
    affirming the full foundation requires accepting all 13 principles. -/
def acceptsAll13 (beliefs : Principle13 → Bool) : Bool :=
  allPrinciples.all beliefs

/-- **Theorem (`acceptsAll13_iff`):** `acceptsAll13 beliefs = true` iff every principle is affirmed. -/
theorem acceptsAll13_iff (beliefs : Principle13 → Bool) :
    acceptsAll13 beliefs = true ↔ ∀ p : Principle13, beliefs p = true := by
  unfold acceptsAll13
  constructor
  · intro h p
    have hAll := List.all_eq_true.mp h
    exact hAll p (allPrinciples_complete p)
  · intro h
    exact List.all_eq_true.mpr (fun p _ => h p)


/-! ============================================================================
    SECTION 4: KAVANAH, MISCONCEPTIONS, TESHUVAH, COMMUNITY & RABBI (pp. 165–185)
    ============================================================================ -/

/-! ### 4.1 Action + *Kavanah* (Intent) (pp. 165–170; Berakhot 13a, Rosh Hashanah 28a) -/

/-- The classical Talmudic *machloket* over whether fulfilling a mitzvah legally
    requires conscious intent (*kavanah*) to fulfill God's command. -/
inductive KavanahRuling where
  | requiresKavanah  -- *Mitzvot tzrichot kavanah* (Rava / Shulchan Aruch OC 60:4)
  | actionSuffices   -- *Mitzvot ein tzrichot kavanah* (Rabbah / Tannaic view, RH 28a)
  deriving DecidableEq, Repr

/-- Formal *Machloket* record holding both authoritative halakhic positions respectfully. -/
def kavanahMachloket : Machloket KavanahRuling :=
  { topic      := "Whether mitzvot require conscious intent (kavanah) for baseline halakhic fulfillment"
  , authorityA := "Rava; Shulchan Aruch (Orach Chaim 60:4); Mishnah Berurah (60:10)"
  , readingA   := .requiresKavanah
  , authorityB := "Rabbah / Tannaic view (Rosh Hashanah 28a–28b; Berakhot 13a)"
  , readingB   := .actionSuffices
  , source     := ⟨.talmud, "Rosh Hashanah 28a–28b; Berakhot 13a; Shulchan Aruch OC 60:4",
                   "Classical machloket: Mitzvot Tzrichot Kavanah vs. Mitzvot Ein Tzrichot Kavanah."⟩
  }

/-- Record of a single mitzvah performance: external deed plus conscious intent
    (*"Ka'asher tzivah Hashem"* — as Hashem commanded, Book pp. 165–168). -/
structure MitzvahAct where
  actionDone     : Bool
  kavanahPresent : Bool
  deriving DecidableEq, Repr

/-- Baseline halakhic fulfillment under a given ruling. -/
def fulfilledUnder (r : KavanahRuling) (m : MitzvahAct) : Bool :=
  match r with
  | .requiresKavanah => m.actionDone && m.kavanahPresent
  | .actionSuffices  => m.actionDone

/-- Three-tier fulfillment quality distinguishing unfulfilled, baseline mechanical
    performance, and elevated performance with full *kavanah* (Chofetz Chaim, Book p. 167). -/
inductive FulfillmentTier where
  | unfulfilled
  | baseline
  | elevated
  deriving DecidableEq, Repr

def FulfillmentTier.score : FulfillmentTier → Nat
  | .unfulfilled => 0
  | .baseline    => 1
  | .elevated    => 2

/-- Evaluates a mitzvah act under ruling `r`:
    - Action + *kavanah* always achieves `.elevated`.
    - Action without *kavanah* achieves `.baseline` under `actionSuffices` and `.unfulfilled`
      under `requiresKavanah`.
    - Missing action is always `.unfulfilled` (*Avot* 1:17: *"Lo hamidrash hu ha-ikar ela hama'aseh"*). -/
def evaluateMitzvah (r : KavanahRuling) (m : MitzvahAct) : FulfillmentTier :=
  if !m.actionDone then
    .unfulfilled
  else if m.kavanahPresent then
    .elevated
  else
    match r with
    | .requiresKavanah => .unfulfilled
    | .actionSuffices  => .baseline

/--
**Theorem (`kavanah_satisfies_both_opinions`, RH 28a; SA OC 60:4):**
Performing a mitzvah with conscious *kavanah* fulfills the obligation under **both**
sides of the *machloket*.
-/
theorem kavanah_satisfies_both_opinions :
    fulfilledUnder kavanahMachloket.readingA ⟨true, true⟩ = true ∧
    fulfilledUnder kavanahMachloket.readingB ⟨true, true⟩ = true := by
  decide

/--
**Theorem (`machloket_splits_on_mechanical_action`, RH 28a; Berakhot 13a):**
The exact point of divergence in the *machloket* is a deed performed without *kavanah*.
-/
theorem machloket_splits_on_mechanical_action :
    fulfilledUnder kavanahMachloket.readingA ⟨true, false⟩ = false ∧
    fulfilledUnder kavanahMachloket.readingB ⟨true, false⟩ = true := by
  decide

/--
**Theorem (`action_required_under_every_ruling`, Avot 1:17):**
Thought alone without executing the required action never fulfills a positive deed mitzvah.
-/
theorem action_required_under_every_ruling (r : KavanahRuling) (k : Bool) :
    fulfilledUnder r ⟨false, k⟩ = false := by
  cases r <;> rfl

/--
**Theorem (`kavanah_strictly_elevates_every_ruling`, Chofetz Chaim; Ahavat Chessed 23:3):**
Under *every* halakhic ruling (even *Mitzvot Ein Tzrichot Kavanah*), adding conscious
*kavanah* (*"Ka'asher tzivah Hashem"*) strictly increases the spiritual fulfillment tier
over mechanical action alone.
-/
theorem kavanah_strictly_elevates_every_ruling (r : KavanahRuling) :
    (evaluateMitzvah r ⟨true, true⟩).score > (evaluateMitzvah r ⟨true, false⟩).score := by
  cases r <;> decide


/-! ### 4.2 "Not All-or-Nothing" Monotonicity & The Spiritual Ladder (pp. 171–179) -/

/-- Cumulative merit across `n` performed mitzvot, where the `k`-th mitzvah contributes
    weight `weight k`. Cross-ref: *Avot* 2:1 (*"Hevei zahir b'mitzvah kalah k'vachamurah"*),
    *Kiddushin* 40b (every single mitzvah can tip the scale of judgment). -/
def cumulativeMerit (weight : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => cumulativeMerit weight n + weight n

/--
**Theorem (`every_mitzvah_strictly_increases_merit`, Avot 2:1; Kiddushin 40b):**
Book pp. 171–173 ("Every Mitzvah is Golden"): as long as every mitzvah carries positive
value (`∀ k, weight k > 0`), performing one more mitzvah strictly increases cumulative merit:
`merit (n + 1) > merit n`.
-/
theorem every_mitzvah_strictly_increases_merit (weight : Nat → Nat)
    (hPos : ∀ k, weight k > 0) (n : Nat) :
    cumulativeMerit weight (n + 1) > cumulativeMerit weight n := by
  simp only [cumulativeMerit]
  have h := hPos n
  omega

/--
**Theorem (`cumulative_merit_strict_mono`):**
Doing strictly more mitzvot (`n₁ < n₂`) always yields strictly greater cumulative merit.
-/
theorem cumulative_merit_strict_mono (weight : Nat → Nat)
    (hPos : ∀ k, weight k > 0) {n₁ n₂ : Nat} (hLt : n₁ < n₂) :
    cumulativeMerit weight n₁ < cumulativeMerit weight n₂ := by
  induction n₂ with
  | zero => omega
  | succ m ih =>
    have hStep := every_mitzvah_strictly_increases_merit weight hPos m
    by_cases hEq : n₁ = m
    · subst hEq; exact hStep
    · exact Nat.lt_trans (ih (by omega)) hStep

/--
**Theorem (`refute_all_or_nothing_fallacy`, Book pp. 171–173):**
Even if an individual is currently far from full observance (`0 < k < 613`), observing
those `k` mitzvot yields strictly greater eternal merit than observing `0`.
-/
theorem refute_all_or_nothing_fallacy (weight : Nat → Nat)
    (hPos : ∀ k, weight k > 0) (k : Nat) (hk : 0 < k) :
    cumulativeMerit weight k > cumulativeMerit weight 0 :=
  cumulative_merit_strict_mono weight hPos hk

/-- The Spiritual Ladder model (Book pp. 174, 178–179; *Sanhedrin* 74a; *Avot* 2:4):
    spiritual achievement is measured by rungs climbed (`currentRung - startRung`),
    not absolute starting privilege. -/
structure LadderProgress where
  startRung   : Nat
  currentRung : Nat
  deriving DecidableEq, Repr

def LadderProgress.stepsClimbed (p : LadderProgress) : Nat :=
  p.currentRung - p.startRung

/--
**Theorem (`ladder_climb_beats_starting_position`, Book p. 179; Avot 2:4; Sanhedrin 74a):**
Book p. 179's exact numerical illustration: a person starting at rung `1` who climbs to
rung `61` (`60` steps) achieves strictly greater spiritual growth than one starting at
rung `90` who climbs to rung `99` (`9` steps), even though `61 < 99`.
-/
theorem ladder_climb_beats_starting_position :
    let climberA : LadderProgress := ⟨1, 61⟩
    let climberB : LadderProgress := ⟨90, 99⟩
    climberA.currentRung < climberB.currentRung ∧
    climberA.stepsClimbed > climberB.stepsClimbed := by
  decide

/-- Dynamic non-stagnation step (Book p. 179, *Or HaChaim*): on the spiritual ladder,
    active growth ascends (`+1`) while passive neglect drifts downward (`-1`). -/
def ladderStep (rung : Int) (activelyGrowing : Bool) : Int :=
  if activelyGrowing then rung + 1 else rung - 1

/--
**Theorem (`no_spiritual_stagnation`, Book p. 179):**
On every step, an agent either strictly ascends or strictly descends; stasis is impossible.
-/
theorem no_spiritual_stagnation (rung : Int) (activelyGrowing : Bool) :
    ladderStep rung activelyGrowing ≠ rung := by
  cases activelyGrowing <;> unfold ladderStep <;> simp <;> omega


/-! ### 4.3 *Teshuvah* (Repentance) State Machine & Resh Lakish's Theorem (pp. 176–180) -/

/-- Classical halakhic distinction between sins against God and sins against fellow humans
    (*Mishnah Yoma* 8:9; *Yoma* 85b; Book p. 180). -/
inductive SinDomain where
  | beinAdamLaMakom     -- Between a person and God
  | beinAdamLeChaveiro  -- Between a person and a fellow human being
  deriving DecidableEq, Repr

/-- Complete state record for a *teshuvah* attempt, encoding Rambam's 4 essential steps
    (*Hilchot Teshuvah* 2:2), the interpersonal appeasement requirement (*Yoma* 85b),
    and the *"Echta v'ashuv"* ("I will sin and repent later") blocker (*Yoma* 85b; Book p. 177). -/
structure TeshuvahState where
  cessation               : Bool  -- 1. Azivat HaChet (abandoning the sin)
  regret                  : Bool  -- 2. Charatah (sincere remorse)
  confession              : Bool  -- 3. Vidui (verbal confession)
  futureCommitment        : Bool  -- 4. Kabbalah LeAtid (firm resolve for the future)
  soughtVictimForgiveness : Bool  -- Interpersonal prerequisite (Yoma 85b)
  premeditatedSinToRepent : Bool  -- "Echta v'ashuv" abuse flag (Yoma 85b)
  deriving DecidableEq, Repr

/-- All four Rambam steps (*Hilchot Teshuvah* 2:2) are satisfied. -/
def TeshuvahState.fourStepsComplete (t : TeshuvahState) : Bool :=
  t.cessation && t.regret && t.confession && t.futureCommitment

/-- Validity predicate for complete *teshuvah* given the sin's domain. -/
def teshuvahValid (dom : SinDomain) (t : TeshuvahState) : Bool :=
  t.fourStepsComplete &&
  !t.premeditatedSinToRepent &&
  match dom with
  | .beinAdamLaMakom    => true
  | .beinAdamLeChaveiro => t.soughtVictimForgiveness

/--
**Theorem (`teshuvah_requires_all_four_steps`, Rambam Hilchot Teshuvah 2:2):**
Any valid *teshuvah* necessarily includes cessation, regret, confession, and future commitment.
-/
theorem teshuvah_requires_all_four_steps (dom : SinDomain) (t : TeshuvahState)
    (hValid : teshuvahValid dom t = true) :
    t.cessation = true ∧
    t.regret = true ∧
    t.confession = true ∧
    t.futureCommitment = true := by
  cases dom <;> cases t <;>
    simp_all [teshuvahValid, TeshuvahState.fourStepsComplete]

/--
**Theorem (`interpersonal_sin_requires_victim_forgiveness`, Mishnah Yoma 8:9; Yoma 85b):**
For sins between people (`beinAdamLeChaveiro`), *teshuvah* toward God alone does NOT atone
unless the wrongdoer first seeks forgiveness from the harmed person.
-/
theorem interpersonal_sin_requires_victim_forgiveness (t : TeshuvahState)
    (hNoApology : t.soughtVictimForgiveness = false) :
    teshuvahValid .beinAdamLeChaveiro t = false := by
  simp [teshuvahValid, hNoApology]

/--
**Theorem (`sin_to_repent_blocks_teshuvah`, Yoma 85b; Book p. 177):**
Saying *"I will sin and later repent"* (`premeditatedSinToRepent = true`) blocks the
availability of *teshuvah* regardless of domain.
-/
theorem sin_to_repent_blocks_teshuvah (dom : SinDomain) (t : TeshuvahState)
    (hAbuse : t.premeditatedSinToRepent = true) :
    teshuvahValid dom t = false := by
  cases dom <;> simp [teshuvahValid, hAbuse]

/--
**Theorem (`sincere_divine_teshuvah_always_accepted`, Rashi on Exod 34:6–7; Isa 55:7):**
For sins strictly between a person and God, completing the 4 sincere steps (without
premeditated *"echta v'ashuv"* abuse) is always accepted—no sinner is locked out.
-/
theorem sincere_divine_teshuvah_always_accepted (t : TeshuvahState)
    (h1 : t.cessation = true) (h2 : t.regret = true)
    (h3 : t.confession = true) (h4 : t.futureCommitment = true)
    (hNoAbuse : t.premeditatedSinToRepent = false) :
    teshuvahValid .beinAdamLaMakom t = true := by
  simp [teshuvahValid, TeshuvahState.fourStepsComplete, h1, h2, h3, h4, hNoAbuse]

/-- Moral ledger classification of a past deed in *Yoma* 86b. -/
inductive MoralStatus where
  | zadon   -- Intentional transgression
  | shogeg  -- Unintentional error
  | zechut  -- Positive merit
  deriving DecidableEq, Repr

/-- Signed moral ledger score reflecting severity/merit ordering. -/
def MoralStatus.score : MoralStatus → Int
  | .zadon  => -2
  | .shogeg => -1
  | .zechut => 2

/-- Spiritual motive animating *teshuvah* in Resh Lakish's teaching (*Yoma* 86b). -/
inductive TeshuvahMotive where
  | meYirah   -- Out of fear / awe of consequence
  | meAhavah  -- Out of love of God
  deriving DecidableEq, Repr

/-- **Resh Lakish's State Transition (*Yoma* 86b):**
    When valid *teshuvah* is achieved on an intentional transgression (`zadon`):
    - *Teshuvah MeYirah* (fear) downgrades `zadon` → `shogeg` (unintentional error).
    - *Teshuvah MeAhavah* (love) transforms `zadon` → `zechut` (positive merit)!
    If *teshuvah* is incomplete/invalid, the status remains unchanged. -/
def reshLakishTransform (dom : SinDomain) (t : TeshuvahState)
    (motive : TeshuvahMotive) (status : MoralStatus) : MoralStatus :=
  if teshuvahValid dom t then
    match status, motive with
    | .zadon, .meYirah  => .shogeg
    | .zadon, .meAhavah => .zechut
    | s,      _         => s
  else
    status

/--
**Theorem (`resh_lakish_yirah`, Yoma 86b):**
Valid *teshuvah* out of fear/awe downgrades intentional transgressions (`zadon`)
into unintentional errors (`shogeg`).
-/
theorem resh_lakish_yirah (dom : SinDomain) (t : TeshuvahState)
    (hValid : teshuvahValid dom t = true) :
    reshLakishTransform dom t .meYirah .zadon = .shogeg := by
  simp [reshLakishTransform, hValid]

/--
**Theorem (`resh_lakish_ahavah`, Yoma 86b):**
Valid *teshuvah* out of love transforms intentional transgressions (`zadon`)
into positive merits (`zechut`).
-/
theorem resh_lakish_ahavah (dom : SinDomain) (t : TeshuvahState)
    (hValid : teshuvahValid dom t = true) :
    reshLakishTransform dom t .meAhavah .zadon = .zechut := by
  simp [reshLakishTransform, hValid]

/--
**Theorem (`resh_lakish_strict_elevation`, Yoma 86b; Rambam Teshuvah 7:6):**
On an intentional transgression (`zadon`), valid *teshuvah me-yirah* strictly improves
the moral score, and *teshuvah me-ahavah* strictly surpasses *me-yirah* and flips the
entry from negative to strictly positive!
-/
theorem resh_lakish_strict_elevation (dom : SinDomain) (t : TeshuvahState)
    (hValid : teshuvahValid dom t = true) :
    MoralStatus.zadon.score < (reshLakishTransform dom t .meYirah .zadon).score ∧
    (reshLakishTransform dom t .meYirah .zadon).score <
      (reshLakishTransform dom t .meAhavah .zadon).score ∧
    0 < (reshLakishTransform dom t .meAhavah .zadon).score := by
  rw [resh_lakish_yirah dom t hValid, resh_lakish_ahavah dom t hValid]
  decide


/-! ### 4.4 Community, *Minyan* (≥ 10), Having a Rabbi & Immersive Study (pp. 180–185) -/

/-- Minimum halakhic quorum for communal prayer (*Minyan*) derived from *Num* 14:27
    (*Berakhot* 6a; *Megillah* 23b; Book p. 181). -/
def minyanQuorum : Nat := 10

/-- Whether a gathering of `n` obligated participants constitutes a *minyan*. -/
def hasMinyan (n : Nat) : Bool :=
  n ≥ minyanQuorum

/-- **Theorem (`minyan_threshold_exact`, Berakhot 6a; Megillah 23b):**
    `9` does not form a *minyan*; `10` is the exact minimal quorum. -/
theorem minyan_threshold_exact :
    hasMinyan 9 = false ∧ hasMinyan 10 = true := by
  decide

/-- **Theorem (`minyan_monotone`):** Adding participants preserves a valid *minyan*. -/
theorem minyan_monotone {n m : Nat} (hLe : n ≤ m) (hM : hasMinyan n = true) :
    hasMinyan m = true := by
  unfold hasMinyan minyanQuorum at hM ⊢
  simp at hM ⊢
  omega

/-- Communal anchoring profile reflecting Book pp. 180–182:
    - *Avot* 2:4 (*"Al tifrosh min hatzibur"* — do not separate from the community)
    - *Avot* 1:6 (*"Aseh lecha rav"* — acquire for yourself a personal Rabbi)
    - *Berakhot* 6a (praying with a *minyan* of ≥ 10)
    - Active communal participation, not mere geographic proximity (Book pp. 181–182). -/
structure CommunalAnchor where
  communitySize       : Nat
  activeParticipation : Bool
  hasPersonalRabbi    : Bool
  deriving DecidableEq, Repr

/-- Complete communal support structure required for sustained Torah observance and
    protection against isolation/doubt. -/
def CommunalAnchor.isAnchored (c : CommunalAnchor) : Bool :=
  hasMinyan c.communitySize && c.activeParticipation && c.hasPersonalRabbi

/--
**Theorem (`isolation_fails_communal_anchoring`, Avot 2:4; Book p. 180):**
An isolated individual (`communitySize ≤ 1`) cannot form a *minyan* and lacks full
communal anchoring.
-/
theorem isolation_fails_communal_anchoring (c : CommunalAnchor) (hIso : c.communitySize ≤ 1) :
    hasMinyan c.communitySize = false ∧ c.isAnchored = false := by
  have hNoMinyan : hasMinyan c.communitySize = false := by
    unfold hasMinyan minyanQuorum
    simp
    omega
  exact ⟨hNoMinyan, by simp [CommunalAnchor.isAnchored, hNoMinyan]⟩

/--
**Theorem (`passive_proximity_insufficient`, Book pp. 181–182):**
Even living inside a large Jewish community (`communitySize ≥ 10`), lacking active
participation (`activeParticipation = false`) still breaks communal anchoring.
-/
theorem passive_proximity_insufficient (c : CommunalAnchor)
    (hPassive : c.activeParticipation = false) :
    c.isAnchored = false := by
  simp [CommunalAnchor.isAnchored, hPassive]

/--
**Theorem (`rabbi_required_to_escape_doubt`, Avot 1:6; Book p. 181):**
Without a personal Rabbi connected to the *Mesorah* (`hasPersonalRabbi = false`),
full communal anchoring (*"Aseh lecha rav v'histalek min hasafek"*) is incomplete.
-/
theorem rabbi_required_to_escape_doubt (c : CommunalAnchor)
    (hNoRav : c.hasPersonalRabbi = false) :
    c.isAnchored = false := by
  simp [CommunalAnchor.isAnchored, hNoRav]

/-- The "Boiling Pot" analogy for Yeshiva/Seminary immersive study (Book p. 182):
    - Alternating on/off the burner (`heatGain ≤ coolLoss`) caps temperature at a low ceiling
      and never reaches boiling (`boilPoint`).
    - Sustained immersive heating (`coolLoss = 0`, `heatGain > 0`) strictly reaches `boilPoint`. -/
def interruptedPotTemp (initTemp heatGain coolLoss : Nat) : Nat → Nat
  | 0     => initTemp
  | n + 1 => (interruptedPotTemp initTemp heatGain coolLoss n + heatGain) - coolLoss

def immersivePotTemp (initTemp heatGain : Nat) : Nat → Nat
  | 0     => initTemp
  | n + 1 => immersivePotTemp initTemp heatGain n + heatGain

/--
**Theorem (`interrupted_pot_never_boils`, Book p. 182):**
When off-stove cooling equals or exceeds on-stove heating (`heatGain ≤ coolLoss`),
the pot stays capped at `initTemp` across *every* number of cycles and never reaches
any `boilPoint > initTemp`.
-/
theorem interrupted_pot_never_boils (initTemp heatGain coolLoss boilPoint : Nat)
    (hCool : heatGain ≤ coolLoss) (hBoil : boilPoint > initTemp) (n : Nat) :
    interruptedPotTemp initTemp heatGain coolLoss n < boilPoint := by
  have hLe : interruptedPotTemp initTemp heatGain coolLoss n ≤ initTemp := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      unfold interruptedPotTemp
      omega
  omega

/--
**Theorem (`immersive_study_reaches_boil`, Book pp. 182–183):**
Under distraction-free immersive study (`heatGain > 0`, zero cooling), the pot is
guaranteed to reach or surpass any target `boilPoint` in finitely many cycles.
-/
theorem immersive_study_reaches_boil (initTemp heatGain boilPoint : Nat)
    (hHeat : heatGain > 0) :
    ∃ n : Nat, immersivePotTemp initTemp heatGain n ≥ boilPoint := by
  have hClosed : ∀ k, immersivePotTemp initTemp heatGain k = initTemp + k * heatGain := by
    intro k
    induction k with
    | zero => simp [immersivePotTemp]
    | succ m ih =>
      simp [immersivePotTemp, ih, Nat.succ_mul, Nat.add_assoc]
  refine ⟨boilPoint, ?_⟩
  rw [hClosed]
  have hMul : boilPoint * 1 ≤ boilPoint * heatGain := Nat.mul_le_mul_left boilPoint hHeat
  omega


/-! ============================================================================
    SECTION 5: CROSS-REFERENCED CATALOG (Book pp. 142–185)
    ============================================================================ -/

/-- Structured catalog linking every formalized claim in Part 2B to *The Indisputable Truth*,
    the Written Torah, Talmud, Midrash, and Rambam. -/
def catalog : List Entry :=
  [ { id        := "P2B-01"
    , title     := "Two-Horizon Fairness Theorem & This-World Purification"
    , bookPages := "147–149, 152–153"
    , tier      := .deductive
    , summary   := "Apparent local injustice (righteous < wicked in Olam HaZeh) is strictly compatible with global justice across Olam HaZeh + Olam HaBa; earthly purification strictly outperforms deferred next-world debt, and hardship amplifies reward."
    , sources   :=
        [ ⟨.book, "pp. 147–149, 152–153", "95%/5% accounting, 'Cash to the Face', and 'According to the Pain is the Gain'."⟩
        , ⟨.torah, "Deuteronomy 7:10; Deuteronomy 8:16; Psalms 92:8; Psalms 94:12–13", "Paying enemies in this life; disciplining to spare from judgment; testing to benefit in the end."⟩
        , ⟨.talmud, "Berakhot 7a; Kiddushin 39b; Avot 4:16; Avot 5:23", "Moses' question; 'Schar mitzvah b'hai alma leika'; vestibule vs. banquet hall; 'L'fum tza'ara agra'."⟩
        , ⟨.commentary, "Rashi on Psalms 94:12–13; Ramban, Introduction to Job", "Earthly suffering spares from Gehinnom; relative intensity of eternal realm."⟩
        ]
    }
  , { id        := "P2B-02"
    , title     := "Free-Will Constraint on Moral Evil & Delayed Enforcement"
    , bookPages := "153–154"
    , tier      := .deductive
    , summary   := "Guaranteeing zero chosen harm eliminates genuine moral choice; instant overwhelming punishment collapses moral agency into coercion, whereas delayed consequence preserves free choice."
    , sources   :=
        [ ⟨.book, "pp. 153–154", "#8 Free Choice: why reward and punishment are not executed instantaneously."⟩
        , ⟨.torah, "Deuteronomy 30:19; Ecclesiastes 8:11–13", "Setting life and death before humanity; delayed execution of sentence."⟩
        , ⟨.talmud, "Berakhot 33b", "'Hakol b'yedei Shamayim chutz mi'yirat Shamayim' — everything is in Heaven's hands except awe of Heaven."⟩
        ]
    }
  , { id        := "P2B-03"
    , title     := "Partial-Information Perspective & Wake-Up Introspection"
    , bookPages := "143–145, 149–152"
    , tier      := .ethical
    , summary   := "A finite time-slice can invert the sign of a providential event in either direction (locally negative yet globally positive, or vice versa); early Cheshbon HaNefesh halts escalating wake-up calls."
    , sources   :=
        [ ⟨.book, "pp. 143–145, 149–152", "Two-hour movie analogy, car dent, elevator delay, lottery counterexample, wake-up call escalation."⟩
        , ⟨.torah, "Ecclesiastes 7:14; Lamentations 3:38–40; Deuteronomy 8:5; Micah 7:8", "Reflection in misfortune; examining one's ways; paternal discipline; rising from darkness."⟩
        , ⟨.talmud, "Berakhot 60b; Chullin 7b; Berakhot 5a; Sotah 49b", "'Kol d'avid Rachmana l'tav avid'; everything is from Heaven; examining deeds upon affliction."⟩
        , ⟨.midrash, "Midrash Tehillim on Micah 7:8", "'Had I not fallen, I would never have risen; had I not sat in darkness, I would not have seen light.'"⟩
        ]
    }
  , { id        := "P2B-04"
    , title     := "Generational Continuity Recursion & Educational Retention"
    , bookPages := "154–162"
    , tier      := .empirical
    , summary   := "Exact integer-scaled generational recursion proves surviving identity is strictly monotone in retention rate; low retention (15%–21%) decays below 1% in 3–4 generations while strong Jewish education (98%) retains >92%."
    , sources   :=
        [ ⟨.book, "pp. 154–162", "Jewish mission, Gordon–Horowitz / Pew intermarriage rates, Jewish education, skyscraper foundation."⟩
        , ⟨.torah, "Exodus 19:6; Deuteronomy 6:7; Deuteronomy 7:3–4; Deuteronomy 11:19; Leviticus 20:26", "Kingdom of priests; diligent teaching to children; covenantal continuity."⟩
        , ⟨.talmud, "Kiddushin 29a; Sotah 2a; Avot 2:14", "Parental obligation to teach Torah; soulmate decree; 'know what to answer a heretic'."⟩
        ]
    }
  , { id        := "P2B-05"
    , title     := "Rambam's 13 Fundamental Principles of Jewish Faith"
    , bookPages := "162–165"
    , tier      := .halakhic
    , summary   := "Complete 13-principle inductive formalization partitioned into God's Nature (5), Prophecy & Torah (4), and Providence & Eschatology (4), each linked to its scriptural/Talmudic anchor."
    , sources   :=
        [ ⟨.book, "pp. 162–165", "The 13 Fundamental Principles of Jewish Faith organized in 3 clusters."⟩
        , ⟨.torah, "Genesis 1:1; Exodus 20:2–3; Deuteronomy 4:15, 6:4, 13:1, 34:10; Psalms 33:15; Daniel 12:2", "Scriptural foundations for creation, unity, incorporeality, prophecy, immutability, omniscience, resurrection."⟩
        , ⟨.talmud, "Mishnah Sanhedrin 10:1; Sanhedrin 90a, 97b–99a; Berakhot 31b", "Perek Chelek: Torah from Heaven, Messianic era, and resurrection."⟩
        , ⟨.commentary, "Rambam, Commentary on Mishnah Sanhedrin Ch. 10 (Introduction)", "Canonical formulation of the 13 Ikarei HaEmunah."⟩
        ]
    }
  , { id        := "P2B-06"
    , title     := "Action + Kavanah Machloket & Elevated Fulfillment"
    , bookPages := "165–170"
    , tier      := .halakhic
    , summary   := "Formalizes the classical machloket between Mitzvot Tzrichot Kavanah and Ein Tzrichot Kavanah, proving conscious intent fulfills both opinions and strictly elevates spiritual merit under every ruling."
    , sources   :=
        [ ⟨.book, "pp. 165–170", "Kavanah ('Ka'asher Tzivah Hashem'), knowing practical halacha, and daily mussar."⟩
        , ⟨.talmud, "Rosh Hashanah 28a–28b; Berakhot 13a; Avot 1:17; Avot 2:5; Megillah 28b; Kiddushin 30b", "Kavanah machloket; action as primary; daily halacha study; Torah as antidote to Yetzer Hara."⟩
        , ⟨.commentary, "Shulchan Aruch OC 60:4; Mishnah Berurah 60:10, 155:3; Chofetz Chaim, Ahavat Chessed 23:3; Ramchal, Mesillat Yesharim", "Halakhic requirement of kavanah, practical halacha priority, and character refinement (middot)."⟩
        ]
    }
  , { id        := "P2B-07"
    , title     := "Not All-or-Nothing Monotonicity & The Spiritual Ladder"
    , bookPages := "171–175, 178–179"
    , tier      := .ethical
    , summary   := "Proves every positive mitzvah strictly increases cumulative merit (refuting perfectionist all-or-nothing paralysis) and formalizes ladder growth relative to starting point plus non-stagnation dynamics."
    , sources   :=
        [ ⟨.book, "pp. 171–175, 178–179", "'Judaism is Not All or Nothing', 'Every Mitzvah is Golden', 'The Spiritual Ladder'."⟩
        , ⟨.talmud, "Avot 2:1; Avot 2:4; Kiddushin 40b; Sanhedrin 74a", "Care with every mitzvah; do not judge until in another's place; every deed weighs on the scale; 'whose blood is redder'."⟩
        , ⟨.commentary, "Rabbeinu Yonah on Avot 2:4; Or HaChaim", "Epistemic humility in judging others; continuous upward or downward spiritual motion."⟩
        ]
    }
  , { id        := "P2B-08"
    , title     := "Teshuvah 4-Step State Machine & Resh Lakish's Theorem"
    , bookPages := "176–180"
    , tier      := .halakhic
    , summary   := "Models Rambam's 4 required steps (cessation, regret, confession, future commitment), Yoma 85b's interpersonal forgiveness prerequisite and 'echta v'ashuv' blocker, and Resh Lakish's Yoma 86b elevation (Yirah: Zadon→Shogeg; Ahavah: Zadon→Zechut)."
    , sources   :=
        [ ⟨.book, "pp. 176–180", "Power of Teshuvah, Golden Calf precedent, Yoma 85b warning, 4 steps and interpersonal forgiveness."⟩
        , ⟨.torah, "Exodus 34:6–7; Isaiah 55:7; Malachi 3:7; Deuteronomy 32:4", "Divine mercy accepting sincere return; turning back to Hashem."⟩
        , ⟨.talmud, "Mishnah Yoma 8:9; Yoma 85b; Yoma 86b; Bava Kamma 50a", "Interpersonal forgiveness prerequisite; 'echta v'ashuv' blocker; Resh Lakish on Yirah vs. Ahavah."⟩
        , ⟨.commentary, "Rambam, Hilchot Teshuvah 2:2, 7:6; Rashi on Exodus 34:6–7", "Four components of complete teshuvah; transformation of the penitent into beloved of God."⟩
        ]
    }
  , { id        := "P2B-09"
    , title     := "Community, Minyan (≥ 10), Personal Rabbi & Immersive Study"
    , bookPages := "180–185"
    , tier      := .halakhic
    , summary   := "Formalizes the minyan threshold (≥ 10), proves isolation and passive proximity fail full communal anchoring, requires a personal Rabbi ('Aseh Lecha Rav'), and models the 'Boiling Pot' continuity theorem for Yeshiva/Seminary study."
    , sources   :=
        [ ⟨.book, "pp. 180–185", "Orthodox community, personal Rabbi, minyan prayer, Yeshiva boiling-pot analogy, conclusion."⟩
        , ⟨.torah, "Numbers 14:27; Isaiah 34:16", "Scriptural derivation of edah = 10 for a minyan; 'Search and read the Book of Hashem'."⟩
        , ⟨.talmud, "Avot 1:6; Avot 2:4; Avot 2:15; Berakhot 6a; Megillah 23b", "'Aseh lecha rav'; 'Al tifrosh min hatzibur'; 'The day is short, the task is great'; minyan quorum = 10."⟩
        ]
    }
  ]

/-- **Verification Theorem (`catalog_ok`):** Every catalog entry in Part 2B is properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Part2.TheodicyAndPractice
