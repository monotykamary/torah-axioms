import TorahAxioms.Kernel

/-!
# Babylonian Talmud, *Yoma* 85b–87a & Rambam, *Hilchot Teshuvah* Chapters 1–2
## The Complete Talmudic Architecture of Atonement, Interpersonal Repair, and *Teshuvah* (Return)

A line-by-line formalization of one of the most psychologically profound and
morally rigorous *sugyot* in the Babylonian Talmud (*Yoma* 85b–87a; *Mishnah
Yoma* 8:9; *Tosefta Kippurim* 4:6–8) alongside Maimonides' codification in
*Mishneh Torah, Hilchot Teshuvah* Chapters 1–2.

### Architectural Overview
- **Part A — Rabbi Yishmael's 4-Tier Atonement Lattice (*Yoma* 86a; *Tosefta
  Kippurim* 4:6–8; *Rambam, Teshuvah* 1:3–4):**
  Four strictly ordered severity tiers (*Aseh*, *Lo Ta'aseh*, *Karet*/Capital,
  *Chillul Hashem*), the universal necessity of *Teshuvah*, suspension
  (*Toleh*) vs. completion (*Mechaper*/*Memarek*), strict monotonicity across
  tiers and remedies, and the classical *machloket* between the Sages and
  Rabbi Yehuda HaNasi (*Yoma* 85b).
- **Part B — Interpersonal Precondition & The 3-Attempt Appeasement Protocol
  (*Mishnah Yoma* 8:9 / *Yoma* 85b, 87a; *Rambam, Teshuvah* 2:9–11):**
  Why Yom Kippur is blocked for *bein adam lechaveiro* until restitution AND
  appeasement are fulfilled, Rabbi Yosei bar Chanina's 3-attempt witness
  protocol (*Genesis* 50:17; Rav Chisda's rows of 3 from *Job* 33:27), the
  moral burden shift (*achzariyut*) onto a cruel refuser, the *Rabbo*
  (teacher) exception, and the 10-person (*minyan*) grave protocol.
- **Part C — Resh Lakish's Contradiction & Talmudic *Okimta* (*Yoma* 86b):**
  Formal proof that Resh Lakish's two dictums (*Zadon* → *Zechut* vs. *Zadon*
  → *Shogeg*) are strictly inconsistent if unqualified, and clean *Okimta*
  resolution via `Motivation` (`meAhavah` vs. `meYirah`), plus Rav Nachman's
  parallel *Okimta* on private vs. public confession (*Yoma* 86b; *Rambam* 2:5).
- **Part D — Rambam's *Teshuvah Gemurah* (*Hilchot Teshuvah* 2:1–3; *Yoma* 86b):**
  The 5-condition behavioral test (Rav Yehuda's identical-trial standard)
  paired with the 4 practical/liturgical steps (*Azivat haChet*, *Charatah*,
  *Vidui*, *Kabbalah l'Atid*), *Tovel v'Sheretz b'Yado* (confession without
  abandonment), and the humane validity of late-life repentance.
- **Part E — *Echta V'Ashuv* Anti-Exploit Guard (*Mishnah Yoma* 8:9 / 85b, 87a):**
  Anti-gaming guard blocking premeditated exploitation of forgiveness or Yom
  Kippur, plus Rav Huna's habituation principle (*na'aseit lo k'heter*)
  explaining why the Mishnah repeats *"I will sin and repent"* twice.
-/

namespace TorahAxioms.Sugyot.Yoma85b86b

open TorahAxioms

/-! ## Part A: Rabbi Yishmael's 4-Tier Atonement Lattice (*Yoma* 86a; *Tosefta Kippurim* 4:6–8) -/

/--
The four severity tiers in Rabbi Yishmael's atonement taxonomy (*Yoma* 86a;
*Tosefta Kippurim* 4:6–8; *Rambam, Hilchot Teshuvah* 1:4):
1. `positiveOmission`  — Violation of a positive commandment (*Mitzvat Aseh*)
   not carrying *karet*.
2. `negativeViolation` — Violation of a negative prohibition (*Mitzvat Lo
   Ta'aseh*) not carrying *karet* or court execution.
3. `karetOrCapital`    — Transgressions punishable by spiritual excision
   (*karet*) or execution by an earthly court (*Mitot Beit Din*).
4. `chillulHashem`     — Desecration of God's Name (*Chillul Hashem*), whose
   public moral damage carries the highest repair cost (*Yoma* 86a).
-/
inductive SinSeverity where
  | positiveOmission
  | negativeViolation
  | karetOrCapital
  | chillulHashem
  deriving DecidableEq, Repr

/-- Ordinal rank of `SinSeverity` from lightest (0) to heaviest (3). -/
def SinSeverity.rank : SinSeverity → Nat
  | .positiveOmission  => 0
  | .negativeViolation => 1
  | .karetOrCapital    => 2
  | .chillulHashem     => 3

/--
Stages of atonement progress in *Yoma* 86a and *Rambam, Teshuvah* 1:4:
- `unrepented`: Atonement process has not reached suspension or forgiveness.
- `suspended` (*Toleh*): Punishment is held in abeyance pending completion.
- `atoned` (*Mechaper* / *Memarek*): Complete cleansing and forgiveness achieved.
-/
inductive AtonementProgress where
  | unrepented
  | suspended
  | atoned
  deriving DecidableEq, Repr

/-- Ordinal rank of `AtonementProgress`: `unrepented (0) < suspended (1) < atoned (2)`. -/
def AtonementProgress.rank : AtonementProgress → Nat
  | .unrepented => 0
  | .suspended  => 1
  | .atoned     => 2

/--
The four cumulative atonement remedies in Rabbi Yishmael's baraita (*Yoma* 86a;
*Tosefta Kippurim* 4:6–8):
- `teshuvah`  — Sincere repentance (indispensable across every tier: *R. Elazar
  ben Azarya*, *Yoma* 86a: *"ve-teshuvah im kol echad ve-echad"*).
- `yomKippur` — The Day of Atonement (*Leviticus* 16:30).
- `yissurin`  — Refining afflictions / suffering (*Psalms* 89:33).
- `death`     — Day of death (*Isaiah* 22:14).
-/
structure Remedies where
  teshuvah  : Bool
  yomKippur : Bool
  yissurin  : Bool
  death     : Bool
  deriving DecidableEq, Repr

/-- Component-wise partial order on `Remedies` (`r₁` is contained in `r₂`). -/
def Remedies.le (r₁ r₂ : Remedies) : Prop :=
  (r₁.teshuvah = true → r₂.teshuvah = true) ∧
  (r₁.yomKippur = true → r₂.yomKippur = true) ∧
  (r₁.yissurin = true → r₂.yissurin = true) ∧
  (r₁.death = true → r₂.death = true)

/-- Number of active remedies present in a `Remedies` bundle (0..4). -/
def Remedies.count (r : Remedies) : Nat :=
  (if r.teshuvah then 1 else 0) +
  (if r.yomKippur then 1 else 0) +
  (if r.yissurin then 1 else 0) +
  (if r.death then 1 else 0)

/--
Exact evaluation of Rabbi Yishmael's 4-tier atonement lattice (*Yoma* 86a;
*Tosefta Kippurim* 4:6–8; *Rambam, Hilchot Teshuvah* 1:3–4):
- Without `teshuvah`, no tier advances beyond `unrepented`.
- **Tier 1 (`positiveOmission`):** `teshuvah` alone immediately yields `atoned`
  (*"ein zaz mi-mekomo ad she-mochalin lo"*, *Jeremiah* 3:22).
- **Tier 2 (`negativeViolation`):** `teshuvah` yields `suspended`; `teshuvah` +
  `yomKippur` yields `atoned` (*Leviticus* 16:30).
- **Tier 3 (`karetOrCapital`):** `teshuvah` + `yomKippur` yield `suspended`;
  adding `yissurin` yields `atoned` (*Psalms* 89:33).
- **Tier 4 (`chillulHashem`):** Neither `teshuvah` alone nor `teshuvah` +
  `yomKippur` suffices even to suspend; `teshuvah` + `yomKippur` + `yissurin`
  together yield `suspended`, and adding `death` yields `atoned` (*Isaiah* 22:14).
-/
def evaluateAtonement (s : SinSeverity) (r : Remedies) : AtonementProgress :=
  if !r.teshuvah then .unrepented
  else match s with
    | .positiveOmission => .atoned
    | .negativeViolation =>
        if r.yomKippur then .atoned else .suspended
    | .karetOrCapital =>
        if r.yomKippur && r.yissurin then .atoned
        else if r.yomKippur then .suspended
        else .unrepented
    | .chillulHashem =>
        if r.yomKippur && r.yissurin && r.death then .atoned
        else if r.yomKippur && r.yissurin then .suspended
        else .unrepented

/-- Minimum number of distinct remedies required to achieve `.atoned` at each tier. -/
def minRemediesForAtonement : SinSeverity → Nat
  | .positiveOmission  => 1
  | .negativeViolation => 2
  | .karetOrCapital    => 3
  | .chillulHashem     => 4

/--
**Theorem (`teshuvah_necessary_for_every_tier` — *Yoma* 86a; *Rambam, Teshuvah* 1:3):**
Without *Teshuvah* (`r.teshuvah = false`), NONE of the four severity tiers
achieves full atonement (or even suspension), even if Yom Kippur, suffering,
and death all occur. As Rabbi Elazar ben Azarya replied to Rabbi Matya ben
Charash in Rome (*Yoma* 86a): *"And repentance is with each and every one."*
-/
theorem teshuvah_necessary_for_every_tier (s : SinSeverity) (r : Remedies)
    (hNoTeshuvah : r.teshuvah = false) :
    evaluateAtonement s r = .unrepented ∧ evaluateAtonement s r ≠ .atoned := by
  simp [evaluateAtonement, hNoTeshuvah]

/--
**Theorem (`positive_omission_immediate_atonement` — *Yoma* 86a; *Jeremiah* 3:22):**
For a positive-commandment omission (*Aseh*), *Teshuvah* alone immediately
yields `.atoned` (*"He does not move from his place until forgiven"*), without
requiring Yom Kippur, suffering, or death.
-/
theorem positive_omission_immediate_atonement (r : Remedies)
    (hTeshuvah : r.teshuvah = true) :
    evaluateAtonement .positiveOmission r = .atoned := by
  simp [evaluateAtonement, hTeshuvah]

/--
Concrete witness: for `positiveOmission`, bare repentance with all other
remedies `false` immediately reaches `.atoned`.
-/
theorem positive_omission_bare_teshuvah :
    evaluateAtonement .positiveOmission ⟨true, false, false, false⟩ = .atoned := by
  rfl

/--
**Theorem (`negative_violation_suspended_until_yom_kippur` — *Yoma* 86a; *Leviticus* 16:30):**
For a negative prohibition (*Lo Ta'aseh*):
1. *Teshuvah* without Yom Kippur suspends judgment (`.suspended`), and
2. *Teshuvah* accompanied by Yom Kippur achieves full atonement (`.atoned`).
-/
theorem negative_violation_suspended_until_yom_kippur (r : Remedies)
    (hTeshuvah : r.teshuvah = true) :
    (r.yomKippur = false → evaluateAtonement .negativeViolation r = .suspended) ∧
    (r.yomKippur = true  → evaluateAtonement .negativeViolation r = .atoned) := by
  constructor
  · intro hNoYK; simp [evaluateAtonement, hTeshuvah, hNoYK]
  · intro hYK;   simp [evaluateAtonement, hTeshuvah, hYK]

/--
**Theorem (`karet_requires_teshuvah_yk_and_yissurin` — *Yoma* 86a; *Psalms* 89:33):**
For *karet* or capital transgressions:
1. Full atonement (`.atoned`) holds if and only if `teshuvah`, `yomKippur`, and
   `yissurin` are all present;
2. `teshuvah` + `yomKippur` without `yissurin` yields `.suspended`.
-/
theorem karet_requires_teshuvah_yk_and_yissurin (r : Remedies) :
    (evaluateAtonement .karetOrCapital r = .atoned ↔
      r.teshuvah = true ∧ r.yomKippur = true ∧ r.yissurin = true) ∧
    (r.teshuvah = true → r.yomKippur = true → r.yissurin = false →
      evaluateAtonement .karetOrCapital r = .suspended) := by
  constructor
  · cases r with
    | mk t yk yis d =>
      cases t <;> cases yk <;> cases yis <;> simp [evaluateAtonement]
  · intro hT hYK hNoYis
    simp [evaluateAtonement, hT, hYK, hNoYis]

/--
**Theorem (`chillul_hashem_requires_all_four_remedies` — *Yoma* 86a; *Isaiah* 22:14):**
For *Chillul Hashem* (desecration of God's Name):
1. Full atonement requires all four remedies (`teshuvah`, `yomKippur`,
   `yissurin`, and `death`);
2. The first three together (`teshuvah`, `yomKippur`, `yissurin` without `death`)
   yield `.suspended`, never `.atoned`.
-/
theorem chillul_hashem_requires_all_four_remedies (r : Remedies) :
    (evaluateAtonement .chillulHashem r = .atoned ↔
      r.teshuvah = true ∧ r.yomKippur = true ∧ r.yissurin = true ∧ r.death = true) ∧
    (r.teshuvah = true → r.yomKippur = true → r.yissurin = true → r.death = false →
      evaluateAtonement .chillulHashem r = .suspended) := by
  constructor
  · cases r with
    | mk t yk yis d =>
      cases t <;> cases yk <;> cases yis <;> cases d <;> simp [evaluateAtonement]
  · intro hT hYK hYis hNoD
    simp [evaluateAtonement, hT, hYK, hYis, hNoD]

/--
**Theorem (`atonement_requires_min_remedy_count`):**
Whenever a `Remedies` bundle achieves `.atoned` for severity `s`, it contains
at least `minRemediesForAtonement s` active remedies.
-/
theorem atonement_requires_min_remedy_count (s : SinSeverity) (r : Remedies)
    (h : evaluateAtonement s r = .atoned) :
    minRemediesForAtonement s ≤ r.count := by
  cases r with
  | mk t yk yis d =>
    cases s <;> cases t <;> cases yk <;> cases yis <;> cases d <;>
      simp_all [evaluateAtonement, minRemediesForAtonement, Remedies.count]

/--
**Theorem (`chillul_hashem_highest_repair_cost` — Strict 4-Tier Monotonicity):**
1. The minimum remedy cost is strictly increasing across all four tiers:
   `positiveOmission (1) < negativeViolation (2) < karetOrCapital (3) < chillulHashem (4)`.
2. For any `s₁, s₂ : SinSeverity` with `s₁.rank ≤ s₂.rank` and any remedies `r`,
   progress is contravariant in severity: `(evaluateAtonement s₂ r).rank ≤ (evaluateAtonement s₁ r).rank`.
3. For every non-*Chillul Hashem* tier `s ≠ .chillulHashem`, atonement is
   achievable during life (`death = false`), whereas `chillulHashem` NEVER
   achieves `.atoned` with `death = false`.
-/
theorem chillul_hashem_highest_repair_cost :
    (minRemediesForAtonement .positiveOmission < minRemediesForAtonement .negativeViolation ∧
     minRemediesForAtonement .negativeViolation < minRemediesForAtonement .karetOrCapital ∧
     minRemediesForAtonement .karetOrCapital < minRemediesForAtonement .chillulHashem) ∧
    (∀ s₁ s₂ : SinSeverity, ∀ r : Remedies,
      s₁.rank ≤ s₂.rank → (evaluateAtonement s₂ r).rank ≤ (evaluateAtonement s₁ r).rank) ∧
    (∀ s : SinSeverity, s ≠ .chillulHashem →
      ∃ r : Remedies, r.death = false ∧ evaluateAtonement s r = .atoned) ∧
    (∀ r : Remedies, r.death = false → evaluateAtonement .chillulHashem r ≠ .atoned) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · intro s₁ s₂ r hle
    cases r with
    | mk t yk yis d =>
      cases s₁ <;> cases s₂ <;> cases t <;> cases yk <;> cases yis <;> cases d <;>
        simp_all [SinSeverity.rank, evaluateAtonement, AtonementProgress.rank]
  · intro s hne
    cases s with
    | positiveOmission  => exact ⟨⟨true, false, false, false⟩, rfl, rfl⟩
    | negativeViolation => exact ⟨⟨true, true,  false, false⟩, rfl, rfl⟩
    | karetOrCapital    => exact ⟨⟨true, true,  true,  false⟩, rfl, rfl⟩
    | chillulHashem     => exact absurd rfl hne
  · intro r hNoD
    cases r with
    | mk t yk yis d =>
      cases t <;> cases yk <;> cases yis <;> cases d <;> simp_all [evaluateAtonement]

/--
**Theorem (`remedies_monotonic`):**
Adding more remedies never decreases atonement progress at any tier.
-/
theorem remedies_monotonic (s : SinSeverity) (r₁ r₂ : Remedies) (hle : r₁.le r₂) :
    (evaluateAtonement s r₁).rank ≤ (evaluateAtonement s r₂).rank := by
  rcases hle with ⟨hT, hYK, hYis, hD⟩
  cases r₁ with
  | mk t1 yk1 yis1 d1 =>
    cases r₂ with
    | mk t2 yk2 yis2 d2 =>
      cases s <;> cases t1 <;> cases t2 <;> cases yk1 <;> cases yk2 <;>
        cases yis1 <;> cases yis2 <;> cases d1 <;> cases d2 <;>
        simp_all [evaluateAtonement, AtonementProgress.rank]

/--
Classical Tannaitic *machloket* (*Yoma* 85b, 87a) held side by side:
whether Yom Kippur alone atones for routine transgressions without *Teshuvah*.
- **Sages / Mishnah Yoma 8:9 / Rambam (*Teshuvah* 1:3):** Yom Kippur atones
  ONLY with *Teshuvah*.
- **Rabbi Yehuda HaNasi (Rebbi, *Yoma* 85b):** Yom Kippur atones even without
  *Teshuvah* (except for casting off the yoke, falsifying Torah, violating
  circumcision, or premeditatedly relying on Yom Kippur to sin).
-/
def yomKippurWithoutTeshuvahMachloket : Machloket Bool :=
  { topic      := "Does Yom Kippur atone for standard transgressions without Teshuvah?"
  , authorityA := "Sages (Mishnah Yoma 8:9; Rambam, Hilchot Teshuvah 1:3)"
  , readingA   := false
  , authorityB := "Rabbi Yehuda HaNasi (Baraita, Yoma 85b)"
  , readingB   := true
  , source     := ⟨.talmud, "Yoma 85b, 87a", "Dispute on whether Yom Kippur atones independently of repentance; both agree premeditated reliance blocks atonement."⟩
  }

/-! ## Part B: Interpersonal Precondition & The 3-Attempt Appeasement Protocol (*Yoma* 85b, 87a; *Rambam, Teshuvah* 2:9–11) -/

/--
The two fundamental domains of moral accountability in *Mishnah Yoma* 8:9
(*Yoma* 85b, derived by Rabbi Elazar ben Azarya from *Leviticus* 16:30):
- `beinAdamLaMakom`: Transgressions between a person and God.
- `beinAdamLaChaveiro`: Transgressions between a person and a fellow human being.
-/
inductive OffenseDomain where
  | beinAdamLaMakom
  | beinAdamLaChaveiro
  deriving DecidableEq, Repr

/--
Structured state of interpersonal repair (*Yoma* 87a; *Rambam, Hilchot Teshuvah* 2:9–11):
- `restitutionOwed`  — Whether material/financial harm was inflicted.
- `restitutionPaid`  — Whether owed compensation has been restored (*Proverbs* 6:3, R. Yitzchak).
- `victimForgave`    — Whether the wronged person voluntarily granted forgiveness.
- `sincereAttempts`  — Number of sincere appeasement approaches made (threshold ≥ 3,
                       R. Yosei bar Chanina from *Genesis* 50:17).
- `witnessesPresent` — Whether attempts were accompanied by witnesses / friends
                       (Rav Chisda's rows of 3 from *Job* 33:27; *Rambam* 2:9).
- `victimIsTeacher`  — *Rambam* 2:9 exception: if the injured party is one's Rabbi,
                       the 3-attempt cap does not apply; one must persist even 1,000 times.
- `victimDeceased`   — Whether the injured party died prior to reconciliation (*Yoma* 87a).
- `graveMinyanDone`  — Whether the offender brought 10 people (*minyan*) to the grave,
                       confessed explicitly, and returned owed funds to heirs/court (*Rambam* 2:11).
-/
structure InterpersonalRepair where
  restitutionOwed  : Bool
  restitutionPaid  : Bool
  victimForgave    : Bool
  sincereAttempts  : Nat
  witnessesPresent : Bool
  victimIsTeacher  : Bool := false
  victimDeceased   : Bool := false
  graveMinyanDone  : Bool := false
  deriving DecidableEq, Repr

/-- Financial/material restitution condition: either nothing was owed or full restitution was paid. -/
def InterpersonalRepair.restitutionSatisfied (ir : InterpersonalRepair) : Bool :=
  !ir.restitutionOwed || ir.restitutionPaid

/--
Appeasement condition (*Yoma* 87a; *Rambam, Teshuvah* 2:9–11):
- If the wronged party is deceased: requires the 10-person grave confession protocol.
- If living: requires EITHER explicit forgiveness from the victim, OR (for a
  non-teacher peer) at least 3 sincere appeasement attempts before witnesses.
-/
def InterpersonalRepair.appeasementSatisfied (ir : InterpersonalRepair) : Bool :=
  if ir.victimDeceased then
    ir.graveMinyanDone
  else
    ir.victimForgave || (!ir.victimIsTeacher && ir.witnessesPresent && decide (ir.sincereAttempts ≥ 3))

/-- Complete interpersonal repair requires BOTH restitution AND appeasement (*Rambam* 2:9). -/
def InterpersonalRepair.isComplete (ir : InterpersonalRepair) : Bool :=
  ir.restitutionSatisfied && ir.appeasementSatisfied

/-- Domain-aware atonement verdict: either `blocked` at the interpersonal gate or advancing on the 4-tier lattice. -/
inductive DomainAtonementStatus where
  | blocked
  | progress (p : AtonementProgress)
  deriving DecidableEq, Repr

/--
Evaluates atonement across both domains (*Mishnah Yoma* 8:9; *Yoma* 85b, 87a;
*Rambam, Teshuvah* 2:9):
- For `beinAdamLaMakom`, proceeds directly to Rabbi Yishmael's 4-tier lattice.
- For `beinAdamLaChaveiro`, remains strictly `blocked` until `ir.isComplete = true`.
-/
def evaluateWithDomain (d : OffenseDomain) (s : SinSeverity) (r : Remedies)
    (ir : InterpersonalRepair) : DomainAtonementStatus :=
  match d with
  | .beinAdamLaMakom => .progress (evaluateAtonement s r)
  | .beinAdamLaChaveiro =>
      if ir.isComplete then .progress (evaluateAtonement s r)
      else .blocked

/--
Where the moral fault rests during an interpersonal reconciliation process
(*Yoma* 87a; *Rambam, Hilchot Teshuvah* 2:9–10):
- `onOffender`: The offender has not yet completed restitution and required appeasement.
- `resolvedInPeace`: Mutual forgiveness was achieved (or the grave protocol completed).
- `shiftedToCruelRefuser`: The penitent paid all restitution and made ≥ 3 sincere
  appeasement attempts before witnesses, yet the wronged peer refused; *achzariyut*
  (cruelty) now renders the refuser the sinner and releases the penitent.
-/
inductive MoralBurden where
  | onOffender
  | resolvedInPeace
  | shiftedToCruelRefuser
  deriving DecidableEq, Repr

/-- Classifies who carries the moral burden in an interpersonal conflict. -/
def moralBurdenStatus (ir : InterpersonalRepair) : MoralBurden :=
  if !ir.restitutionSatisfied then .onOffender
  else if ir.victimDeceased then
    if ir.graveMinyanDone then .resolvedInPeace else .onOffender
  else if ir.victimForgave then .resolvedInPeace
  else if !ir.victimIsTeacher && ir.witnessesPresent && decide (ir.sincereAttempts ≥ 3) then
    .shiftedToCruelRefuser
  else .onOffender

/--
**Theorem (`yom_kippur_blocked_without_interpersonal_repair` — *Mishnah Yoma* 8:9 / *Yoma* 85b, 87a):**
For sins *bein adam lechaveiro*, even when `teshuvah = true` AND `yomKippur = true`
(indeed for ANY `Remedies` bundle and ANY severity tier), atonement status stays
strictly `.blocked` whenever restitution is unpaid OR (for a living peer) the
victim has neither forgiven nor received `≥ 3` sincere witnessed appeasement attempts.
-/
theorem yom_kippur_blocked_without_interpersonal_repair
    (s : SinSeverity) (r : Remedies) (ir : InterpersonalRepair)
    (_hTeshuvah : r.teshuvah = true)
    (_hYomKippur : r.yomKippur = true)
    (hLiving : ir.victimDeceased = false)
    (hUnrepaired :
      (ir.restitutionOwed = true ∧ ir.restitutionPaid = false) ∨
      (ir.victimForgave = false ∧ ¬ (ir.witnessesPresent = true ∧ ir.sincereAttempts ≥ 3))) :
    evaluateWithDomain .beinAdamLaChaveiro s r ir = .blocked := by
  have hIncomplete : ir.isComplete = false := by
    rcases hUnrepaired with ⟨hOwed, hUnpaid⟩ | ⟨hNoForgive, hNo3⟩
    · simp [InterpersonalRepair.isComplete, InterpersonalRepair.restitutionSatisfied, hOwed, hUnpaid]
    · cases hW : ir.witnessesPresent <;> cases hT : ir.victimIsTeacher
      · simp [InterpersonalRepair.isComplete, InterpersonalRepair.appeasementSatisfied,
              hLiving, hNoForgive, hW, hT]
      · simp [InterpersonalRepair.isComplete, InterpersonalRepair.appeasementSatisfied,
              hLiving, hNoForgive, hW, hT]
      · have hLt : ¬ (ir.sincereAttempts ≥ 3) := fun hge => hNo3 ⟨hW, hge⟩
        simp [InterpersonalRepair.isComplete, InterpersonalRepair.appeasementSatisfied,
              hLiving, hNoForgive, hW, hT, hLt]
      · simp [InterpersonalRepair.isComplete, InterpersonalRepair.appeasementSatisfied,
              hLiving, hNoForgive, hW, hT]
  simp [evaluateWithDomain, hIncomplete]

/--
**Theorem (`restitution_alone_insufficient_without_appeasement` — *Rambam, Teshuvah* 2:9):**
Even if the offender pays every cent owed (`restitutionPaid = true`), omitting
sincere appeasement (0 attempts, no forgiveness) leaves interpersonal atonement
strictly `.blocked`.
-/
theorem restitution_alone_insufficient_without_appeasement
    (s : SinSeverity) (r : Remedies) :
    evaluateWithDomain .beinAdamLaChaveiro s r
      { restitutionOwed := true, restitutionPaid := true, victimForgave := false,
        sincereAttempts := 0, witnessesPresent := false } = .blocked := by
  rfl

/--
**Theorem (`verbal_harm_still_requires_appeasement` — R. Yitzchak, *Yoma* 87a; *Proverbs* 6:1–3):**
Even when zero money is owed (`restitutionOwed = false`), verbal offense without
forgiveness or 3 witnessed attempts keeps Yom Kippur strictly `.blocked`.
-/
theorem verbal_harm_still_requires_appeasement
    (s : SinSeverity) (r : Remedies) :
    evaluateWithDomain .beinAdamLaChaveiro s r
      { restitutionOwed := false, restitutionPaid := false, victimForgave := false,
        sincereAttempts := 2, witnessesPresent := true } = .blocked := by
  rfl

/--
**Theorem (`cruel_refusal_shifts_moral_burden` — *Yoma* 87a; *Rambam, Teshuvah* 2:9–10):**
When a penitent pays all owed restitution and makes `≥ 3` sincere appeasement
attempts before witnesses to a living peer who still refuses forgiveness:
1. Moral fault (*achzariyut*) transfers to the refuser (`moralBurdenStatus ir = .shiftedToCruelRefuser`), AND
2. The penitent is released from the interpersonal block, allowing Divine
   atonement to proceed normally on Rabbi Yishmael's lattice.
-/
theorem cruel_refusal_shifts_moral_burden
    (s : SinSeverity) (r : Remedies) (ir : InterpersonalRepair)
    (hRest : ir.restitutionSatisfied = true)
    (hLiving : ir.victimDeceased = false)
    (hNotTeacher : ir.victimIsTeacher = false)
    (hRefused : ir.victimForgave = false)
    (hWitnesses : ir.witnessesPresent = true)
    (hThree : ir.sincereAttempts ≥ 3) :
    moralBurdenStatus ir = .shiftedToCruelRefuser ∧
    ir.isComplete = true ∧
    evaluateWithDomain .beinAdamLaChaveiro s r ir = .progress (evaluateAtonement s r) := by
  have hApp : ir.appeasementSatisfied = true := by
    simp [InterpersonalRepair.appeasementSatisfied, hLiving, hNotTeacher, hWitnesses, hThree]
  have hComp : ir.isComplete = true := by
    simp [InterpersonalRepair.isComplete, hRest, hApp]
  refine ⟨?_, hComp, ?_⟩
  · simp [moralBurdenStatus, hRest, hLiving, hRefused, hNotTeacher, hWitnesses, hThree]
  · simp [evaluateWithDomain, hComp]

/--
**Theorem (`rabbo_exception_never_shifts_burden` — *Rambam, Teshuvah* 2:9):**
If the injured party is one's Rabbi (`victimIsTeacher = true`), even 1,000
unforgiven witnessed attempts do not release the student or brand the teacher
a cruel refuser; the student continues seeking reconciliation.
-/
theorem rabbo_exception_never_shifts_burden
    (s : SinSeverity) (r : Remedies) (n : Nat) :
    let ir : InterpersonalRepair :=
      { restitutionOwed := false, restitutionPaid := false, victimForgave := false,
        sincereAttempts := n, witnessesPresent := true, victimIsTeacher := true }
    moralBurdenStatus ir = .onOffender ∧
    evaluateWithDomain .beinAdamLaChaveiro s r ir = .blocked := by
  simp [moralBurdenStatus, evaluateWithDomain, InterpersonalRepair.isComplete,
        InterpersonalRepair.restitutionSatisfied, InterpersonalRepair.appeasementSatisfied]

/--
**Theorem (`grave_protocol_unblocks_deceased_reconciliation` — R. Yosei bar Chanina, *Yoma* 87a; *Rambam* 2:11):**
If the injured party has passed away, paying restitution to heirs/court and
confessing before a *minyan* of 10 at the grave resolves the moral burden and
unblocks atonement; without the grave confession, it remains blocked.
-/
theorem grave_protocol_unblocks_deceased_reconciliation (s : SinSeverity) (r : Remedies) :
    let beforeGrave : InterpersonalRepair :=
      { restitutionOwed := true, restitutionPaid := true, victimForgave := false,
        sincereAttempts := 0, witnessesPresent := false, victimDeceased := true,
        graveMinyanDone := false }
    let afterGrave : InterpersonalRepair :=
      { beforeGrave with graveMinyanDone := true }
    evaluateWithDomain .beinAdamLaChaveiro s r beforeGrave = .blocked ∧
    moralBurdenStatus afterGrave = .resolvedInPeace ∧
    evaluateWithDomain .beinAdamLaChaveiro s r afterGrave = .progress (evaluateAtonement s r) := by
  simp [evaluateWithDomain, moralBurdenStatus, InterpersonalRepair.isComplete,
        InterpersonalRepair.restitutionSatisfied, InterpersonalRepair.appeasementSatisfied]

/-! ## Part C: Resh Lakish's Contradiction & Talmudic *Okimta* (*Yoma* 86b) -/

/--
Moral status of a past transgression before and after *Teshuvah* (*Yoma* 86b):
- `zadon`  — Intentional transgression (rank 0).
- `shogeg` — Unwitting / accidental error (rank 1).
- `zechut` — Positive merit (rank 2).
-/
inductive MoralRecord where
  | zadon
  | shogeg
  | zechut
  deriving DecidableEq, Repr

/-- Strictly ordered moral value: `zadon (0) < shogeg (1) < zechut (2)`. -/
def MoralRecord.rank : MoralRecord → Nat
  | .zadon  => 0
  | .shogeg => 1
  | .zechut => 2

/--
The inner motivation driving *Teshuvah* (*Yoma* 86a–86b):
- `meYirah`  — Repentance out of fear/awe of judgment (*Yirah*).
- `meAhavah` — Repentance out of love of God and moral transformation (*Ahavah*).
-/
inductive Motivation where
  | meYirah
  | meAhavah
  deriving DecidableEq, Repr

/--
**Theorem (`naive_resh_lakish_contradiction` — *Yoma* 86b):**
The Gemara's exact objection (*"Inani?! Ve-ha amar Reish Lakish..."*):
- Statement 1 (Resh Lakish, *Ezekiel* 33:19): Intentional sins become like merits (`.zechut`).
- Statement 2 (Resh Lakish, *Hosea* 14:2): Intentional sins become like unwitting errors (`.shogeg`).
If both statements are asserted unconditionally across the same motivation
domain (or for any single motivation `m`), the system is strictly inconsistent (`False`),
because `.zechut ≠ .shogeg`.
-/
theorem naive_resh_lakish_contradiction
    (f : Motivation → MoralRecord)
    (hStmt1 : ∀ m : Motivation, f m = .zechut)
    (hStmt2 : ∀ m : Motivation, f m = .shogeg) : False := by
  have h1 : f .meAhavah = .zechut := hStmt1 .meAhavah
  have h2 : f .meAhavah = .shogeg := hStmt2 .meAhavah
  have heq : MoralRecord.zechut = MoralRecord.shogeg := h1.symm.trans h2
  exact MoralRecord.noConfusion heq

/-- Pointwise form: no single motivation `m` can simultaneously map to `.zechut` and `.shogeg`. -/
theorem naive_resh_lakish_pointwise_contradiction
    (f : Motivation → MoralRecord) (m : Motivation)
    (h1 : f m = .zechut) (h2 : f m = .shogeg) : False :=
  MoralRecord.noConfusion (h1.symm.trans h2)

/--
The Gemara's canonical *Okimta* (*Yoma* 86b):
*"La kashya: kan me'ahavah, kan me'yirah!"*
- Repentance out of love (`meAhavah`) transforms intentional sins into merits (`zechut`).
- Repentance out of fear (`meYirah`) transforms intentional sins into unwitting errors (`shogeg`).
-/
def reshLakishTransform : Motivation → MoralRecord
  | .meYirah  => .shogeg
  | .meAhavah => .zechut

/--
**Theorem (`resh_lakish_okimta_resolution` — *Yoma* 86b):**
Partitioning by `Motivation` cleanly resolves Resh Lakish's contradiction and
establishes the strict transformation hierarchy `Zadon < Shogeg < Zechut`:
1. `meAhavah` satisfies Statement 1 (`.zechut`, *Ezekiel* 33:19);
2. `meYirah` satisfies Statement 2 (`.shogeg`, *Hosea* 14:2);
3. Strict ordering holds: `zadon.rank < shogeg.rank < zechut.rank`;
4. Every sincere repentance strictly elevates a past intentional sin above `.zadon`.
-/
theorem resh_lakish_okimta_resolution :
    reshLakishTransform .meAhavah = .zechut ∧
    reshLakishTransform .meYirah  = .shogeg ∧
    MoralRecord.zadon.rank < (reshLakishTransform .meYirah).rank ∧
    (reshLakishTransform .meYirah).rank < (reshLakishTransform .meAhavah).rank ∧
    (∀ m : Motivation, MoralRecord.zadon.rank < (reshLakishTransform m).rank) := by
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  intro m
  cases m <;> decide

/--
Parallel *Okimta* on *Yoma* 86b (Rav Zutra bar Toviya in the name of Rav
Nachman; codified in *Rambam, Hilchot Teshuvah* 2:5):
Reconciling *Psalms* 32:1 (*"Happy is he whose sin is covered"*) with
*Proverbs* 28:13 (*"He who conceals his transgressions shall not prosper"*).
-/
inductive ConfessionDisclosure where
  | privateBeforeGod   -- Psalms 32:1 (covering private ritual sins avoids arrogance)
  | publicAccountable  -- Proverbs 28:13 (publicly acknowledging interpersonal wrongs)
  deriving DecidableEq, Repr

def confessionDisclosureByDomain : OffenseDomain → ConfessionDisclosure
  | .beinAdamLaMakom    => .privateBeforeGod
  | .beinAdamLaChaveiro => .publicAccountable

/--
**Theorem (`private_vs_public_confession_okimta` — *Yoma* 86b; *Rambam, Teshuvah* 2:5):**
Both verses hold without contradiction: *Psalms* 32:1 governs sins between
person and God (`privateBeforeGod`), while *Proverbs* 28:13 governs sins
between person and fellow (`publicAccountable`).
-/
theorem private_vs_public_confession_okimta :
    confessionDisclosureByDomain .beinAdamLaMakom = .privateBeforeGod ∧
    confessionDisclosureByDomain .beinAdamLaChaveiro = .publicAccountable ∧
    confessionDisclosureByDomain .beinAdamLaMakom ≠
      confessionDisclosureByDomain .beinAdamLaChaveiro := by
  decide

/-! ## Part D: Rambam's *Teshuvah Gemurah* (*Hilchot Teshuvah* 2:1–3; *Yoma* 86b) -/

/--
The four practical and liturgical pillars of *Teshuvah* (*Rambam, Hilchot
Teshuvah* 2:2; *1:1*):
1. `cessation`        — *Azivat haChet* (abandoning the sin and removing it from
                        thought, *Isaiah* 55:7).
2. `regret`           — *Charatah* (genuine remorse over the past, *Jeremiah* 31:19).
3. `confession`       — *Vidui* (verbal confession articulating the sin and
                        resolve, *Numbers* 5:6–7; *Proverbs* 28:13).
4. `futureCommitment` — *Kabbalah l'Atid* (firm heart-resolution never to return
                        to the sin, *Hosea* 14:4).
-/
structure FourSteps where
  cessation        : Bool
  regret           : Bool
  confession       : Bool
  futureCommitment : Bool
  deriving DecidableEq, Repr

/-- All four pillars are jointly required for valid *Teshuvah* (*Rambam, Teshuvah* 2:2). -/
def FourSteps.isValid (f : FourSteps) : Bool :=
  f.cessation && f.regret && f.confession && f.futureCommitment

/--
Rambam's 5-condition behavioral test for *Teshuvah Gemurah* (Complete
Repentance, *Hilchot Teshuvah* 2:1; grounded in Rav Yehuda's teaching on *Yoma* 86b):
1. `sameOpportunity`               — Encounters the exact same situation in which he sinned.
2. `sameCapacity`                  — Still possesses the full power/ability to commit it.
3. `sameTemptation`                — Still feels the same desire/inclination toward it.
4. `abstainsNotFromFearOrWeakness` — Abstains NOT out of fear of exposure/punishment or weakness.
5. `abstainsFromInnerChange`       — Abstains purely because of authentic inner transformation (*Teshuvah*).
-/
structure CompleteRepentanceTest where
  sameOpportunity               : Bool
  sameCapacity                  : Bool
  sameTemptation                : Bool
  abstainsNotFromFearOrWeakness : Bool
  abstainsFromInnerChange       : Bool
  deriving DecidableEq, Repr

/-- True iff all 5 conditions of *Teshuvah Gemurah* (*Hilchot Teshuvah* 2:1) hold. -/
def CompleteRepentanceTest.isGemurah (t : CompleteRepentanceTest) : Bool :=
  t.sameOpportunity &&
  t.sameCapacity &&
  t.sameTemptation &&
  t.abstainsNotFromFearOrWeakness &&
  t.abstainsFromInnerChange

/--
Circumstantial abstinence: abstaining when at least one external or internal
enabling factor has vanished (lost opportunity, lost capacity/old age, vanished
temptation, or deterrence by fear/weakness rather than authentic inner change).
-/
def CompleteRepentanceTest.isCircumstantialAbstinence (t : CompleteRepentanceTest) : Prop :=
  t.sameOpportunity = false ∨
  t.sameCapacity = false ∨
  t.sameTemptation = false ∨
  t.abstainsNotFromFearOrWeakness = false ∨
  t.abstainsFromInnerChange = false

/-- Repentance quality hierarchy in *Rambam, Hilchot Teshuvah* 2:1–3. -/
inductive RepentanceQuality where
  | invalid            -- Fails one of the 4 pillars (e.g., Tovel v'Sheretz b'Yado)
  | validBaalTeshuvah  -- Valid 4 steps without full 5-condition behavioral test (e.g., old age)
  | teshuvahGemurah    -- Valid 4 steps PLUS all 5 conditions of Hilchot Teshuvah 2:1
  deriving DecidableEq, Repr

/-- Ordinal rank of `RepentanceQuality`: `invalid (0) < validBaalTeshuvah (1) < teshuvahGemurah (2)`. -/
def RepentanceQuality.rank : RepentanceQuality → Nat
  | .invalid           => 0
  | .validBaalTeshuvah => 1
  | .teshuvahGemurah   => 2

/-- Evaluates a penitent's level combining *Hilchot Teshuvah* 2:1 and 2:2. -/
def classifyRepentance (steps : FourSteps) (test : CompleteRepentanceTest) : RepentanceQuality :=
  if !steps.isValid then .invalid
  else if test.isGemurah then .teshuvahGemurah
  else .validBaalTeshuvah

/--
**Theorem (`tovel_vesheretz_beyado` — *Rambam, Hilchot Teshuvah* 2:3):**
*"Anyone who verbalizes confession without resolving in his heart to abandon sin
is like one who immerses in a mikvah while holding an impure reptile in his hand."*
Confession without cessation (`cessation = false`) or without future commitment
(`futureCommitment = false`) is strictly `.invalid`.
-/
theorem tovel_vesheretz_beyado (steps : FourSteps) (test : CompleteRepentanceTest)
    (hHoldsReptile : steps.cessation = false ∨ steps.futureCommitment = false) :
    classifyRepentance steps test = .invalid := by
  rcases hHoldsReptile with hNoCess | hNoFut
  · simp [classifyRepentance, FourSteps.isValid, hNoCess]
  · simp [classifyRepentance, FourSteps.isValid, hNoFut]

/--
**Theorem (`teshuvah_gemurah_strictly_stronger_than_circumstantial_abstinence` — *Rambam, Teshuvah* 2:1–2):**
1. *Teshuvah Gemurah* strictly excludes every form of circumstantial abstinence
   (`isGemurah = true` ↔ NOT `isCircumstantialAbstinence`).
2. For any valid 4-step repentance, passing the 5-condition *Teshuvah Gemurah*
   test strictly outranks circumstantial abstinence:
   `validBaalTeshuvah.rank < teshuvahGemurah.rank`.
3. Concrete witness: abstaining in old age or out of fear of exposure still
   qualifies as `.validBaalTeshuvah` (Rambam 2:1's humane ruling: *"even though
   this is not a high level of repentance, he is a Baal Teshuvah"*), yet falls
   strictly below `.teshuvahGemurah`.
-/
theorem teshuvah_gemurah_strictly_stronger_than_circumstantial_abstinence :
    (∀ t : CompleteRepentanceTest,
      t.isGemurah = true → ¬ t.isCircumstantialAbstinence) ∧
    (∀ steps : FourSteps, ∀ tGem tCirc : CompleteRepentanceTest,
      steps.isValid = true →
      tGem.isGemurah = true →
      tCirc.isCircumstantialAbstinence →
      (classifyRepentance steps tCirc).rank < (classifyRepentance steps tGem).rank) ∧
    (let fullSteps : FourSteps := ⟨true, true, true, true⟩
     let oldAgeAbstinence : CompleteRepentanceTest :=
       ⟨true, false, false, true, true⟩
     let fearAbstinence : CompleteRepentanceTest :=
       ⟨true, true, true, false, false⟩
     let trueGemurah : CompleteRepentanceTest :=
       ⟨true, true, true, true, true⟩
     classifyRepentance fullSteps oldAgeAbstinence = .validBaalTeshuvah ∧
     classifyRepentance fullSteps fearAbstinence = .validBaalTeshuvah ∧
     classifyRepentance fullSteps trueGemurah = .teshuvahGemurah ∧
     (classifyRepentance fullSteps oldAgeAbstinence).rank <
       (classifyRepentance fullSteps trueGemurah).rank) := by
  refine ⟨?_, ?_, by decide⟩
  · intro t hGem hCirc
    cases t with
    | mk o c tm f i =>
      rcases hCirc with h | h | h | h | h <;>
        simp_all [CompleteRepentanceTest.isGemurah]
  · intro steps tGem tCirc hSteps hGem hCirc
    have hCircFalse : tCirc.isGemurah = false := by
      cases tCirc with
      | mk o c tm f i =>
        rcases hCirc with h | h | h | h | h <;>
          simp_all [CompleteRepentanceTest.isGemurah]
    simp [classifyRepentance, hSteps, hGem, hCircFalse, RepentanceQuality.rank]

/-! ## Part E: *Echta V'Ashuv* Anti-Exploit Guard (*Mishnah Yoma* 8:9 / *Yoma* 85b, 87a) -/

/--
Premeditation & habituation state (*Mishnah Yoma* 8:9; *Yoma* 85b, 87a):
- `sinToRepent`            — Premeditated mindset: *"I will sin and repent"*
                             (*"Echta ve-ashuv"*).
- `sinRelyingOnYomKippur`  — Premeditated mindset: *"I will sin and Yom Kippur
                             will atone"* (*"Echta ve-Yom HaKippurim mechaper"*).
- `repeatCount`            — Number of repeated commissions of the same sin
                             (Rav Huna in the name of Rav, *Yoma* 86b, 87a).
-/
structure PremeditationGuard where
  sinToRepent           : Bool
  sinRelyingOnYomKippur : Bool := false
  repeatCount           : Nat  := 0
  deriving DecidableEq, Repr

/-- Whether the offender is attempting to game forgiveness or Yom Kippur. -/
def PremeditationGuard.isExploit (g : PremeditationGuard) : Bool :=
  g.sinToRepent || g.sinRelyingOnYomKippur

/--
Rav Huna in the name of Rav (*Yoma* 86b, 87a):
*"Once a person commits a transgression and repeats it (`repeatCount ≥ 2`),
it becomes to him as though it were permitted (`na'aseit lo k'heter`)."*
This explains why *Mishnah Yoma* 8:9 repeats *"I will sin and repent"* TWICE.
-/
def PremeditationGuard.feelsPermittedByHabituation (g : PremeditationGuard) : Bool :=
  decide (g.repeatCount ≥ 2)

/--
Complete unified evaluation of the *Yoma* 85b–87a atonement architecture,
composing:
1. Part E (*Echta V'Ashuv* / Yom Kippur anti-exploit guard),
2. Part B (*Bein Adam leChaveiro* interpersonal precondition & 3-attempt protocol),
3. Part A (Rabbi Yishmael's 4-tier atonement lattice).
-/
def evaluateCompleteYomaSystem
    (d : OffenseDomain)
    (s : SinSeverity)
    (r : Remedies)
    (ir : InterpersonalRepair)
    (g : PremeditationGuard) : DomainAtonementStatus :=
  if g.isExploit then .blocked
  else evaluateWithDomain d s r ir

/--
**Theorem (`echta_vashuv_blocks_automatic_atonement` — *Mishnah Yoma* 8:9 / *Yoma* 85b, 87a):**
Premeditated exploitation of forgiveness (`sinToRepent = true`) strictly blocks
automatic atonement across ALL offense domains, ALL severity tiers, ALL remedy
bundles, and ALL interpersonal states — guaranteeing that the forgiveness
architecture cannot be gamed as a moral license.
-/
theorem echta_vashuv_blocks_automatic_atonement
    (d : OffenseDomain) (s : SinSeverity) (r : Remedies)
    (ir : InterpersonalRepair) (g : PremeditationGuard)
    (hExploit : g.sinToRepent = true) :
    evaluateCompleteYomaSystem d s r ir g = .blocked := by
  simp [evaluateCompleteYomaSystem, PremeditationGuard.isExploit, hExploit]

/--
**Theorem (`yom_kippur_exploit_blocked_universally` — *Mishnah Yoma* 8:9 / *Yoma* 87a):**
Premeditatedly sinning on the assumption that *"Yom Kippur will atone"*
(`sinRelyingOnYomKippur = true`) strictly blocks atonement even for ritual sins
between man and God when Yom Kippur and repentance are invoked. As *Yoma* 87a
emphasizes, even Rabbi Yehuda HaNasi agrees in this case!
-/
theorem yom_kippur_exploit_blocked_universally
    (d : OffenseDomain) (s : SinSeverity) (r : Remedies)
    (ir : InterpersonalRepair) (g : PremeditationGuard)
    (hYKExploit : g.sinRelyingOnYomKippur = true) :
    evaluateCompleteYomaSystem d s r ir g = .blocked := by
  simp [evaluateCompleteYomaSystem, PremeditationGuard.isExploit, hYKExploit]

/--
**Theorem (`habituation_explains_double_repetition` — Rav Huna, *Yoma* 87a):**
A single lapse (`repeatCount = 1`) has not yet crossed Rav Huna's habituation
threshold, whereas repeating the transgression (`repeatCount ≥ 2`) causes it to
feel permitted (`feelsPermittedByHabituation = true`), explaining the Mishnah's
double refrain *"I will sin and repent, I will sin and repent."*
-/
theorem habituation_explains_double_repetition (g : PremeditationGuard) :
    (g.repeatCount = 1 → g.feelsPermittedByHabituation = false) ∧
    (g.repeatCount ≥ 2 → g.feelsPermittedByHabituation = true) := by
  constructor
  · intro h1; simp [PremeditationGuard.feelsPermittedByHabituation, h1]
  · intro h2; simp [PremeditationGuard.feelsPermittedByHabituation, h2]

/--
**Master Soundness Theorem (`yoma_system_open_to_sincere_return`):**
When the offender abandons premeditated exploitation (`isExploit = false`) and
completes interpersonal repair (whenever the domain is `beinAdamLaChaveiro`),
the full atonement lattice opens cleanly — reflecting Rabbi Akiva's triumphant
conclusion to *Mishnah Yoma* 8:9 (*Yoma* 85b; *Ezekiel* 36:25; *Jeremiah* 17:13):
*"How fortunate are you, Israel; before Whom are you purified, and Who purifies
you? Your Father in Heaven!"*
-/
theorem yoma_system_open_to_sincere_return
    (d : OffenseDomain) (s : SinSeverity) (r : Remedies)
    (ir : InterpersonalRepair) (g : PremeditationGuard)
    (hSincere : g.isExploit = false)
    (hDomainReady : d = .beinAdamLaMakom ∨ ir.isComplete = true) :
    evaluateCompleteYomaSystem d s r ir g = .progress (evaluateAtonement s r) := by
  rcases hDomainReady with rfl | hComp
  · simp [evaluateCompleteYomaSystem, hSincere, evaluateWithDomain]
  · cases d <;> simp [evaluateCompleteYomaSystem, hSincere, evaluateWithDomain, hComp]

/-! ## Catalog & Primary-Source Citations -/

/-- Complete cited catalog of the formalized *Yoma* 85b–87a & *Hilchot Teshuvah* theorems. -/
def catalog : List Entry :=
  [ { id        := "SUGYA-YOMA-A"
    , title     := "Rabbi Yishmael's 4-Tier Atonement Lattice & Universal Necessity of Teshuvah"
    , bookPages := "Primary Sugya (Yoma 85b–86a)"
    , tier      := .halakhic
    , summary   := "Formalizes the 4-tier atonement lattice (Aseh, Lo Ta'aseh, Karet/Capital, Chillul Hashem), proves Teshuvah is necessary at every tier, proves strict monotonicity across tiers and remedies, and records the Sages vs. Rebbi machloket."
    , sources   :=
        [ ⟨.torah, "Leviticus 16:30; Jeremiah 3:22; Psalms 89:33; Isaiah 22:14; Exodus 34:7", "Scriptural anchors for each of Rabbi Yishmael's four tiers of atonement."⟩
        , ⟨.talmud, "Yoma 85b–86a; Tosefta Kippurim (Yoma) 4:6–8", "Rabbi Matya ben Charash and Rabbi Elazar ben Azarya in Rome on Rabbi Yishmael's four distinctions of atonement; Sages vs. Rabbi Yehuda HaNasi."⟩
        , ⟨.commentary, "Rambam, Mishneh Torah, Hilchot Teshuvah 1:3–4", "Codification of Teshuvah as universally required and the four-tier suspension/atonement structure."⟩
        ]
    }
  , { id        := "SUGYA-YOMA-B"
    , title     := "Interpersonal Precondition, 3-Attempt Appeasement Protocol & Achzariyut Burden Shift"
    , bookPages := "Primary Sugya (Mishnah Yoma 8:9; Yoma 85b, 87a)"
    , tier      := .halakhic
    , summary   := "Proves Yom Kippur is blocked for bein adam lechaveiro without restitution and appeasement, formalizes the 3-attempt witnessed protocol, proves cruel refusal transfers moral fault onto the refuser while releasing the penitent, and models the Rabbo and grave-minyan rules."
    , sources   :=
        [ ⟨.torah, "Leviticus 16:30; Genesis 50:17; 1 Samuel 2:25; Proverbs 6:1–3; Job 33:27", "Rabbi Elazar ben Azarya's derivation; Joseph's brothers' triple plea; Proverbs restitution/friends; Job's rows of three."⟩
        , ⟨.talmud, "Mishnah Yoma 8:9; Yoma 85b, 87a", "Interpersonal precondition; R. Abbahu, R. Yitzchak, Rav Chisda, and R. Yosei bar Chanina on appeasement, 3 attempts, and 10-person grave confession."⟩
        , ⟨.commentary, "Rambam, Mishneh Torah, Hilchot Teshuvah 2:9–11", "Codification of restitution + appeasement, 3 groups of 3, cruel refuser (achzariyut) becoming the sinner, teacher exception, and grave protocol."⟩
        ]
    }
  , { id        := "SUGYA-YOMA-C"
    , title     := "Resh Lakish's Contradiction & Talmudic Okimta (Ahavah vs. Yirah)"
    , bookPages := "Primary Sugya (Yoma 86b)"
    , tier      := .interpretive
    , summary   := "Proves Resh Lakish's unqualified dictums (Zadon→Zechut vs. Zadon→Shogeg) yield a contradiction and resolves it via the Gemara's Okimta (meAhavah vs. meYirah) with strict ordering Zadon < Shogeg < Zechut, plus Rav Nachman's private/public confession Okimta."
    , sources   :=
        [ ⟨.torah, "Hosea 14:2; Ezekiel 33:19; Psalms 32:1; Proverbs 28:13", "Verses underlying Resh Lakish's two dictums and the private-vs-public confession dialectic."⟩
        , ⟨.talmud, "Yoma 86a–86b", "Resh Lakish's contradiction and Ahavah/Yirah Okimta; Rabbi Chama bar Chanina's parallel Okimta; Rav Nachman on concealing vs. publicizing sin."⟩
        , ⟨.commentary, "Rambam, Mishneh Torah, Hilchot Teshuvah 2:5, 7:4–6", "Public acknowledgment for interpersonal wrongs vs. private confession before God; elevation of the penitent."⟩
        ]
    }
  , { id        := "SUGYA-YOMA-D"
    , title     := "Rambam's Teshuvah Gemurah 5-Condition Test & 4 Practical Pillars"
    , bookPages := "Primary Sugya (Yoma 86b; Rambam, Teshuvah 2:1–3)"
    , tier      := .ethical
    , summary   := "Formalizes Rambam's 5-condition behavioral test (same opportunity, capacity, temptation, not from fear/weakness, from authentic inner change) alongside the 4 pillars (cessation, regret, confession, commitment), proving Tovel v'Sheretz b'Yado invalidates confession and Teshuvah Gemurah strictly outranks circumstantial abstinence."
    , sources   :=
        [ ⟨.torah, "Isaiah 55:7; Jeremiah 31:19; Hosea 14:4; Numbers 5:6–7; Ecclesiastes 12:1–2; Proverbs 28:13", "Scriptural foundations for abandonment, regret, confession, resolution, and youth vs. old-age repentance."⟩
        , ⟨.talmud, "Yoma 86b", "Rav Yehuda's identical-circumstance test for complete repentance."⟩
        , ⟨.commentary, "Rambam, Mishneh Torah, Hilchot Teshuvah 2:1–3", "Canonical definition of Teshuvah Gemurah, the four pillars of Teshuvah, and the Tovel v'Sheretz b'Yado disqualifier."⟩
        ]
    }
  , { id        := "SUGYA-YOMA-E"
    , title     := "Echta V'Ashuv Anti-Exploit Guard & Rav Huna's Habituation Theorem"
    , bookPages := "Primary Sugya (Mishnah Yoma 8:9; Yoma 85b, 87a)"
    , tier      := .ethical
    , summary   := "Proves premeditated exploitation of repentance or Yom Kippur blocks automatic atonement across all domains and tiers, models Rav Huna's double-repetition habituation hazard (na'aseit lo k'heter), and proves full pipeline openness upon sincere return."
    , sources   :=
        [ ⟨.torah, "Ezekiel 36:25; Jeremiah 17:13", "Rabbi Akiva's closing assurance of Divine purification for sincere penitents."⟩
        , ⟨.talmud, "Mishnah Yoma 8:9; Yoma 85b, 86b, 87a", "Echta ve-ashuv and Yom Kippur anti-exploit guards; Rav Huna in the name of Rav on repeated sin becoming as if permitted."⟩
        , ⟨.commentary, "Rambam, Mishneh Torah, Hilchot Teshuvah 4:1", "Analysis of behaviors that withhold Heaven's automatic assistance to repentance."⟩
        ]
    }
  ]

/-- **Verification Theorem (`catalog_ok`):** Every catalog entry is non-empty and properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Sugyot.Yoma85b86b
