import TorahAxioms.Kernel

/-!
# Talmudic Sugya Formalization: *Bava Kamma* 25a (*Kal va-Chomer* & *Dayo*)

A line-by-line formalization of the landmark Talmudic dialectic in
**Mishnah *Bava Kamma* 2:5** and **Babylonian Talmud, *Bava Kamma* 25a**
(grounded in **Numbers 12:14–15**), capturing the complete five-stage debate
between **Rabbi Tarfon** and the **Sages (*Chakhamim*)** on *Kal va-Chomer*
(*a fortiori* inference) and the *Dayo* ("it is sufficient") bounding principle.

## Overview of the Five-Stage Dialectic

1. **Stage 1 — Rabbi Tarfon's First *Kal va-Chomer* (Mishnah *BK* 2:5):**
   In the public domain (*reshut ha-rabbim*), *Shen va-Regel* (Eating/Trampling)
   is exempt (`0`) whereas *Keren* (Goring by a *shor tam*) pays half damages (`1`).
   In the injured party's private domain (*reshut ha-nizak*), *Shen va-Regel*
   escalates to full damages (`2`). By *a fortiori* monotonicity (*Keren mi-Keren*),
   Rabbi Tarfon infers that *Keren* in *reshut ha-nizak* pays full damages (`2`).

2. **Stage 2 — The Sages' *Dayo* Principle & Numbers 12:14–15 (*BK* 25a [2]–[3]):**
   *"Dayo la-ba min ha-din lihyot ka-nidon"* — a derived conclusion cannot exceed
   its source premise (*nidon*). The Gemara grounds *Dayo* directly in Scripture
   (Numbers 12:14–15): if Miriam's human father's rebuke warrants `7` days of
   shame, *a fortiori* the Divine Presence (*Shekhinah*) warrants `14` days; yet
   God caps her quarantine at `7` days. Applying *Dayo* to Stage 1 caps *Keren*
   in *reshut ha-nizak* at `half` (`1`).

3. **Stage 3 — Rabbi Tarfon's Two-Step Counter-Move (*BK* 25a [1], [5]):**
   Rabbi Tarfon does **not** reject *Dayo*. First (Mishnah *BK* 2:5 / *BK* 25a [1]),
   he transposes the 2×2 table (*Keren me-Regel*) to shift the source premise to
   `(ShenRegel, privateReshut) = full`. Second (Gemara *BK* 25a [5]), he frames
   the *Kal va-Chomer* **incrementally**: half damages (`1`) are already written
   for *Keren* in public; the *Kal va-Chomer* derives only an *additional*
   half-damage (`+1`, *chatzi nezek acharina*), which itself obeys incremental
   *Dayo* (`1 ≤ 1`) while summing to `full` (`1 + 1 = 2`).

4. **Stage 4 — The Sages' Meta-*Dayo* Rebuttal & *Heikha d'Mifrich* (*BK* 25a [4]–[8]):**
   The Gemara isolates the exact meta-logical split:
   - **Rabbi Tarfon:** Apply *Dayo* whenever it leaves the *Kal va-Chomer*
     non-vacuous (as in Miriam's `0 → 7` under his reading), but suspend *Dayo*
     where it completely nullifies the inference (*heikha de-mifrich kal va-chomer*,
     as in `Keren`, where `1` is already known).
   - **The Sages:** Apply *Dayo* **even** when it nullifies the *Kal va-Chomer*
     (*afilu heikha de-mifrich*), because Miriam's `7` days are *also* written
     explicitly in Numbers 12:14 (*"Tisager shivat yamim"*).
   Both authorities assign distinct, non-redundant roles to Numbers 12:14 and 12:15,
   and we prove mathematically that the entire dispute reduces to a single boolean
   meta-axiom `applyDayoWhenVacuous : Bool`.

5. **Stage 5 — Extensions in *BK* 25a & Final Halakhic Ruling:**
   We prove *Dayo* invariance under arbitrary escalations (14 days, 20+ days),
   formalize **Rav Pappa and Abaye's** follow-up test case on *keri be-zav*
   (*BK* 25a [9]–[12]) using the exact same `evaluateKVC` engine, and record the
   final halakhic ruling following the Sages (Rambam, *Hilchot Nizkei Mamon*
   1:7 [1:6 in some editions] & 7:4; *Shulchan Aruch, Choshen Mishpat* 389, 398).

All proofs are checked in pure Lean 4.34 (`Init` + `TorahAxioms.Kernel`), with
zero `sorry`, zero custom `axiom`, and zero `native_decide`.
-/

namespace TorahAxioms.Sugyot.BavaKamma25a

open TorahAxioms

/-!
===============================================================================
## Core Data Model: Torts, Domains, Liabilities & Miriam's Quarantine
===============================================================================
-/

/-- The two tort categories contrasted in Mishnah *Bava Kamma* 2:5. -/
inductive TortClass where
  | shenRegel -- Eating (*Shen*) & Trampling (*Regel*): normal animal behavior
  | keren     -- Goring (*Keren*) by an innocuous ox (*shor tam*) & its derivatives
  deriving DecidableEq, Repr

/-- The two spatial legal domains (*reshuyot*) in *Bava Kamma* 25a. -/
inductive Reshut where
  | publicReshut  -- *Reshut ha-rabbim* (public thoroughfare)
  | privateReshut -- *Reshut ha-nizak* (injured party's private property)
  deriving DecidableEq, Repr

/--
Talmudic damage liability tiers (*Mishnah Bava Kamma* 2:5):
- `exempt` (`0`, *patur*)
- `half`   (`1`, *chatzi nezek*)
- `full`   (`2`, *nezek shalem*)
-/
inductive Liability where
  | exempt
  | half
  | full
  deriving DecidableEq, Repr

/-- Numeric rank of a liability tier (`0 = exempt`, `1 = half`, `2 = full`). -/
def Liability.toNat : Liability → Nat
  | .exempt => 0
  | .half   => 1
  | .full   => 2

/-- Map a natural number back to a liability tier, saturating at `full` (`2`). -/
def Liability.ofNatCapped : Nat → Liability
  | 0 => .exempt
  | 1 => .half
  | _ => .full

/-- Add a newly derived liability increment `delta` onto an existing baseline tier. -/
def Liability.addDelta (base : Liability) (delta : Nat) : Liability :=
  Liability.ofNatCapped (base.toNat + delta)

theorem liability_ofNat_toNat (l : Liability) :
    Liability.ofNatCapped l.toNat = l := by
  cases l <;> rfl

theorem liability_toNat_le_two (l : Liability) : l.toNat ≤ 2 := by
  cases l <;> decide

theorem liability_toNat_injective {a b : Liability} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/--
Explicitly written Torah baseline liabilities *prior* to the *Bava Kamma* 25a
*Kal va-Chomer* derivation:
- `(shenRegel, publicReshut)  = exempt` (Exod 22:4, *"in another's field"*)
- `(shenRegel, privateReshut) = full`   (Exod 22:4)
- `(keren,     publicReshut)  = half`   (Exod 21:35, innocuous ox *tam*)
- `(keren,     privateReshut) = none`   (the target case debated in *BK* 25a)
-/
def torahBaseLiability : TortClass → Reshut → Option Liability
  | .shenRegel, .publicReshut  => some .exempt
  | .shenRegel, .privateReshut => some .full
  | .keren,     .publicReshut  => some .half
  | .keren,     .privateReshut => none

/-- Authorities in Miriam's biblical *Kal va-Chomer* (Numbers 12:14–15). -/
inductive RebukeAuthority where
  | humanFather     -- *"ve-aviha yarok yarak be-faneha"* (7 days)
  | divineShekhinah -- *Kal va-Chomer* to the *Shekhinah* (14 days unbounded, 7 via *Dayo*)
  deriving DecidableEq, Repr

/-- Human father's rebuke quarantine duration (Numbers 12:14): 7 days. -/
def fatherRebukeDays : Nat := 7

/-- Unbounded *Kal va-Chomer* duration for Divine rebuke (*BK* 25a [3]): `2 × 7 = 14` days. -/
def shekhinahUnboundedDays : Nat := 2 * fatherRebukeDays

theorem shekhinah_unbounded_is_fourteen : shekhinahUnboundedDays = 14 := rfl


/-!
===============================================================================
## Stage 1: Rabbi Tarfon's First *Kal va-Chomer* (Mishnah *Bava Kamma* 2:5)
===============================================================================
Text (*Mishnah BK* 2:5):
> *"If in a place where the Torah was lenient with Eating and Trampling in the
> public domain (exempt = 0), it was strict with them in the injured party's
> domain (full = 2); then in a place where the Torah was strict with Goring in
> the public domain (half = 1), is it not right (eino din) that we should be
> strict with Goring in the injured party's domain to pay full damages (2)?"*
-/

section Stage1

/--
A 2×2 *Kal va-Chomer* comparison matrix:
- `lightInLight`  : lenient category in lenient domain  — `(ShenRegel, publicReshut)  = 0`
- `lightInHeavy`  : lenient category in strict domain   — `(ShenRegel, privateReshut) = 2`
- `heavyInLight`  : strict category  in lenient domain  — `(Keren,     publicReshut)  = 1`
Target cell to infer: `(heavy, heavy)` = `(Keren, privateReshut)`.
-/
structure KVCMatrix where
  lightInLight : Nat
  lightInHeavy : Nat
  heavyInLight : Nat
  deriving DecidableEq, Repr

/-- A *Kal va-Chomer* matrix has genuine double monotonicity when the strict category
strictly exceeds the lenient category in the light domain, AND the strict domain
strictly escalates the lenient category. -/
abbrev KVCMatrix.isValid (m : KVCMatrix) : Prop :=
  m.lightInLight < m.heavyInLight ∧ m.lightInLight < m.lightInHeavy

/-- Concrete *Bava Kamma* 25a liability matrix. -/
def bkMatrix : KVCMatrix :=
  { lightInLight := Liability.exempt.toNat -- 0: Shen/Regel in public
  , lightInHeavy := Liability.full.toNat   -- 2: Shen/Regel in private
  , heavyInLight := Liability.half.toNat   -- 1: Keren in public
  }

/-- Unbounded Stage 1 *Kal va-Chomer* (*Keren mi-Keren*): transfers the lenient
category's strict-domain liability (`lightInHeavy`) to the strict category. -/
def tarfonStage1Raw (m : KVCMatrix) : Nat :=
  m.lightInHeavy

/-- Rabbi Tarfon's Stage 1 liability verdict for `(Keren, privateReshut)`. -/
def tarfonStage1Liability : Liability :=
  Liability.ofNatCapped (tarfonStage1Raw bkMatrix)

/-- The *Bava Kamma* 25a matrix satisfies both monotonicity premises of *Kal va-Chomer*. -/
theorem bkMatrix_valid : bkMatrix.isValid := by
  decide

/-- **Stage 1 Theorem:** Rabbi Tarfon's first *Kal va-Chomer* derives `full` (`2`)
for *Keren* in *reshut ha-nizak*. -/
theorem tarfon_stage1_derives_full :
    tarfonStage1Raw bkMatrix = 2 ∧ tarfonStage1Liability = .full := by
  decide

/-- Stage 1 strictly exceeds the source premise `(Keren, publicReshut) = half (1)`,
which is precisely what triggers the Sages' *Dayo* objection in Stage 2. -/
theorem tarfon_stage1_exceeds_source_premise :
    bkMatrix.heavyInLight < tarfonStage1Raw bkMatrix := by
  decide

end Stage1


/-!
===============================================================================
## Stage 2: The Sages' *Dayo* Principle & Numbers 12:14–15 (*BK* 25a [2]–[3])
===============================================================================
Text (*BK* 25a [2]–[3]):
> Sages: *"Dayo la-ba min ha-din lihyot ka-nidon — It is sufficient for that
> which is derived by inference to be like its source: just as in the public
> domain [Keren pays] half damages, so too in the injured party's domain it
> pays half damages."*
>
> Gemara: *"Does Rabbi Tarfon not hold of Dayo?! Surely Dayo is Biblical! As
> taught in a Baraita: 'And the Lord said to Moses: If her father had but spat
> in her face, should she not be shamed seven days?' (Num 12:14) — Kal va-Chomer
> for the Shekhinah: fourteen days! Rather, Dayo la-ba min ha-din lihyot ka-nidon."*
-/

section Stage2

/--
**The *Dayo* Bounding Operator (*Dayo la-ba min ha-din lihyot ka-nidon*):**
Caps a raw *Kal va-Chomer* conclusion at the value of its source premise (*nidon*).
-/
def applyDayo (rawConclusion sourcePremise : Nat) : Nat :=
  min rawConclusion sourcePremise

/--
**Biblical *Dayo* Principle (`dayo_caps_conclusion`):**
Under *Dayo*, the derived conclusion can never exceed the source premise (*nidon*).
Grounded in Numbers 12:14–15 (*Bava Kamma* 25a [3]).
-/
theorem dayo_caps_conclusion (derived sourcePremise : Nat) :
    applyDayo derived sourcePremise ≤ sourcePremise :=
  Nat.min_le_right derived sourcePremise

/-- *Dayo* also never inflates a conclusion above what the *Kal va-Chomer* itself derived. -/
theorem dayo_never_inflates (derived sourcePremise : Nat) :
    applyDayo derived sourcePremise ≤ derived :=
  Nat.min_le_left derived sourcePremise

/-- *Dayo* is idempotent: applying *Dayo* twice with the same source premise equals applying it once. -/
theorem dayo_idempotent (derived sourcePremise : Nat) :
    applyDayo (applyDayo derived sourcePremise) sourcePremise =
      applyDayo derived sourcePremise := by
  unfold applyDayo
  omega

/-- **Miriam's Quarantine (Numbers 12:14–15):**
Unbounded *Kal va-Chomer* yields `14` days (`> 7`), while *Dayo* caps Miriam's
quarantine at exactly the human father's `7` days. -/
theorem miriam_dayo_caps_fourteen_to_seven :
    fatherRebukeDays < shekhinahUnboundedDays ∧
    applyDayo shekhinahUnboundedDays fatherRebukeDays = 7 ∧
    applyDayo shekhinahUnboundedDays fatherRebukeDays = fatherRebukeDays := by
  decide

/-- The Sages' Stage 2 verdict: applying *Dayo* to Stage 1 caps `(Keren, privateReshut)`
at `(Keren, publicReshut) = half (1)`. -/
def sagesStage2Raw : Nat :=
  applyDayo (tarfonStage1Raw bkMatrix) bkMatrix.heavyInLight

def sagesStage2Liability : Liability :=
  Liability.ofNatCapped sagesStage2Raw

/-- **Stage 2 Theorem:** Under the Sages' *Dayo*, `(Keren, privateReshut)` is capped at `half` (`1`). -/
theorem sages_stage2_caps_keren_at_half :
    sagesStage2Raw = 1 ∧ sagesStage2Liability = .half := by
  decide

end Stage2


/-!
===============================================================================
## Stage 3: Rabbi Tarfon's Two-Step Counter-Move (*BK* 25a [1], [5])
===============================================================================
Rabbi Tarfon answers the Sages with astonishing mathematical precision — without
repudiating the Biblical *Dayo* principle! His counter-move has two interlocking
dimensions in the Mishnah and Gemara:

1. **Matrix Transposition (*Keren me-Regel*, Mishnah *BK* 2:5 / *BK* 25a [1]):**
   *"I will not derive Keren from Keren; I will derive Keren from Regel!"*
   Transposing the 2×2 matrix swaps the roles of tort and domain so that the
   apparent *nidon* becomes `(ShenRegel, privateReshut) = full (2)`. The Sages
   counter (*BK* 25a [2]) that *Keren*'s stringency still originates from
   `(Keren, publicReshut) = half (1)`.

2. **Incremental *Kal va-Chomer* (Gemara *BK* 25a [5]):**
   *"Aval hakha — chatzi nezek ketiv; va-ata kal va-chomer ve-ayti chatzi nezek
   acharina, ve-na'aseh nezek shalem!"*
   Half damages (`1`) are *already* owed from the written Torah. The *Kal va-Chomer*
   derives only an **additional** half-damage (`+1`). Even when *Dayo* caps that
   newly derived increment at the source premise (`1`), `1 (existing) + 1 (derived) = 2 (full)`!
-/

section Stage3

/-- Transposing the 2×2 matrix switches from *Keren mi-Keren* to *Keren me-Regel*
(*Mishnah BK* 2:5 / *BK* 25a [1]). -/
def KVCMatrix.transpose (m : KVCMatrix) : KVCMatrix :=
  { lightInLight := m.lightInLight
  , lightInHeavy := m.heavyInLight
  , heavyInLight := m.lightInHeavy
  }

/-- Transposition preserves the double-monotonicity validity of the *Kal va-Chomer* matrix. -/
theorem transpose_preserves_valid (m : KVCMatrix) (h : m.isValid) :
    m.transpose.isValid := by
  exact ⟨h.2, h.1⟩

/-- In Rabbi Tarfon's transposed *Keren me-Regel* reading, capping at the transposed
source `(ShenRegel, privateReshut) = 2` leaves `full (2)` intact; whereas the Sages
identify the true source as `(Keren, publicReshut) = 1`, recapping at `half (1)`. -/
theorem keren_me_regel_transposition_split :
    bkMatrix.transpose.isValid ∧
    applyDayo bkMatrix.lightInHeavy bkMatrix.transpose.heavyInLight = 2 ∧
    applyDayo bkMatrix.lightInHeavy bkMatrix.heavyInLight = 1 := by
  decide

/--
**Incremental *Kal va-Chomer* Model (*BK* 25a [5]):**
Separates what is *already written* (`existingLiability`) from the *new increment*
(`rawIncrement`) contributed by the *Kal va-Chomer*, subject to *Dayo* against
`sourcePremise`.
-/
structure IncrementalKVC where
  existingLiability : Nat -- Already obligated prior to the Kal va-Chomer
  sourcePremise     : Nat -- Source premise (*nidon*) bounding the derived increment
  rawIncrement      : Nat -- Additional increment brought by the Kal va-Chomer
  deriving DecidableEq, Repr

/-- The newly derived increment after applying *Dayo* to the increment itself. -/
def IncrementalKVC.dayoCappedIncrement (inc : IncrementalKVC) : Nat :=
  applyDayo inc.rawIncrement inc.sourcePremise

/--
**Rabbi Tarfon's Incremental Derivation (*BK* 25a [5]):**
`existingLiability + applyDayo(rawIncrement, sourcePremise)`.
-/
def tarfonIncrementalDerivation (inc : IncrementalKVC) : Nat :=
  inc.existingLiability + inc.dayoCappedIncrement

/-- Concrete incremental instantiation for *Keren* in *reshut ha-nizak*:
`1` (*chatzi nezek* already written) + `1` (*chatzi nezek acharina* derived, capped by `1`). -/
def tarfonKerenIncremental : IncrementalKVC :=
  { existingLiability := Liability.half.toNat -- 1: already owed in public
  , sourcePremise     := Liability.half.toNat -- 1: Dayo cap from source premise
  , rawIncrement      := 1                    -- +1: additional half-damage
  }

/-- **Incremental *Dayo* Compliance:** The newly derived increment strictly obeys *Dayo*. -/
theorem tarfon_incremental_respects_dayo (inc : IncrementalKVC) :
    inc.dayoCappedIncrement ≤ inc.sourcePremise :=
  dayo_caps_conclusion inc.rawIncrement inc.sourcePremise

/-- **Stage 3 Theorem:** Rabbi Tarfon's incremental *Kal va-Chomer* achieves `full` (`2`)
while respecting incremental *Dayo* (`1 ≤ 1`) on the derived addition! -/
theorem tarfon_incremental_achieves_full :
    tarfonKerenIncremental.dayoCappedIncrement ≤ tarfonKerenIncremental.sourcePremise ∧
    tarfonIncrementalDerivation tarfonKerenIncremental = 2 ∧
    Liability.ofNatCapped (tarfonIncrementalDerivation tarfonKerenIncremental) = .full ∧
    Liability.addDelta .half tarfonKerenIncremental.dayoCappedIncrement = .full := by
  decide

/-- Unlike total-capped *Dayo*, incremental derivation strictly increases liability
above the already-written baseline (`1 < 2`). -/
theorem tarfon_incremental_nonvacuous :
    tarfonKerenIncremental.existingLiability < tarfonIncrementalDerivation tarfonKerenIncremental := by
  decide

end Stage3


/-!
===============================================================================
## Stage 4: Meta-*Dayo* Rebuttal & *Heikha d'Mifrich* (*Bava Kamma* 25a [4]–[8])
===============================================================================
This is the logical summit of *Bava Kamma* 25a:

- **Rabbi Tarfon's Meta-Rule (*BK* 25a [4]–[5]):**
  *"Ki leit leih Dayo — heikha de-mifrich kal va-chomer; heikha de-la mifrich
  kal va-chomer — it leih Dayo."*
  Apply *Dayo* whenever it leaves a genuine non-vacuous conclusion beyond the
  prior baseline (`dayoValue > priorBaseline`). Suspend *Dayo* when it would
  completely nullify the *Kal va-Chomer* (`dayoValue ≤ priorBaseline`).

  - For **Miriam** (Numbers 12:14), R. Tarfon reads the `7` days for the
    *Shekhinah* as **not** previously written (`priorBaseline = 0`): the
    *Kal va-Chomer* brings `14`, and *Dayo* trims `7` and leaves `7` (`7 > 0`,
    non-vacuous!).
  - For **Keren in private**, half-damage (`1`) is **already written**
    (`priorBaseline = 1`): applying *Dayo* caps `2` back down to `1` (`1 ≤ 1`,
    completely vacuous — *ifrich leih kal va-chomer*!), so R. Tarfon suspends
    *Dayo* and concludes `2` (`full`).

- **The Sages' Meta-Rule (*BK* 25a [6]–[8]):**
  *"Ve-Rabbanan: shiv'ah di-Shekhinah ketivi — 'Tisager shivat yamim'!"*
  The Sages counter that Miriam's `7` days **are** written explicitly in
  Numbers 12:14 (`priorBaseline = 7`), so applying *Dayo* to Miriam's extra
  `7` days *itself* nullified the *Kal va-Chomer*! Therefore *Dayo* applies
  **even where it nullifies the *Kal va-Chomer*** (*afilu heikha de-mifrich*).

Below we formalize both meta-rules under a single parameterized evaluator
`evaluateKVC (applyDayoWhenVacuous : Bool)` and prove that the entire dispute
reduces to this single boolean meta-axiom.
-/

section Stage4

/--
A general *Kal va-Chomer* inference scenario:
- `priorBaseline` : the halakhic value already known/written *before* the *Kal va-Chomer*
- `sourcePremise` : the *nidon* upper bound enforced by *Dayo*
- `rawConclusion` : the unbounded *Kal va-Chomer* conclusion
-/
structure KVCDerivation where
  label         : String
  priorBaseline : Nat
  sourcePremise : Nat
  rawConclusion : Nat
  deriving DecidableEq, Repr

/-- The value obtained if *Dayo* is applied unconditionally. -/
def KVCDerivation.dayoValue (d : KVCDerivation) : Nat :=
  applyDayo d.rawConclusion d.sourcePremise

/--
***Heikha d'Mifrich Kal va-Chomer* (Vacuity Predicate):**
Returns `true` iff applying *Dayo* reduces the conclusion to at most what was
already known (`dayoValue ≤ priorBaseline`), leaving the *Kal va-Chomer* with
zero net halakhic effect.
-/
def KVCDerivation.isDayoVacuous (d : KVCDerivation) : Bool :=
  decide (d.dayoValue ≤ d.priorBaseline)

/--
**The Unified Meta-*Dayo* Evaluator:**
Parameterized by a single boolean meta-axiom `applyDayoWhenVacuous`:
- `false` (**Rabbi Tarfon**): enforce *Dayo* iff it is NOT vacuous (`!d.isDayoVacuous`).
- `true`  (**Sages**): enforce *Dayo* unconditionally, even when vacuous (*afilu heikha de-mifrich*).
-/
def evaluateKVC (applyDayoWhenVacuous : Bool) (d : KVCDerivation) : Nat :=
  if !d.isDayoVacuous || applyDayoWhenVacuous then
    d.dayoValue
  else
    d.rawConclusion

/-- Rabbi Tarfon's meta-axiom: suspend *Dayo* when it nullifies the *Kal va-Chomer*. -/
def tarfonMetaRule : Bool := false

/-- The Sages' meta-axiom: enforce *Dayo* even when it nullifies the *Kal va-Chomer*. -/
def sagesMetaRule : Bool := true

/-- Miriam's quarantine under Rabbi Tarfon's reading of Num 12:14 (*BK* 25a [4]):
the 7 days for the *Shekhinah* were not previously written (`priorBaseline = 0`). -/
def miriamTarfonReading : KVCDerivation :=
  { label         := "Miriam's Quarantine (Num 12:14 — R. Tarfon: 7 days not pre-written)"
  , priorBaseline := 0
  , sourcePremise := fatherRebukeDays       -- 7
  , rawConclusion := shekhinahUnboundedDays -- 14
  }

/-- Miriam's quarantine under the Sages' reading of Num 12:14 (*BK* 25a [6]):
*"Tisager shivat yamim"* already writes the 7 days (`priorBaseline = 7`). -/
def miriamSagesReading : KVCDerivation :=
  { label         := "Miriam's Quarantine (Num 12:14 — Sages: 'Tisager 7 days' pre-written)"
  , priorBaseline := 7
  , sourcePremise := fatherRebukeDays       -- 7
  , rawConclusion := shekhinahUnboundedDays -- 14
  }

/-- *Keren* in *reshut ha-nizak* (*BK* 25a [5]):
half-damage (`1`) is already written for *Keren* in public (`priorBaseline = 1`);
the *Kal va-Chomer* derives full damage (`2`). -/
def kerenPrivateCase : KVCDerivation :=
  { label         := "Keren in Reshut ha-Nizak (BK 25a)"
  , priorBaseline := Liability.half.toNat -- 1
  , sourcePremise := Liability.half.toNat -- 1
  , rawConclusion := Liability.full.toNat -- 2
  }

/--
**Theorem 1 (`both_agree_on_miriam`):**
Both Rabbi Tarfon and the Sages arrive at exactly **7 days** for Miriam's
quarantine — both on the shared non-pre-written baseline AND each on their own
exegetical reading of Numbers 12:14!
-/
theorem both_agree_on_miriam :
    evaluateKVC tarfonMetaRule miriamTarfonReading = 7 ∧
    evaluateKVC sagesMetaRule  miriamTarfonReading = 7 ∧
    evaluateKVC sagesMetaRule  miriamSagesReading  = 7 ∧
    evaluateKVC tarfonMetaRule miriamTarfonReading =
      evaluateKVC sagesMetaRule miriamSagesReading := by
  decide

/--
**Theorem 2 (`dayo_vacuous_on_keren_nonvacuous_on_miriam`):**
Formal proof of *Heikha d'Mifrich* (*BK* 25a [4]–[6]):
- On `kerenPrivateCase`, *Dayo* is **vacuous** (`dayoValue = 1 ≤ 1 = priorBaseline`).
- On `miriamTarfonReading`, *Dayo* is **non-vacuous** (`dayoValue = 7 > 0 = priorBaseline`).
- On `miriamSagesReading` (where *"Tisager 7 days"* is already written), *Dayo*
  is **vacuous** (`dayoValue = 7 ≤ 7`), which is why the Sages deduce `applyDayoWhenVacuous = true`!
-/
theorem dayo_vacuous_on_keren_nonvacuous_on_miriam :
    kerenPrivateCase.isDayoVacuous = true ∧
    miriamTarfonReading.isDayoVacuous = false ∧
    miriamSagesReading.isDayoVacuous = true := by
  decide

/--
**Theorem 3 (`exact_meta_rule_characterizes_split`):**
The *entire* *Bava Kamma* 25a disagreement between Rabbi Tarfon and the Sages
reduces to the single boolean meta-axiom `applyDayoWhenVacuous : Bool`:
- Every choice agrees on Miriam (`7` days).
- `(Keren, privateReshut) = full (2)` **iff** `applyDayoWhenVacuous = false` (R. Tarfon).
- `(Keren, privateReshut) = half (1)` **iff** `applyDayoWhenVacuous = true` (Sages).
-/
theorem exact_meta_rule_characterizes_split (applyDayoWhenVacuous : Bool) :
    evaluateKVC applyDayoWhenVacuous miriamTarfonReading = 7 ∧
    (evaluateKVC applyDayoWhenVacuous kerenPrivateCase = Liability.full.toNat ↔
      applyDayoWhenVacuous = false) ∧
    (evaluateKVC applyDayoWhenVacuous kerenPrivateCase = Liability.half.toNat ↔
      applyDayoWhenVacuous = true) := by
  cases applyDayoWhenVacuous <;> decide

/--
**Theorem 4 (`kal_va_chomer_upper_and_lower_bounds`):**
For *any* well-formed *Kal va-Chomer* derivation (`priorBaseline ≤ rawConclusion`
and `priorBaseline ≤ sourcePremise`) and *either* meta-rule:
1. The evaluated conclusion never drops below the prior Torah baseline (`lower bound`).
2. The evaluated conclusion never exceeds the raw *Kal va-Chomer* (`upper bound`).
3. Under the Sages' meta-rule, it never exceeds `sourcePremise` (*Dayo* ceiling).
4. The Sages' verdict is always `≤` Rabbi Tarfon's verdict (monotonicity of meta-rules).
-/
theorem kal_va_chomer_upper_and_lower_bounds
    (applyDayoWhenVacuous : Bool) (d : KVCDerivation)
    (hRaw : d.priorBaseline ≤ d.rawConclusion)
    (hSrc : d.priorBaseline ≤ d.sourcePremise) :
    d.priorBaseline ≤ evaluateKVC applyDayoWhenVacuous d ∧
    evaluateKVC applyDayoWhenVacuous d ≤ d.rawConclusion ∧
    evaluateKVC sagesMetaRule d ≤ d.sourcePremise ∧
    evaluateKVC sagesMetaRule d ≤ evaluateKVC tarfonMetaRule d := by
  unfold evaluateKVC KVCDerivation.dayoValue applyDayo sagesMetaRule tarfonMetaRule
  refine ⟨?_, ?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · simp [Nat.min_le_right]
  · simp only [Bool.or_true, ↓reduceIte, Bool.or_false]
    split
    · exact Nat.le_refl _
    · exact Nat.min_le_left _ _

/-- **General Agreement Criterion:**
Rabbi Tarfon and the Sages agree on a *Kal va-Chomer* derivation whenever *Dayo*
is non-vacuous (`d.isDayoVacuous = false`). -/
theorem tarfon_and_sages_agree_when_nonvacuous (d : KVCDerivation)
    (h : d.isDayoVacuous = false) :
    evaluateKVC tarfonMetaRule d = evaluateKVC sagesMetaRule d := by
  simp [evaluateKVC, tarfonMetaRule, sagesMetaRule, h]

/-- **General Divergence Criterion:**
Rabbi Tarfon and the Sages diverge on a *Kal va-Chomer* derivation iff *Dayo* is
vacuous AND the raw conclusion strictly exceeds the source premise (`sourcePremise < rawConclusion`). -/
theorem tarfon_and_sages_diverge_iff (d : KVCDerivation) :
    evaluateKVC tarfonMetaRule d ≠ evaluateKVC sagesMetaRule d ↔
      d.isDayoVacuous = true ∧ d.sourcePremise < d.rawConclusion := by
  unfold evaluateKVC tarfonMetaRule sagesMetaRule KVCDerivation.dayoValue applyDayo
  cases hv : d.isDayoVacuous
  · simp
  · simp only [Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.or_true,
      true_and]
    omega

/-! ### The Two-Verse Hermeneutic Duel on Numbers 12:14–15 (*BK* 25a [6]–[8])

In *Bava Kamma* 25a [6]–[8], the Gemara verifies that neither Rabbi Tarfon nor
the Sages leaves either of Miriam's two quarantine verses redundant:
- **Verse 1 (Numbers 12:14):** *"Tisager shivat yamim"* ("Let her be shut out seven days")
- **Verse 2 (Numbers 12:15):** *"Va-tisager Miriam michutz la-machaneh shivat yamim"*
  ("So Miriam was shut out outside the camp seven days")
-/

/-- Distinct hermeneutic functions assigned to Numbers 12:14 and 12:15 in *BK* 25a [6]–[8]. -/
inductive MiriamVerseRole where
  | establishesSevenDaysDirectly -- Sages on Num 12:14: makes Miriam's KVC vacuous under Dayo
  | teachesDayoBasicPrinciple    -- R. Tarfon on Num 12:14: introduces Dayo for Miriam
  | teachesDayoEvenWhenVacuous   -- Sages on Num 12:15: establishes Dayo even where KVC is nullified
  | generalizesDayoBeyondMoses   -- R. Tarfon on Num 12:15: applies Dayo generally (*afilu be-alma*), not only for Moses' honor
  deriving DecidableEq, Repr

/-- Hermeneutic assignment of Numbers 12:14 and 12:15 for a given Tanna. -/
structure TwoVerseAssignment where
  num12_14_tisager   : MiriamVerseRole
  num12_15_vatisager : MiriamVerseRole
  deriving DecidableEq, Repr

/-- Neither verse is redundant when the two verses carry distinct exegetical functions. -/
abbrev TwoVerseAssignment.noRedundantVerse (a : TwoVerseAssignment) : Prop :=
  a.num12_14_tisager ≠ a.num12_15_vatisager

def tarfonVerseAssignment : TwoVerseAssignment :=
  { num12_14_tisager   := .teachesDayoBasicPrinciple
  , num12_15_vatisager := .generalizesDayoBeyondMoses
  }

def sagesVerseAssignment : TwoVerseAssignment :=
  { num12_14_tisager   := .establishesSevenDaysDirectly
  , num12_15_vatisager := .teachesDayoEvenWhenVacuous
  }

/-- Both Rabbi Tarfon and the Sages account for both verses in Numbers 12:14–15
with zero textual redundancy (*ein mikra yoter*). -/
theorem both_readings_zero_verse_redundancy :
    tarfonVerseAssignment.noRedundantVerse ∧
    sagesVerseAssignment.noRedundantVerse := by
  decide

/-! ### Formal *Machloket* Records (Holding Both Readings Side by Side) -/

/-- The classical *machloket* on `(Keren, privateReshut)` liability (*Mishnah BK* 2:5). -/
def machloketKerenLiability : Machloket Liability :=
  { topic      := "Liability of an innocuous ox (shor tam) goring in the injured party's domain (reshut ha-nizak)"
  , authorityA := "Rabbi Tarfon"
  , readingA   := Liability.ofNatCapped (evaluateKVC tarfonMetaRule kerenPrivateCase)
  , authorityB := "The Sages (Chakhamim)"
  , readingB   := Liability.ofNatCapped (evaluateKVC sagesMetaRule kerenPrivateCase)
  , source     := { kind := .talmud
                  , ref  := "Mishnah Bava Kamma 2:5; Bavli Bava Kamma 25a"
                  , note := "R. Tarfon derives full damages (nezek shalem); Sages apply Dayo to cap at half damages (chatzi nezek)." }
  }

/-- The underlying meta-logical *machloket* on *Heikha d'Mifrich* (*BK* 25a [4]–[8]). -/
def machloketDayoMetaRule : Machloket Bool :=
  { topic      := "Whether Dayo applies even when it completely nullifies the Kal va-Chomer (Heikha d'Mifrich)"
  , authorityA := "Rabbi Tarfon (suspend Dayo when vacuous)"
  , readingA   := tarfonMetaRule
  , authorityB := "The Sages (enforce Dayo even when vacuous)"
  , readingB   := sagesMetaRule
  , source     := { kind := .talmud
                  , ref  := "Bavli Bava Kamma 25a [4]–[8]; Numbers 12:14–15"
                  , note := "Reduces the entire Bava Kamma 25a dispute to a single boolean meta-axiom." }
  }

theorem machloket_keren_values :
    machloketKerenLiability.readingA = .full ∧
    machloketKerenLiability.readingB = .half ∧
    machloketKerenLiability.readingA ≠ machloketKerenLiability.readingB := by
  decide

end Stage4


/-!
===============================================================================
## Stage 5: Extensions in *Bava Kamma* 25a & Final Halakhic Ruling
===============================================================================
Covers three capstone results completing *Bava Kamma* 25a:
1. **Escalation Invariance of *Dayo*:** Whether the *Shekhinah*'s rebuke is
   scaled to `14` days (*BK* 25a [3]), `20` days, or any arbitrarily large
   number `n ≥ 7`, *Dayo* clamps the conclusion rigidly to `7` days.
2. **Rav Pappa & Abaye on *Keri be-Zav* (*BK* 25a [9]–[12]):**
   Rav Pappa challenges the universality of *Dayo* from a Baraita deriving that
   a *zav*'s seminal emission imparts impurity by both contact (*maga*, `1`) and
   carrying (*massa*, `2`). Abaye resolves the challenge by showing that *maga*
   (`1`) is already established by Deuteronomy 23:11 (*"mikreh lailah"* does not
   exclude a *zav*), making *Dayo* **vacuous** (`1 ≤ 1`) — so our exact same
   `evaluateKVC` engine reconciles that Tanna with Rabbi Tarfon's meta-rule,
   while the Sages' meta-rule predicts Rabbi Eliezer's verdict (`maga` only, *BK* 25a [13])!
3. **Final Halakhic Ruling (*Pesak Halakha*):**
   Halakha follows the **Sages** (*Rambam, Hilchot Nizkei Mamon* 1:7 [1:6 in
   some printings] & 7:4; *Shulchan Aruch, Choshen Mishpat* 389:8–10, 398:1).
-/

section Stage5

/-- **Escalation Invariance Theorem:**
No matter how steeply an unbounded *Kal va-Chomer* escalates Miriam's quarantine
(`14` days in the Baraita of *BK* 25a [3], `20` days, or any `n ≥ 7`), Biblical
*Dayo* clamps the result to exactly `7` days. -/
theorem dayo_invariant_under_arbitrarily_large_escalation (escalatedDays : Nat)
    (h : fatherRebukeDays ≤ escalatedDays) :
    applyDayo escalatedDays fatherRebukeDays = 7 := by
  unfold applyDayo fatherRebukeDays at *
  omega

/-- Concrete instances for 14 days (Baraita, *BK* 25a [3]) and 20 days. -/
theorem miriam_fourteen_and_twenty_both_cap_at_seven :
    applyDayo 14 fatherRebukeDays = 7 ∧
    applyDayo 20 fatherRebukeDays = 7 := by
  decide

/-! ### Rav Pappa & Abaye's Stress-Test: *Keri be-Zav* (*BK* 25a [9]–[13]) -/

/-- Ritual impurity transmission tiers in *Bava Kamma* 25a [9]–[13]. -/
inductive TumahTransmission where
  | tahor -- 0: ritually pure
  | maga  -- 1: imparts impurity by contact (*maga*) only
  | massa -- 2: imparts impurity by both contact and carrying (*massa*)
  deriving DecidableEq, Repr

def TumahTransmission.toNat : TumahTransmission → Nat
  | .tahor => 0
  | .maga  => 1
  | .massa => 2

/-- Rav Pappa's initial hypothesis (*BK* 25a [9]–[11]):
if *maga* (`1`) were NOT already known for a *zav*'s emission (`priorBaseline = 0`),
then *Dayo* would be non-vacuous and would cap the *Kal va-Chomer* at `maga` (`1`). -/
def keriZavRavPappaHypothesis : KVCDerivation :=
  { label         := "Keri be-Zav (Rav Pappa hypothesis: maga not pre-known)"
  , priorBaseline := TumahTransmission.tahor.toNat -- 0
  , sourcePremise := TumahTransmission.maga.toNat  -- 1 (pure man's emission = maga)
  , rawConclusion := TumahTransmission.massa.toNat -- 2 (zav's spittle = massa)
  }

/-- Abaye's resolution (*BK* 25a [12]):
*"Midi 've-lo davar acher' ketiv?!"* — Deut 23:11 already establishes `maga` (`1`)
for a *zav*'s emission (`priorBaseline = 1`), rendering *Dayo* vacuous (*heikha de-mifrich*). -/
def keriZavAbayeResolution : KVCDerivation :=
  { label         := "Keri be-Zav (Abaye resolution: maga already known from Deut 23:11)"
  , priorBaseline := TumahTransmission.maga.toNat  -- 1
  , sourcePremise := TumahTransmission.maga.toNat  -- 1
  , rawConclusion := TumahTransmission.massa.toNat -- 2
  }

/--
**Theorem (`abaye_reconciles_keri_zav_with_tarfon` — *BK* 25a [9]–[13]):**
The exact same `evaluateKVC` engine from Stage 4 predicts the entire Rav Pappa
vs. Abaye exchange:
1. Under Rav Pappa's hypothesis, *Dayo* is non-vacuous and even R. Tarfon would cap at `maga (1)`.
2. Under Abaye's reading (Deut 23:11 already gives `maga = 1`), *Dayo* becomes vacuous:
   - R. Tarfon's meta-rule (`false`) yields `massa (2)` — matching the Tanna of *Kelim* 1:3!
   - The Sages' meta-rule (`true`) yields `maga (1)` — matching Rabbi Eliezer (*BK* 25a [13])!
-/
theorem abaye_reconciles_keri_zav_with_tarfon :
    keriZavRavPappaHypothesis.isDayoVacuous = false ∧
    evaluateKVC tarfonMetaRule keriZavRavPappaHypothesis = TumahTransmission.maga.toNat ∧
    keriZavAbayeResolution.isDayoVacuous = true ∧
    evaluateKVC tarfonMetaRule keriZavAbayeResolution = TumahTransmission.massa.toNat ∧
    evaluateKVC sagesMetaRule  keriZavAbayeResolution = TumahTransmission.maga.toNat := by
  decide

/-! ### Final Halakhic Ruling (*Pesak Halakha*) -/

/--
**Halakhic Ruling (*Pesak Halakha*):**
Codified halakha follows the **Sages** (`sagesMetaRule = true`): an innocuous ox
(*shor tam*) that gores in the injured party's private domain (*reshut ha-nizak*)
pays **half damages** (*chatzi nezek*), just as in the public domain.
- Rambam, *Mishneh Torah, Hilchot Nizkei Mamon* 1:7 (1:6 in some editions) & 7:4
- *Shulchan Aruch, Choshen Mishpat* 389:8–10, 398:1
-/
def halakhaKerenInPrivate : Liability :=
  Liability.ofNatCapped (evaluateKVC sagesMetaRule kerenPrivateCase)

theorem halakha_follows_sages_dayo :
    halakhaKerenInPrivate = .half ∧
    halakhaKerenInPrivate = machloketKerenLiability.readingB := by
  decide

end Stage5


/-!
===============================================================================
## Citation Catalog & Audit Verification
===============================================================================
-/

/-- Structured citation catalog for all five stages of *Bava Kamma* 25a. -/
def catalog : List Entry :=
  [ { id        := "BK25A-01"
      title     := "Stage 1: Rabbi Tarfon's First Kal va-Chomer (Keren mi-Keren)"
      bookPages := "Primary Sugya: Mishnah Bava Kamma 2:5"
      tier      := .halakhic
      summary   := "From `(ShenRegel, public) = 0`, `(ShenRegel, private) = 2`, and `(Keren, public) = 1`, double monotonicity (`bkMatrix_valid`) drives Rabbi Tarfon's initial inference of full damages (`tarfon_stage1_derives_full`)."
      sources   :=
        [ { kind := .torah,  ref := "Exodus 21:35; Exodus 22:4", note := "Biblical baselines for shor tam (half damages) and Shen/Regel in another's field (full damages)." }
        , { kind := .talmud, ref := "Mishnah Bava Kamma 2:5 (24b–25a)", note := "Opening Kal va-Chomer comparing Shen/Regel and Keren across public and private domains." }
        ] }
  , { id        := "BK25A-02"
      title     := "Stage 2: The Biblical Dayo Principle from Miriam's Quarantine"
      bookPages := "Primary Sugya: Bavli Bava Kamma 25a [2]–[3]"
      tier      := .deductive
      summary   := "Numbers 12:14–15 caps Miriam's Divine rebuke at 7 days rather than 14 (`miriam_dayo_caps_fourteen_to_seven`), establishing the general upper-bound theorem `dayo_caps_conclusion`, which caps `(Keren, private)` at half damages (`sages_stage2_caps_keren_at_half`)."
      sources   :=
        [ { kind := .torah,  ref := "Numbers 12:14–15", note := "'If her father spat in her face, would she not bear shame 7 days? Let her be shut out 7 days.'" }
        , { kind := .talmud, ref := "Bavli Bava Kamma 25a [2]–[3]", note := "Baraita deriving Biblical Dayo (Dayo de-Oraita) from 14 days vs. 7 days." }
        ] }
  , { id        := "BK25A-03"
      title     := "Stage 3: Rabbi Tarfon's Transposed & Incremental Counter-Move"
      bookPages := "Primary Sugya: Mishnah BK 2:5 & Bavli BK 25a [1], [5]"
      tier      := .deductive
      summary   := "Rabbi Tarfon both transposes the matrix (`keren_me_regel_transposition_split`) and reframes the Kal va-Chomer incrementally (`tarfonIncrementalDerivation`), deriving `+1` on top of existing `1` so that `1 + 1 = full (2)` while respecting incremental Dayo (`tarfon_incremental_respects_dayo`, `tarfon_incremental_achieves_full`)."
      sources   :=
        [ { kind := .talmud, ref := "Mishnah Bava Kamma 2:5; Bavli Bava Kamma 25a [1]", note := "'Ani lo adun Keren mi-Keren; ani adun Keren me-Regel.'" }
        , { kind := .talmud, ref := "Bavli Bava Kamma 25a [5]", note := "'Chatzi nezek ketiv; va-ata kal va-chomer ve-ayti chatzi nezek acharina, ve-na'aseh nezek shalem.'" }
        ] }
  , { id        := "BK25A-04"
      title     := "Stage 4: Heikha d'Mifrich & the Single Boolean Meta-Axiom Split"
      bookPages := "Primary Sugya: Bavli Bava Kamma 25a [4]–[8]"
      tier      := .interpretive
      summary   := "Proves both authorities agree on Miriam (`both_agree_on_miriam`), formalizes vacuity (`dayo_vacuous_on_keren_nonvacuous_on_miriam`), proves the entire dispute reduces to `applyDayoWhenVacuous : Bool` (`exact_meta_rule_characterizes_split`), establishes bounds (`kal_va_chomer_upper_and_lower_bounds`), and verifies zero verse redundancy on Numbers 12:14–15 (`both_readings_zero_verse_redundancy`)."
      sources   :=
        [ { kind := .torah,  ref := "Numbers 12:14–15", note := "Dual verses 'Tisager shivat yamim' and 'Va-tisager Miriam' interpreted without redundancy by both sides." }
        , { kind := .talmud, ref := "Bavli Bava Kamma 25a [4]–[8]", note := "Formal distinction between Heikha d'Mifrich (R. Tarfon) and Afilu Heikha d'Mifrich (Sages)." }
        ] }
  , { id        := "BK25A-05"
      title     := "Stage 5: Escalation Invariance, Keri be-Zav & Codified Halakha"
      bookPages := "Primary Sugya: Bavli Bava Kamma 25a [9]–[14]"
      tier      := .halakhic
      summary   := "Proves Dayo clamps any escalation ≥ 7 back to 7 (`dayo_invariant_under_arbitrarily_large_escalation`), validates the unified meta-rule engine on Rav Pappa vs. Abaye's keri be-zav challenge (`abaye_reconciles_keri_zav_with_tarfon`), and codifies the final halakhic ruling following the Sages (`halakha_follows_sages_dayo`)."
      sources   :=
        [ { kind := .torah,      ref := "Deuteronomy 23:11", note := "'Mikreh lailah' — Abaye's proof that contact impurity (maga) for a zav's emission is already pre-known." }
        , { kind := .talmud,     ref := "Bavli Bava Kamma 25a [9]–[14]; Mishnah Kelim 1:3", note := "Rav Pappa & Abaye on keri be-zav; R. Eliezer vs. R. Yehoshua vs. Tanna of Kelim 1:3." }
        , { kind := .commentary, ref := "Rambam, Hilchot Nizkei Mamon 1:7 (1:6 in some editions) & 7:4; Shulchan Aruch, Choshen Mishpat 389:8–10, 398:1", note := "Halakha follows the Sages' Dayo: a shor tam goring in reshut ha-nizak pays half damages." }
        ] }
  ]

/-- Verification that every catalog entry for *Bava Kamma* 25a is non-empty and properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by decide

end TorahAxioms.Sugyot.BavaKamma25a
