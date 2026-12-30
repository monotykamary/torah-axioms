import TorahAxioms.Kernel
import TorahAxioms.Part1.ReligionsAndOralLaw

/-!
# Talmudic Sugya: Babylonian Talmud, *Bava Metzia* 58b–59b
## The Oven of Akhnai (*Tanur shel Akhnai*), *Lo BaShamayim Hi*, and *Ona'at Devarim*

A line-by-line formalization of one of the most celebrated and morally searching
*sugyot* in the entire Babylonian Talmud (*Bava Metzia* 58b–59b; *Mishnah Kelim* 5:10).

## Why This Sugya Demands a Dual Formalization
Popular summaries often isolate the triumphant constitutional climax of *Bava Metzia* 59b
— Rabbi Joshua's declaration *"Lo BaShamayim Hi!"* ("It is not in Heaven!", Deut 30:12)
and God's smiling response *"Nitzchuni Banai!"* ("My children have defeated Me!") — from
the surrounding *sugya*.

Yet the Talmud deliberately embeds the Oven of Akhnai inside the tractate's harrowing
ethical discourse on ***Ona'at Devarim*** (verbal mistreatment and public humiliation,
Lev 25:17; *Bava Metzia* 58b–59b) and immediately follows God's smile with the tragedy of
Rabbi Eliezer's tears, the burning of his pure objects, Rabbi Akiva's compassionate
mediation in black garments, Rabban Gamliel's storm at sea, and Imma Shalom's warning:
*"All the gates of Heaven are apt to be locked, except the gates of ona'ah."*

This module formalizes **both** halves in full structural honesty:
- **Part A — The Underlying Halakhic Dispute (*Mishnah Kelim* 5:10; *BM* 59a–59b):**
  The physical geometry of `AkhnaiOven` (earthenware rings separated by sand, sealed by
  outer clay plaster), Rabbi Eliezer's structural-continuity reading (`pure` / *tahor*),
  the Sages' functional-unity reading (`impure` / *tamei*), and their `Machloket`.
- **Part B — The Four Miraculous Appeals, Oracle Independence & *"Nitzchuni Banai"* (*BM* 59b):**
  The carob tree (100/400 cubits), the reversed water stream, the leaning study-hall
  walls (honoring both R. Joshua and R. Eliezer), and the *Bat Kol* (Heavenly Voice);
  proof of `oracle_independence` and `god_smiles_constitutional_soundness`, resolving
  the apparent paradox of "defeating God" via higher-order constitutional fidelity.
- **Part C — The Ethical Counter-Balance: *Ona'at Devarim* & *Sha'arei Dema'ot* (*BM* 58b–59b):**
  Dual evaluation of legal validity vs. ethical conduct; proofs of
  `legal_victory_does_not_imply_ethical_blamelessness`, `gates_of_tears_always_open`,
  and `r_akiva_gentle_protocol_minimizes_harm`.
- **Part D — Constitutional Boundary Check (`ReligionsAndOralLaw` Bridge):**
  Proof of `majority_bounded_by_torah_text`, demonstrating that *Acharei Rabbim LeHatot*
  (Exod 23:2) operates strictly inside the immutable core Sinai Torah framework.
-/

namespace TorahAxioms.Sugyot.BavaMetzia59b

open TorahAxioms
open TorahAxioms.Part1.ReligionsAndOralLaw

/-! ============================================================================
## Part A: The Underlying Halakhic Dispute (*Mishnah Kelim* 5:10; *BM* 59a–59b)
============================================================================ -/

/--
Ritual purity susceptibility status of an earthenware oven (*Lev* 11:33–35;
*Mishnah Kelim* 5:10):
- `pure` (*tahor*): not legally a unified earthenware vessel, hence insusceptible to *tum'ah*.
- `impure` (*tamei*): legally a complete earthenware vessel, hence susceptible to *tum'ah*.
-/
inductive PurityStatus where
  | pure    -- Tahor (R. Eliezer: "metaher")
  | impure  -- Tamei (Sages: "metam'in")
  deriving DecidableEq, Repr

/--
Physical geometry of an earthenware oven as analyzed in *Mishnah Kelim* 5:10
(*"Chatakho chulyot ve-natan chol bein chulya le-chulya"*) and *Bava Metzia* 59a–59b:
- `ringCount`: number of earthenware rings/coils (*chulyot*) cut widthwise.
- `sandBetweenRings`: whether sand (*chol*) separates each pair of rings.
- `outerPlasterShell`: whether an exterior layer of clay plaster (*tiach*) binds the rings
  into a working oven.
- `plasterStandsAlone`: whether the outer clay plaster could stand as a self-supporting
  vessel on its own (cf. the Arabian vat / Oven of Ben Dinai in *Mishnah Kelim* 5:10).
-/
structure AkhnaiOven where
  ringCount          : Nat
  sandBetweenRings   : Bool
  outerPlasterShell  : Bool
  plasterStandsAlone : Bool
  deriving DecidableEq, Repr

/--
The canonical **Oven of Akhnai** (*Tanur shel Akhnai*, *Mishnah Kelim* 5:10; *BM* 59b):
cut into coiled rings with sand inserted between every pair of rings and plastered on
the exterior so it bakes as an oven, though the plaster shell alone does not stand
independently. Rav Yehuda in the name of Shmuel (*BM* 59b) adds the homiletic etymology:
the Sages surrounded it with legal arguments like a coiled snake (*akhna*) and declared
it susceptible to impurity.
-/
def theOvenOfAkhnai : AkhnaiOven :=
  { ringCount          := 5
    sandBetweenRings   := true
    outerPlasterShell  := true
    plasterStandsAlone := false }

/-- Baseline Case 1: An uncut, single-piece earthenware oven (unanimously `impure`). -/
def intactEarthenwareOven : AkhnaiOven :=
  { ringCount          := 1
    sandBetweenRings   := false
    outerPlasterShell  := true
    plasterStandsAlone := true }

/-- Baseline Case 2: Separated rings with sand and no outer plaster (unanimously `pure`). -/
def unplasteredShards : AkhnaiOven :=
  { ringCount          := 5
    sandBetweenRings   := true
    outerPlasterShell  := false
    plasterStandsAlone := false }

/--
**Rabbi Eliezer ben Hyrcanus's Reading (*metaher*):**
Legal susceptibility requires unbroken *structural continuity* of the earthenware body.
When an oven is cut into multiple segments (`ringCount > 1`) separated by sand
(`sandBetweenRings = true`), the sand breaks vessel continuity—so unless the outer
plaster can stand on its own as an independent vessel (`plasterStandsAlone = true`),
the oven remains legally broken pieces (`pure`).
-/
def rEliezerReading (oven : AkhnaiOven) : PurityStatus :=
  if oven.ringCount == 0 then .pure
  else if oven.ringCount > 1 && oven.sandBetweenRings then
    if oven.plasterStandsAlone then .impure else .pure
  else if oven.outerPlasterShell || oven.ringCount == 1 then .impure
  else .pure

/--
**The Sages' Reading (*Chakhamim*, *metam'in*):**
Legal susceptibility follows *functional vessel unity*. Even when rings are separated
internally by sand, an exterior plaster shell (`outerPlasterShell = true`) binds the
structure into a complete, working oven (`impure`). Only when there is neither an
unbroken body nor a binding outer plaster shell is it `pure`.
-/
def sagesReading (oven : AkhnaiOven) : PurityStatus :=
  if oven.ringCount == 0 then .pure
  else if oven.outerPlasterShell || (oven.ringCount == 1 && !oven.sandBetweenRings) then .impure
  else .pure

/--
**Theorem (`akhnai_readings_diverge`):**
On the Oven of Akhnai, Rabbi Eliezer rules `pure` (*tahor*) and the Sages rule
`impure` (*tamei*), producing a genuine legal *machloket*.
-/
theorem akhnai_readings_diverge :
    rEliezerReading theOvenOfAkhnai = .pure ∧
    sagesReading theOvenOfAkhnai = .impure ∧
    rEliezerReading theOvenOfAkhnai ≠ sagesReading theOvenOfAkhnai := by
  decide

/--
**Theorem (`baseline_consensus_before_machloket`):**
Rabbi Eliezer and the Sages agree completely on standard intact ovens (`impure`) and
unplastered broken rings (`pure`). Their dispute is not arbitrary; it isolates the
exact conceptual boundary between structural continuity and functional unity.
-/
theorem baseline_consensus_before_machloket :
    rEliezerReading intactEarthenwareOven = sagesReading intactEarthenwareOven ∧
    rEliezerReading intactEarthenwareOven = .impure ∧
    rEliezerReading unplasteredShards = sagesReading unplasteredShards ∧
    rEliezerReading unplasteredShards = .pure := by
  decide

/--
**Theorem (`sand_separation_is_exact_pivot`):**
For any multi-ring plastered oven whose plaster cannot stand independently
(`ringCount > 1`, `outerPlasterShell = true`, `plasterStandsAlone = false`),
Rabbi Eliezer and the Sages diverge *if and only if* sand separates the rings
(*"chol bein chulya le-chulya"*).
-/
theorem sand_separation_is_exact_pivot (o : AkhnaiOven)
    (hRings : o.ringCount > 1)
    (hPlaster : o.outerPlasterShell = true)
    (hNoStand : o.plasterStandsAlone = false) :
    rEliezerReading o ≠ sagesReading o ↔ o.sandBetweenRings = true := by
  have hNe0 : (o.ringCount == 0) = false := by
    cases h : o.ringCount with
    | zero => omega
    | succ _ => rfl
  have hGt1 : decide (o.ringCount > 1) = true := decide_eq_true hRings
  cases hSand : o.sandBetweenRings <;>
    simp [rEliezerReading, sagesReading, hNe0, hGt1, hPlaster, hNoStand, hSand]

/--
The principled *Machloket* of the Oven of Akhnai, packaged respectfully in
`TorahAxioms.Machloket` holding both legal philosophies side by side.
-/
def akhnaiMachloket : Machloket PurityStatus :=
  { topic      := "Ritual impurity susceptibility of the segmented, sand-separated, plastered Oven of Akhnai"
    authorityA := "Rabbi Eliezer ben Hyrcanus (structural earthenware continuity)"
    readingA   := rEliezerReading theOvenOfAkhnai
    authorityB := "The Sages / Chakhamim (functional vessel unity via outer plaster)"
    readingB   := sagesReading theOvenOfAkhnai
    source     := { kind := .talmud
                    ref  := "Mishnah Kelim 5:10; Babylonian Talmud, Bava Metzia 59a-59b"
                    note := "R. Eliezer deems it pure (metaher); the Sages surround it with arguments like a coiled snake (akhna) and deem it impure (metam'in)" } }


/-! ============================================================================
## Part B: The Four Miraculous Appeals, Oracle Independence & *Nitzchuni Banai*
============================================================================ -/

/--
The four miraculous/heavenly appeals invoked by Rabbi Eliezer in *Bava Metzia* 59b
after offering "all the answers in the world" (*kol teshuvot she-ba'olam*):
1. `carobTreeUprooted`: the carob tree uprooted 100 cubits (some say 400 cubits).
2. `streamReversed`: the water stream (*amat ha-mayim*) flowed backward.
3. `studyHallWallsLeaned`: the walls of the *Beit Midrash* leaned inward to fall.
4. `batKolEndorsesEliezer`: a Heavenly Voice (*Bat Kol*) declared: *"Why do you
   differ with Rabbi Eliezer, for the halakha agrees with him in every place?"*
-/
structure MiracleOracle where
  carobTreeUprooted     : Bool
  streamReversed        : Bool
  studyHallWallsLeaned  : Bool
  batKolEndorsesEliezer : Bool
  deriving DecidableEq, Repr

/-- The exact miraculous state recorded in *Bava Metzia* 59b: all four signals fire. -/
def allMiraclesForEliezer : MiracleOracle :=
  { carobTreeUprooted     := true
    streamReversed        := true
    studyHallWallsLeaned  := true
    batKolEndorsesEliezer := true }

/-- Baseline oracle with no miraculous intervention. -/
def noMiracles : MiracleOracle :=
  { carobTreeUprooted     := false
    streamReversed        := false
    studyHallWallsLeaned  := false
    batKolEndorsesEliezer := false }

/--
Posture of the Study Hall (*Beit Midrash*) walls in *Bava Metzia* 59b:
When Rabbi Joshua rebuked the leaning walls (*"When Torah scholars contend with
one another in halakha, what business is it of yours?"*), the walls did NOT fall
out of deference to Rabbi Joshua, and did NOT straighten out of deference to
Rabbi Eliezer—they remained suspended leaning (*matin ve-omdim*).
-/
inductive WallPosture where
  | upright    -- Straightened (would dismiss deference to R. Eliezer)
  | leaning    -- Suspended leaning: honors BOTH R. Joshua and R. Eliezer
  | collapsed  -- Fallen (would dismiss deference to R. Joshua)
  deriving DecidableEq, Repr

def studyHallWallState (oracle : MiracleOracle) (rJoshuaRebuked : Bool) : WallPosture :=
  if !oracle.studyHallWallsLeaned then .upright
  else if rJoshuaRebuked then .leaning
  else .collapsed

/--
**Theorem (`walls_honor_both_scholars`):**
When the walls lean at Rabbi Eliezer's appeal and Rabbi Joshua rebukes them,
their resulting posture is `.leaning`—neither `.collapsed` (honoring R. Joshua)
nor `.upright` (honoring R. Eliezer). Halakhic authority preserves mutual reverence
even amid sharp dispute.
-/
theorem walls_honor_both_scholars :
    studyHallWallState allMiraclesForEliezer true = .leaning ∧
    studyHallWallState allMiraclesForEliezer true ≠ .collapsed ∧
    studyHallWallState allMiraclesForEliezer true ≠ .upright := by
  decide

/-- Vote tally of an authorized halakhic court on a purity dispute. -/
structure CourtVotes where
  forPure   : Nat  -- Scholars siding with R. Eliezer's reading (tahor)
  forImpure : Nat  -- Scholars siding with the Sages' reading (tamei)
  deriving DecidableEq, Repr

/-- Possible outcomes of a binary halakhic court deliberation. -/
inductive CourtVerdict where
  | pure
  | impure
  | tie
  deriving DecidableEq, Repr

/--
Majority-rule adjudication encoded by *Exodus* 23:2 (*Acharei Rabbim LeHatot*):
strict majority decides the law; equal counts produce an unresolved tie.
-/
def majorityVerdict (votes : CourtVotes) : CourtVerdict :=
  if votes.forPure > votes.forImpure then .pure
  else if votes.forImpure > votes.forPure then .impure
  else .tie

/--
Constitutional structure of a **Halakhic Court** grounded in the two verses cited
by Rabbi Joshua and Rabbi Jeremiah (*R. Yirmeya*) in *Bava Metzia* 59b:
- `loBaShamayimHi`: *Deuteronomy* 30:12 (*"It is not in Heaven"* — Torah was already
  given at Mount Sinai; halakha is not adjudicated by prophetic or miraculous overrides).
- `achareiRabbimLeHatot`: *Exodus* 23:2 (*"Incline after the majority"*).
-/
structure HalakhicCourt where
  loBaShamayimHi       : Bool
  achareiRabbimLeHatot : Bool
  deriving DecidableEq, Repr

/-- The canonical Sinai-grounded court of Yavne (*BM* 59b). -/
def sinaiHalakhicCourt : HalakhicCourt :=
  { loBaShamayimHi       := true
    achareiRabbimLeHatot := true }

/--
Decision function for any `HalakhicCourt`:
- Under `loBaShamayimHi = true` and `achareiRabbimLeHatot = true`, the court rules
  strictly by `majorityVerdict votes`, ignoring miraculous/heavenly signals.
- Otherwise (a hypothetical miracle-driven tribunal), a *Bat Kol* overrides the votes.
-/
def courtDecision (court : HalakhicCourt) (votes : CourtVotes)
    (oracle : MiracleOracle) : CourtVerdict :=
  if court.loBaShamayimHi && court.achareiRabbimLeHatot then
    majorityVerdict votes
  else if oracle.batKolEndorsesEliezer then
    .pure
  else
    majorityVerdict votes

/-- Ruling of the canonical Sinai-grounded `HalakhicCourt`. -/
def courtVerdict (votes : CourtVotes) (oracle : MiracleOracle) : CourtVerdict :=
  courtDecision sinaiHalakhicCourt votes oracle

/--
**Theorem (`oracle_independence`):**
Core constitutional invariant of *Bava Metzia* 59b (*Lo BaShamayim Hi* + *Acharei
Rabbim LeHatot*): for EVERY vote distribution `votes` and EVERY possible
`MiracleOracle`—even when the carob tree flies 400 cubits, the stream reverses,
the walls lean, and a *Bat Kol* proclaims from Heaven—the court's verdict depends
**strictly** on the Torah-grounded majority vote.
-/
theorem oracle_independence (votes : CourtVotes) (oracle : MiracleOracle) :
    courtVerdict votes oracle = majorityVerdict votes := by
  rfl

/--
**Theorem (`oracle_invariance_across_all_miracles`):**
Any two miraculous oracle states `o₁` and `o₂` induce the exact same halakhic
verdict from the Sinai court.
-/
theorem oracle_invariance_across_all_miracles (votes : CourtVotes)
    (o₁ o₂ : MiracleOracle) :
    courtVerdict votes o₁ = courtVerdict votes o₂ := by
  rfl

/--
**Theorem (`sages_majority_prevails_against_all_four_miracles`):**
Whenever the Sages hold a strict majority (`votes.forImpure > votes.forPure`),
their ruling (`impure`) stands even against `allMiraclesForEliezer`.
-/
theorem sages_majority_prevails_against_all_four_miracles (votes : CourtVotes)
    (hMaj : votes.forImpure > votes.forPure) :
    courtVerdict votes allMiraclesForEliezer = .impure := by
  have hNotPure : ¬ (votes.forPure > votes.forImpure) := by omega
  simp [courtVerdict, courtDecision, sinaiHalakhicCourt, majorityVerdict, hNotPure, hMaj]

/-- Representative Yavne Sanhedrin tally (R. Eliezer = 1 vs. 70 Sages). -/
def yavneAkhnaiVotes : CourtVotes :=
  { forPure := 1, forImpure := 70 }

theorem yavne_court_rules_impure_despite_all_miracles :
    courtVerdict yavneAkhnaiVotes allMiraclesForEliezer = .impure := by
  decide

/-! ### *"Nitzchuni Banai!"* — Resolving the Paradox of "Defeating God" (*BM* 59b) -/

/--
Higher-order constitutional specification authored by the Lawgiver at Mount Sinai
(Rabbi Jeremiah's explanation on *BM* 59b):
*"Since the Torah was already given at Mount Sinai, we pay no heed to a Heavenly
Voice, because You already wrote at Mount Sinai in the Torah: 'Incline after the
majority' (Exod 23:2)."*
-/
structure SinaiConstitution where
  torahGivenAtSinai   : Bool -- Deut 30:12: Torah already entrusted to human courts
  majorityRuleEncoded : Bool -- Exod 23:2: Acharei Rabbim LeHatot
  batKolOverridesLaw  : Bool -- False: Bat Kol does not override Sinai statutory procedure
  deriving DecidableEq, Repr

/-- The actual Sinai Torah constitution as articulated by R. Joshua and R. Jeremiah. -/
def sinaiConstitution : SinaiConstitution :=
  { torahGivenAtSinai   := true
    majorityRuleEncoded := true
    batKolOverridesLaw  := false }

/--
Checks whether a court's verdict `v` faithfully **obeys the Lawgiver's constitution**.
When the Lawgiver has encoded `torahGivenAtSinai = true`, `majorityRuleEncoded = true`,
and `batKolOverridesLaw = false`, obeying the Lawgiver means matching `majorityVerdict`
rather than capitulating to an ad hoc `batKolEndorsesEliezer`.
-/
def obeysConstitution (const : SinaiConstitution) (votes : CourtVotes)
    (oracle : MiracleOracle) (v : CourtVerdict) : Bool :=
  if const.torahGivenAtSinai && const.majorityRuleEncoded && !const.batKolOverridesLaw then
    v == majorityVerdict votes
  else if oracle.batKolEndorsesEliezer then
    v == .pure
  else
    v == majorityVerdict votes

/-- True when a verdict opposes an active *Bat Kol* endorsement of R. Eliezer. -/
def opposesBatKol (oracle : MiracleOracle) (v : CourtVerdict) : Bool :=
  oracle.batKolEndorsesEliezer && (v != .pure)

/--
**Theorem (`god_smiles_constitutional_soundness` — *"Nitzchuni Banai!"*, *BM* 59b):**
When Rabbi Natan asked Elijah the Prophet what the Holy One, Blessed be He, did at
the moment Rabbi Joshua declared *"Lo BaShamayim Hi!"*, Elijah answered:
*"He smiled and said: 'My children have defeated Me! My children have defeated Me!'"*

Formally, whenever the majority votes `impure` (`votes.forImpure > votes.forPure`)
and the *Bat Kol* endorses R. Eliezer (`allMiraclesForEliezer`):
1. The court's verdict **opposes the ad hoc *Bat Kol*** (`opposesBatKol = true`);
2. **Yet** the court's verdict **strictly obeys the Lawgiver's higher-order Sinai
   Constitution** (`obeysConstitution = true`); AND
3. Capitulating to the *Bat Kol* (`v = .pure`) would actually **violate** the
   Lawgiver's own Sinai Constitution (`obeysConstitution ... .pure = false`).

The apparent paradox of "defeating God" dissolves completely: citing God's own
Sinai constitution to resist a miraculous override is the highest form of obedience!
-/
theorem god_smiles_constitutional_soundness (votes : CourtVotes)
    (hMaj : votes.forImpure > votes.forPure) :
    let v := courtVerdict votes allMiraclesForEliezer
    opposesBatKol allMiraclesForEliezer v = true ∧
    obeysConstitution sinaiConstitution votes allMiraclesForEliezer v = true ∧
    obeysConstitution sinaiConstitution votes allMiraclesForEliezer .pure = false := by
  have hV : courtVerdict votes allMiraclesForEliezer = .impure :=
    sages_majority_prevails_against_all_four_miracles votes hMaj
  have hMajV : majorityVerdict votes = .impure := by
    rw [← oracle_independence votes allMiraclesForEliezer]
    exact hV
  dsimp only
  rw [hV]
  simp [hMajV, opposesBatKol, allMiraclesForEliezer, obeysConstitution, sinaiConstitution]


/-! ============================================================================
## Part C: The Ethical Counter-Balance — *Ona'at Devarim* & *Sha'arei Dema'ot*
   (*Bava Metzia* 58b–59b)
============================================================================ -/

/--
Two categories of exploitation (*ona'ah*) contrasted on *Bava Metzia* 58b:
- `monetary` (*ona'at mammon*, Lev 25:14): overcharging/underpaying in commerce.
- `verbal` (*ona'at devarim*, Lev 25:17): verbal mistreatment, wounding words, or shaming.
-/
inductive ExploitationKind where
  | monetary
  | verbal
  deriving DecidableEq, Repr

/--
The three Talmudic gravity criteria from *Bava Metzia* 58b showing why *ona'at devarim*
is strictly graver than *ona'at mammon*:
1. **R. Yochanan in the name of R. Shimon ben Yochai**: Lev 25:17 adds *"and you shall
   fear your God"* (*ve-yareta me-Elokekha*) because intent is hidden in the heart.
2. **R. Elazar**: verbal harm strikes the person's body/dignity (*be-gufo*), not merely
   property (*be-mamono*).
3. **R. Shmuel bar Nachmani**: monetary harm can be repaid (*nitan le-hishavon*), whereas
   humiliation cannot be undone (*lo nitan le-hishavon*).
-/
structure ExploitationGravity where
  kind                   : ExploitationKind
  invokesFearOfGod       : Bool
  harmsPersonNotProperty : Bool
  irreversibleByMoney    : Bool
  deriving DecidableEq, Repr

def gravityOf : ExploitationKind → ExploitationGravity
  | .monetary =>
      { kind                   := .monetary
        invokesFearOfGod       := false
        harmsPersonNotProperty := false
        irreversibleByMoney    := false }
  | .verbal =>
      { kind                   := .verbal
        invokesFearOfGod       := true
        harmsPersonNotProperty := true
        irreversibleByMoney    := true }

def ExploitationGravity.score (g : ExploitationGravity) : Nat :=
  (if g.invokesFearOfGod then 1 else 0) +
  (if g.harmsPersonNotProperty then 1 else 0) +
  (if g.irreversibleByMoney then 1 else 0)

/--
**Theorem (`onaat_devarim_graver_than_mammon` — *Bava Metzia* 58b):**
Verbal mistreatment strictly outweighs monetary exploitation across all three
Talmudic gravity axes and is irreversible by financial restitution.
-/
theorem onaat_devarim_graver_than_mammon :
    (gravityOf .verbal).score > (gravityOf .monetary).score ∧
    (gravityOf .verbal).irreversibleByMoney = true ∧
    (gravityOf .monetary).irreversibleByMoney = false := by
  decide

/-! ### The Gates of Prayer vs. The Gates of Tears (*BM* 59a–59b) -/

/-- Historical Temple eras distinguished by Rabbi Elazar on *Bava Metzia* 59a. -/
inductive HistoricalEra where
  | templeStanding        -- Beit HaMikdash standing
  | postTempleDestruction -- Since the day the Temple was destroyed (*mi-yom she-nechrav*)
  deriving DecidableEq, Repr

/-- Three heavenly gates discussed on *Bava Metzia* 59a and 59b. -/
inductive HeavenlyGate where
  | generalPrayer     -- Sha'arei Tefillah (Lam 3:8)
  | tearsOfTheWounded -- Sha'arei Dema'ot (Ps 39:13; R. Elazar, BM 59a)
  | verbalHarmOnaah   -- Sha'arei Ona'ah (Amos 7:7; Rav Chisda, BM 59a; Imma Shalom, BM 59b)
  deriving DecidableEq, Repr

/--
Whether a given heavenly gate stands open in a given historical era (*BM* 59a–59b):
- General prayer gates were constricted after the Temple's destruction (*Lam* 3:8).
- The gates of tears (*sha'arei dema'ot*, *Ps* 39:13) were **never locked**.
- The gates of verbal mistreatment (*sha'arei ona'ah*, *Amos* 7:7; Imma Shalom's family
  tradition from the house of Rabban Gamliel the Elder) are **never locked**.
-/
def gateOpen (era : HistoricalEra) (gate : HeavenlyGate) : Bool :=
  match gate with
  | .generalPrayer     => match era with
                          | .templeStanding        => true
                          | .postTempleDestruction => false
  | .tearsOfTheWounded => true
  | .verbalHarmOnaah   => true

/-- Convenience predicate checking specifically whether the Gates of Tears stand open. -/
def gatesOfTearsOpen (era : HistoricalEra) : Bool :=
  gateOpen era .tearsOfTheWounded

/--
**Theorem (`gates_of_tears_always_open` — *BM* 59a–59b):**
Across *every* historical era—both while the Temple stood and after its destruction—
the Gates of Tears (*sha'arei dema'ot*) and the Gates of Verbal Mistreatment
(*sha'arei ona'ah*) remain unconditionally open.
-/
theorem gates_of_tears_always_open (era : HistoricalEra) :
    gatesOfTearsOpen era = true ∧
    gateOpen era .verbalHarmOnaah = true := by
  cases era <;> decide

/--
**Theorem (`post_temple_gates_asymmetry` — *BM* 59a):**
In the post-Temple era, even though the gates of general prayer were locked
(*Lam* 3:8), the gates of tears (*Ps* 39:13) and of *ona'ah* (*Amos* 7:7) remain open.
-/
theorem post_temple_gates_asymmetry :
    gateOpen .postTempleDestruction .generalPrayer = false ∧
    gatesOfTearsOpen .postTempleDestruction = true ∧
    gateOpen .postTempleDestruction .verbalHarmOnaah = true := by
  decide

/-! ### Dual Evaluation: Legal Validity vs. Ethical Conduct (*BM* 59b) -/

/--
How a court or community communicates a legal defeat to a dissenting scholar:
- `respectfulInclusion`: majority rules, yet the minority scholar is honored in full
  fellowship (cf. Beit Hillel citing Beit Shammai first, *Eruvin* 13b).
- `rAkivaGentleMourning`: Rabbi Akiva's compassionate protocol in *BM* 59b—wearing
  black garments, sitting four cubits away in mourning, and using the gentle euphemism
  *"My teacher, it seems to me that your colleagues are distancing themselves from you."*
- `harshPublicShaming`: sending a callous messenger (*adam she-eino hagun*) to proclaim
  ostracism bluntly—which R. Akiva feared would *"destroy the entire world."*
-/
inductive DissentDeliveryProtocol where
  | respectfulInclusion
  | rAkivaGentleMourning
  | harshPublicShaming
  deriving DecidableEq, Repr

/-- Relative cruelty / interpersonal harm level of the delivery protocol itself. -/
def protocolHarmLevel : DissentDeliveryProtocol → Nat
  | .respectfulInclusion  => 0
  | .rAkivaGentleMourning => 1
  | .harshPublicShaming   => 3

/--
Complete dual-axis record of a halakhic controversy, tracking BOTH its constitutional
legality AND its interpersonal ethical conduct:
- `legalCorrect`: did the court decide validly under *Deut* 30:12 + *Exod* 23:2?
- `pureIntentForUnity`: did leadership act for institutional unity rather than ego?
  (Rabban Gamliel's prayer at sea: *"Neither for my honor nor for my father's house,
  but for Your honor, so that disputes will not proliferate in Israel."*)
- `burnedObjectsPublicly`: did they gather and burn the minority's pure items (*tehorot*)?
- `ostracizedMinority`: did they vote to excommunicate (*niddui* / *berakhuhu*) him?
- `deliveryProtocol`: how the ruling was communicated to the minority scholar.
-/
structure ControversyOutcome where
  legalCorrect          : Bool
  pureIntentForUnity    : Bool
  burnedObjectsPublicly : Bool
  ostracizedMinority    : Bool
  deliveryProtocol      : DissentDeliveryProtocol
  deriving DecidableEq, Repr

/--
Whether the controversy inflicted *ona'at devarim* / public humiliation upon the
dissenting scholar (burning his pure items, ostracizing him, or harsh shaming).
-/
def inflictedHumiliation (c : ControversyOutcome) : Bool :=
  c.burnedObjectsPublicly || c.ostracizedMinority ||
  (c.deliveryProtocol == .harshPublicShaming)

/-- Ethical blamelessness holds iff no humiliation / *ona'at devarim* was inflicted. -/
def ethicalBlamelessness (c : ControversyOutcome) : Bool :=
  !inflictedHumiliation c

/-- Quantitative ethical harm score combining public burning, ostracism, and delivery tone. -/
def totalEthicalHarm (c : ControversyOutcome) : Nat :=
  (if c.burnedObjectsPublicly then 2 else 0) +
  (if c.ostracizedMinority then 1 else 0) +
  protocolHarmLevel c.deliveryProtocol

/--
Whether the controversy activates the unsealed *Sha'arei Dema'ot* / *Sha'arei Ona'ah*
response in a given historical era (*BM* 59a–59b).
-/
def triggersGatesOfTears (era : HistoricalEra) (c : ControversyOutcome) : Bool :=
  inflictedHumiliation c && gatesOfTearsOpen era

/--
**Witness 1 (`bavaMetzia59bActualOutcome`):**
The exact historical/textual outcome of *Bava Metzia* 59b:
- Legally 100% sound (`legalCorrect = true`, endorsed by *"Nitzchuni Banai!"*),
- Driven by sincere institutional concern (`pureIntentForUnity = true`, Rabban Gamliel's
  sea prayer that calmed the raging wave),
- Yet marred by burning R. Eliezer's *tehorot* and ostracizing him, mitigated in delivery
  only by Rabbi Akiva's compassionate black-garment protocol (`rAkivaGentleMourning`).
-/
def bavaMetzia59bActualOutcome : ControversyOutcome :=
  { legalCorrect          := true
    pureIntentForUnity    := true
    burnedObjectsPublicly := true
    ostracizedMinority    := true
    deliveryProtocol      := .rAkivaGentleMourning }

/--
**Witness 2 (`harshCallousCounterfactual`):**
The counterfactual disaster Rabbi Akiva stepped forward to prevent (*BM* 59b):
sending a callous, unseemly person (*adam she-eino hagun*) to announce the ban bluntly.
-/
def harshCallousCounterfactual : ControversyOutcome :=
  { bavaMetzia59bActualOutcome with deliveryProtocol := .harshPublicShaming }

/--
**Witness 3 (`respectfulMajorityDissent`):**
An ethically blameless controversy: majority law is established firmly (`legalCorrect = true`)
with pure intent (`pureIntentForUnity = true`), yet without public burning, ostracism,
or shaming (`respectfulInclusion`).
-/
def respectfulMajorityDissent : ControversyOutcome :=
  { legalCorrect          := true
    pureIntentForUnity    := true
    burnedObjectsPublicly := false
    ostracizedMinority    := false
    deliveryProtocol      := .respectfulInclusion }

/--
**Theorem (`legal_victory_does_not_imply_ethical_blamelessness`):**
The central moral thesis of *Bava Metzia* 58b–59b:
Constructively witnessed by `bavaMetzia59bActualOutcome`, a court can be **completely
legally correct** under *Lo BaShamayim Hi* (`legalCorrect = true`) and STILL inflict
humiliation (`inflictedHumiliation = true`), fail ethical blamelessness
(`ethicalBlamelessness = false`), and trigger the ever-open Gates of Tears
(`triggersGatesOfTears era = true`) in every historical era!
-/
theorem legal_victory_does_not_imply_ethical_blamelessness :
    ∃ c : ControversyOutcome,
      c.legalCorrect = true ∧
      inflictedHumiliation c = true ∧
      ethicalBlamelessness c = false ∧
      (∀ era : HistoricalEra, triggersGatesOfTears era c = true) := by
  refine ⟨bavaMetzia59bActualOutcome, rfl, rfl, rfl, ?_⟩
  intro era
  cases era <;> decide

/--
**Theorem (`pure_intent_does_not_erase_onaah` — Rabban Gamliel & Imma Shalom, *BM* 59b):**
Even when leadership acts with completely pure institutional intent (`pureIntentForUnity = true`,
calming the storm at sea), inflicting humiliation upon a colleague STILL leaves the
Gates of *Ona'ah* and Tears open—explaining Imma Shalom's tragic warning to Rabbi Eliezer
when the shofar announced Rabban Gamliel's passing.
-/
theorem pure_intent_does_not_erase_onaah (era : HistoricalEra) :
    bavaMetzia59bActualOutcome.legalCorrect = true ∧
    bavaMetzia59bActualOutcome.pureIntentForUnity = true ∧
    triggersGatesOfTears era bavaMetzia59bActualOutcome = true := by
  cases era <;> decide

/--
**Theorem (`r_akiva_gentle_protocol_minimizes_harm` — *BM* 59b):**
1. **Universal harm-reduction:** For *any* controversy state `(legal, intent, burned,
   ostracized)`, Rabbi Akiva's gentle mourning protocol (`rAkivaGentleMourning`)
   strictly reduces `totalEthicalHarm` compared to harsh callous delivery
   (`harshPublicShaming`).
2. **Full strict ordering on the Akhnai scenarios:**
   `respectfulMajorityDissent` (0 harm, ethically blameless) `<`
   `bavaMetzia59bActualOutcome` (R. Akiva's mitigation, harm 4) `<`
   `harshCallousCounterfactual` (unmitigated callous shaming, harm 6).
-/
theorem r_akiva_gentle_protocol_minimizes_harm
    (legal intent burned ostracized : Bool) :
    let withAkiva : ControversyOutcome :=
      { legalCorrect          := legal
        pureIntentForUnity    := intent
        burnedObjectsPublicly := burned
        ostracizedMinority    := ostracized
        deliveryProtocol      := .rAkivaGentleMourning }
    let withHarsh : ControversyOutcome :=
      { legalCorrect          := legal
        pureIntentForUnity    := intent
        burnedObjectsPublicly := burned
        ostracizedMinority    := ostracized
        deliveryProtocol      := .harshPublicShaming }
    totalEthicalHarm withAkiva < totalEthicalHarm withHarsh ∧
    totalEthicalHarm respectfulMajorityDissent < totalEthicalHarm bavaMetzia59bActualOutcome ∧
    totalEthicalHarm bavaMetzia59bActualOutcome < totalEthicalHarm harshCallousCounterfactual ∧
    ethicalBlamelessness respectfulMajorityDissent = true := by
  cases burned <;> cases ostracized <;>
    simp [totalEthicalHarm, protocolHarmLevel, respectfulMajorityDissent,
          bavaMetzia59bActualOutcome, harshCallousCounterfactual,
          ethicalBlamelessness, inflictedHumiliation]

/--
**Theorem (`legal_and_ethical_axes_are_orthogonal`):**
All four combinations of `(legalCorrect, ethicalBlamelessness)` are realizable:
legal validity and interpersonal ethical integrity are independent obligations,
and the Torah demands both simultaneously.
-/
theorem legal_and_ethical_axes_are_orthogonal :
    ∀ (leg eth : Bool), ∃ c : ControversyOutcome,
      c.legalCorrect = leg ∧ ethicalBlamelessness c = eth := by
  intro leg eth
  cases leg <;> cases eth
  · exact ⟨{ legalCorrect := false, pureIntentForUnity := false,
             burnedObjectsPublicly := true, ostracizedMinority := true,
             deliveryProtocol := .harshPublicShaming }, rfl, rfl⟩
  · exact ⟨{ legalCorrect := false, pureIntentForUnity := true,
             burnedObjectsPublicly := false, ostracizedMinority := false,
             deliveryProtocol := .respectfulInclusion }, rfl, rfl⟩
  · exact ⟨bavaMetzia59bActualOutcome, rfl, rfl⟩
  · exact ⟨respectfulMajorityDissent, rfl, rfl⟩


/-! ============================================================================
## Part D: Boundary Check — Majority Rule Bounded by Core Torah Immutability
   (Clean Bridge to `TorahAxioms.Part1.ReligionsAndOralLaw`)
============================================================================ -/

/--
Embeds a *Bava Metzia* 59b court deliberation `(votes, oracle)` together with a
core Sinai Torah admissibility boundary `withinTorah` directly into the
`AdjudicationState` framework of `TorahAxioms.Part1.ReligionsAndOralLaw`.
-/
def toAdjudicationState (withinTorah : CourtVerdict → Prop)
    (votes : CourtVotes) (oracle : MiracleOracle) :
    AdjudicationState CourtVerdict where
  withinTorahFramework := withinTorah
  majorityApproved     := fun v => (v == courtVerdict votes oracle) && (v != .tie)
  batKolSignal         := fun v => oracle.batKolEndorsesEliezer && (v == .pure)

/--
**Theorem (`majority_bounded_by_torah_text`):**
*Lo BaShamayim Hi* (Deut 30:12) and *Acharei Rabbim LeHatot* (Exod 23:2) empower
human scholars to adjudicate *within* the Sinai Torah—they NEVER authorize a majority
vote (however lopsided, and regardless of any miraculous oracle) to override or
abrogate explicit, immutable core Torah text (Deut 13:1; Rambam *Yesodei HaTorah* 9:1).

Bridges directly to `ReligionsAndOralLaw.majority_cannot_abrogate_core_torah`.
-/
theorem majority_bounded_by_torah_text
    (withinTorah : CourtVerdict → Prop)
    (votes : CourtVotes) (oracle : MiracleOracle) (v : CourtVerdict)
    (hOutsideTorah : ¬ withinTorah v) :
    ¬ validHalakhicRuling (toAdjudicationState withinTorah votes oracle) v :=
  majority_cannot_abrogate_core_torah (toAdjudicationState withinTorah votes oracle) v hOutsideTorah

/--
**Theorem (`akhnai_ruling_valid_and_oracle_independent_in_kernel`):**
In the Oven of Akhnai dispute, because both `pure` and `impure` are legitimate
interpretive readings within the Sinai purity laws (*Lev* 11:33–35; `v ≠ .tie`),
the Sages' majority verdict (`impure`) is a valid halakhic ruling in the
`ReligionsAndOralLaw` framework and remains strictly invariant under any change to
the `MiracleOracle`.
-/
theorem akhnai_ruling_valid_and_oracle_independent_in_kernel
    (votes : CourtVotes) (hMaj : votes.forImpure > votes.forPure)
    (o₁ o₂ : MiracleOracle) :
    let withinAkhnai : CourtVerdict → Prop := fun v => v ≠ .tie
    validHalakhicRuling (toAdjudicationState withinAkhnai votes o₁) .impure ∧
    (validHalakhicRuling (toAdjudicationState withinAkhnai votes o₁) .impure ↔
     validHalakhicRuling (toAdjudicationState withinAkhnai votes o₂) .impure) := by
  have h1 : courtVerdict votes o₁ = .impure := by
    rw [oracle_independence votes o₁, ← oracle_independence votes allMiraclesForEliezer]
    exact sages_majority_prevails_against_all_four_miracles votes hMaj
  have h2 : courtVerdict votes o₂ = .impure := by
    rw [oracle_independence votes o₂, ← oracle_independence votes allMiraclesForEliezer]
    exact sages_majority_prevails_against_all_four_miracles votes hMaj
  refine ⟨⟨by simp [toAdjudicationState], ?_⟩, ?_⟩
  · simp [toAdjudicationState, h1]
  · simp [validHalakhicRuling, toAdjudicationState, h1, h2]

/--
**Theorem (`majority_cannot_override_immutable_covenant`):**
Direct bridge to `ReligionsAndOralLaw.Immutable`: if a divine covenant `R` carries
an immutability clause (`Immutable R`) and holds divine origin, then no majority vote
`votes : CourtVotes` at any generation `t` can consistently declare a foundational
Sinai law `l` (`R.bindingAt 0 l`) non-binding (`¬ R.bindingAt t l`).
-/
theorem majority_cannot_override_immutable_covenant {Law : Type}
    (R : CovenantClaim Law) (hImm : Immutable R) (hDiv : R.divineOrigin)
    (t : Nat) (l : Law) (hl0 : R.bindingAt 0 l) (_votes : CourtVotes) :
    R.bindingAt t l :=
  hImm hDiv t l hl0


/-! ============================================================================
## Part E: Cross-Referenced Catalog & Verification
============================================================================ -/

/--
Catalog documenting all four formalized parts of the *Bava Metzia* 58b–59b *sugya*
with authentic citations to Tanakh, Mishnah, Talmud, and classical commentaries.
-/
def catalog : List Entry :=
  [ { id        := "BM59B-01"
      title     := "The Oven of Akhnai Machloket: Structural Continuity vs. Functional Unity"
      bookPages := "Sugya: Mishnah Kelim 5:10; Bava Metzia 59a-59b"
      tier      := .halakhic
      summary   := "Formalizes the coiled, sand-separated, externally plastered Oven of Akhnai (AkhnaiOven). Proves that R. Eliezer (pure/tahor) and the Sages (impure/tamei) agree on intact ovens and unplastered shards, diverging precisely on whether sand separation breaks vessel unity."
      sources   :=
        [ { kind := .torah,      ref := "Leviticus 11:33-35",                  note := "Biblical law of ritual impurity susceptibility for earthenware ovens" }
        , { kind := .talmud,     ref := "Mishnah Kelim 5:10",                  note := "Cut into rings with sand between rings: R. Eliezer metaher, Sages metam'in; Oven of Ben Dinai" }
        , { kind := .talmud,     ref := "Babylonian Talmud, Bava Metzia 59a-59b", note := "Shmuel's coiled-snake (akhna) etymology and opening of the Akhnai sugya" } ] }
  , { id        := "BM59B-02"
      title     := "Four Miraculous Appeals, Oracle Independence & Nitzchuni Banai"
      bookPages := "Sugya: Bava Metzia 59b; Deut 30:12; Exod 23:2"
      tier      := .deductive
      summary   := "Models the four appeals (carob tree, reversed stream, leaning walls, Bat Kol), proves strict oracle independence (courtVerdict = majorityVerdict), proves the leaning walls honor both R. Joshua and R. Eliezer, and proves constitutional soundness explaining God's smiling 'Nitzchuni Banai!' (R. Natan & Elijah)."
      sources   :=
        [ { kind := .torah,      ref := "Deuteronomy 30:12",                   note := "Lo BaShamayim Hi — 'It is not in Heaven'" }
        , { kind := .torah,      ref := "Exodus 23:2",                         note := "Acharei Rabbim LeHatot — 'Incline after the majority'" }
        , { kind := .talmud,     ref := "Babylonian Talmud, Bava Metzia 59b",  note := "R. Eliezer's four appeals, R. Joshua's standing declaration, R. Jeremiah's explanation, R. Natan & Elijah" }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 9:1-4", note := "Halakha is adjudicated by authorized Torah reasoning, never by prophetic signs or Bat Kol" } ] }
  , { id        := "BM59B-03"
      title     := "Ethical Counter-Balance: Ona'at Devarim, Sha'arei Dema'ot & R. Akiva's Compassion"
      bookPages := "Sugya: Bava Metzia 58b-59b; Lev 25:17; Ps 39:13; Lam 3:8; Amos 7:7"
      tier      := .ethical
      summary   := "Proves verbal mistreatment (ona'at devarim) is graver than monetary exploitation, proves the Gates of Tears and Ona'ah remain open across all eras, proves legal victory (and even Rabban Gamliel's pure intent) does not imply ethical blamelessness (Imma Shalom's warning), and proves R. Akiva's gentle mourning protocol strictly reduces harm."
      sources   :=
        [ { kind := .torah,      ref := "Leviticus 25:14, 25:17",              note := "Monetary vs. verbal ona'ah; 'and you shall fear your God'" }
        , { kind := .torah,      ref := "Lamentations 3:8; Psalms 39:13; Amos 7:7", note := "Locked gates of prayer vs. ever-open gates of tears and plumb-line of ona'ah" }
        , { kind := .talmud,     ref := "Babylonian Talmud, Bava Metzia 58b-59a", note := "R. Shimon ben Yochai, R. Elazar, R. Shmuel bar Nachmani, Rav Nachman bar Yitzchak, Rav Chisda" }
        , { kind := .talmud,     ref := "Babylonian Talmud, Bava Metzia 59b",  note := "Burning R. Eliezer's tehorot, R. Akiva in black garments at 4 cubits, Rabban Gamliel at sea, Imma Shalom" } ] }
  , { id        := "BM59B-04"
      title     := "Constitutional Boundary: Majority Rule Bounded by Core Torah Immutability"
      bookPages := "Sugya: Bava Metzia 59b; Deut 13:1; Bridge to ReligionsAndOralLaw"
      tier      := .halakhic
      summary   := "Proves majority_bounded_by_torah_text and bridges directly to TorahAxioms.Part1.ReligionsAndOralLaw: Exod 23:2 empowers majority adjudication inside the Sinai Torah framework without ever permitting abrogation of explicit immutable core Torah law."
      sources   :=
        [ { kind := .torah,      ref := "Deuteronomy 13:1; Exodus 23:2; Deuteronomy 30:12", note := "Immutability boundary framing Lo BaShamayim Hi and majority rule" }
        , { kind := .talmud,     ref := "Babylonian Talmud, Bava Metzia 59b; Horayot 4a", note := "Court adjudication applies within Torah interpretation, not against explicit Biblical statutes" }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 9:1; Hilchot Mamrim 1:1-2", note := "Eternal validity of core Torah alongside Sanhedrin interpretive authority" } ] }
  ]

/-- Verify that every catalog entry in this *sugya* module is properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Sugyot.BavaMetzia59b
