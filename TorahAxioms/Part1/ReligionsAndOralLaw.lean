import TorahAxioms.Kernel

/-!
# Part 1B: Comparative Criteria, the Oral Torah, Rabbinic Authority & Torah Immutability

Formalizes Book pages 20–34 and 90–102 (PDF pages 26–40 and 96–108) of
*The Indisputable Truth*, cross-referenced with the Written Torah, Mishnah/Talmud,
and classical Jewish legal philosophy (Rambam, Ramban, Kuzari).

## Scope & Ethos
This module formalizes the **internal epistemic, legal, and hermeneutic criteria**
of classical Judaism respectfully and neutrally:
1. **Comparative Epistemic Criteria & Covenant Continuity** (Book pp. 20–30):
   consistency of claims, covenant immutability tension (Deut 13:1–5; Malachi 3:6;
   Lev 26:44–45; Rambam *Yesodei HaTorah* 9:1–3), and the structural distinction
   between private-witness and national-witness revelation (Exod 19:9, 19:18–19;
   Deut 4:32–36; Kuzari I:25, I:87).
2. **The Oral Torah (*Torah Sheba'al Peh*)** (Book pp. 31–34):
   under-specification of Written statutes (*Tefillin/Totafot*, *Tzitzit*,
   *Shabbat Melacha* vs. *Avodah*, *Brit Milah/Orlah*, *Yom Kippur Inuy*,
   and *Shechita*) and the proof that uniform communal observance requires an
   external operational semantics (`OralTradition`).
3. **Rabbinic Authority, the Sanhedrin & Protective Fences** (Book pp. 90–96):
   Sanhedrin quorum (71 = 70 + Moses/*Nasi*), the 7 Positive *Mitzvot De'Rabanan*
   (proven count = 7), and *Seyag LaTorah* (*Gezeirot*: *Kriyat HaTorah*, *Yichud*,
   *Muktzeh*, poultry+dairy) as formal safety-margin invariants.
4. **Normative Continuity, *Lo BaShamayim Hi* & *Lo Tosif / Lo Tigra*** (Book pp. 97–102):
   adjudication by authorized majority within a fixed Torah (Deut 30:12;
   Bava Metzia 59b), why explicitly-labeled Rabbinic fences satisfy *Lo Tosif / Lo Tigra*
   (Deut 13:1; Rambam *Mamrim* 2:9), principle-based application to modern technology,
   and the foundational duty of inquiry (*da'at*, *Yesodei HaTorah* 1:1).
-/

namespace TorahAxioms.Part1.ReligionsAndOralLaw

open TorahAxioms

/-! ============================================================================
## 1. Comparative Epistemic Criteria & Covenant Continuity (Book pp. 20–30)
============================================================================ -/

/--
A teleological communication model (Book pp. 20–21):
If a purposeful Creator assigns an intended purpose to rational agents and
expects them to fulfill it knowingly, communication of that purpose is required.
-/
structure TeleologicalModel where
  hasPurpose          : Prop
  requiresKnowledge   : Prop
  communicated        : Prop
  knowableOnlyIfGiven : requiresKnowledge → communicated

/--
**Theorem (`purposeful_design_implies_communication`):**
If agents have an intended purpose whose fulfillment requires knowing it, and
such knowledge is accessible only if communicated by the Creator, then divine
communication occurs.
-/
theorem purposeful_design_implies_communication (m : TeleologicalModel)
    (_hp : m.hasPurpose) (hk : m.requiresKnowledge) : m.communicated :=
  m.knowableOnlyIfGiven hk

/--
**Theorem (`incompatible_claims_cannot_both_be_sound`):**
(Book p. 21) Two doctrinal systems asserting contradictory propositions `P` and
`¬ P` cannot both be sound simultaneously.
-/
theorem incompatible_claims_cannot_both_be_sound {P : Prop}
    (soundA soundB : Prop)
    (hA : soundA → P)
    (hB : soundB → ¬ P) :
    ¬ (soundA ∧ soundB) := by
  intro ⟨ha, hb⟩
  exact hB hb (hA ha)

/--
A formal model of a revelatory covenant claim parameterized by a type of laws.
`bindingAt t l` denotes that law `l` is claimed to be binding at generation `t`.
-/
structure CovenantClaim (Law : Type) where
  divineOrigin : Prop
  bindingAt    : Nat → Law → Prop

/--
**Immutability Clause (`Immutable`):**
A covenant `R` carries an immutability clause if, whenever `R` has divine origin,
every law bound at its foundational epoch (`t = 0`) remains binding for all
subsequent generations `t : Nat`.
Cross-ref: Deut 13:1, Deut 29:28, Lev 26:44–45, Num 23:19, I Sam 15:29,
Malachi 3:6, Rambam *Yesodei HaTorah* 9:1.
-/
def Immutable {Law : Type} (R : CovenantClaim Law) : Prop :=
  R.divineOrigin → ∀ (t : Nat) (l : Law), R.bindingAt 0 l → R.bindingAt t l

/--
A subsequent claim `R₂` *affirms* `R₁` if `R₂`'s own divine authenticity entails
that `R₁` also had divine origin.
-/
def AffirmsOrigin {Law : Type} (R₂ R₁ : CovenantClaim Law) : Prop :=
  R₂.divineOrigin → R₁.divineOrigin

/--
A subsequent claim `R₂` *permanently abrogates* `R₁` at generation `t₁` if there
is a foundational law `l` of `R₁` (`R₁.bindingAt 0 l`) that `R₂` declares
no longer binding (`¬ R₂.bindingAt t₁ l`).
-/
def AbrogatesAt {Law : Type} (R₂ R₁ : CovenantClaim Law) (t₁ : Nat) : Prop :=
  ∃ l : Law, R₁.bindingAt 0 l ∧ ¬ R₂.bindingAt t₁ l

/--
**Theorem (`covenant_continuity_tension`):**
Formalizes Judaism's internal covenant-continuity filter (Book pp. 22–29;
Deut 13:1–5; Malachi 3:6; Lev 26:44–45; I Sam 12:22; Rambam *Yesodei HaTorah* 9:1):

If an earlier revelation `R₁` carries an immutability clause (`Immutable R₁`),
and a later claim `R₂`:
1. affirms `R₁`'s divine origin (`AffirmsOrigin R₂ R₁`),
2. shares the same single divine covenantal truth at generation `t₁`
   (`hCoherent : R₁.divineOrigin → R₂.divineOrigin → ∀ l, R₁.bindingAt t₁ l → R₂.bindingAt t₁ l`), and
3. abrogates at least one foundational law of `R₁` at `t₁` (`AbrogatesAt R₂ R₁ t₁`),

then `R₂` cannot hold divine origin consistently with `R₁`'s immutability clause.
-/
theorem covenant_continuity_tension {Law : Type}
    (R₁ R₂ : CovenantClaim Law) (t₁ : Nat)
    (hImm : Immutable R₁)
    (hAff : AffirmsOrigin R₂ R₁)
    (hCoherent : R₁.divineOrigin → R₂.divineOrigin → ∀ l, R₁.bindingAt t₁ l → R₂.bindingAt t₁ l)
    (hAbr : AbrogatesAt R₂ R₁ t₁) :
    ¬ R₂.divineOrigin := by
  intro hR2
  have hR1 : R₁.divineOrigin := hAff hR2
  rcases hAbr with ⟨l, hl0, hnotR2⟩
  have hl1 : R₁.bindingAt t₁ l := hImm hR1 t₁ l hl0
  exact hnotR2 (hCoherent hR1 hR2 l hl1)

/--
**Theorem (`affirming_and_contradicting_chronicle_tension`):**
(Book pp. 22–29) If a later text `T₂` affirms an earlier chronicle `T₁` as
error-free across a factual domain `Fact`, yet contradicts `T₁` on some fact `f`,
then `T₂` cannot simultaneously maintain `T₁`'s soundness and its own error-freedom.
-/
theorem affirming_and_contradicting_chronicle_tension {Fact : Type}
    (truth : Fact → Prop)
    (asserts₁ asserts₂ : Fact → Prop)
    (sound₁ sound₂ : Prop)
    (hT1 : sound₁ → ∀ f, asserts₁ f → truth f)
    (hT2 : sound₂ → ∀ f, asserts₂ f → truth f)
    (hAffirms : sound₂ → sound₁)
    (hConflict : ∃ f₁ f₂, asserts₁ f₁ ∧ asserts₂ f₂ ∧ ¬ (truth f₁ ∧ truth f₂)) :
    ¬ sound₂ := by
  intro hs2
  have hs1 := hAffirms hs2
  rcases hConflict with ⟨f₁, f₂, h1, h2, hIncompatible⟩
  exact hIncompatible ⟨hT1 hs1 f₁ h1, hT2 hs2 f₂ h2⟩

/--
Distinction between permanent abrogation and a prophet's temporary emergency
measure (*hora'at sha'ah*, e.g. Elijah on Mt. Carmel, I Kings 18; Yevamot 90b;
Rambam *Yesodei HaTorah* 9:1–3; Deut 13:2–6).
-/
inductive PropheticDirective where
  | permanentAbrogation  -- Forbidden regardless of miracles (Deut 13:2–6; Yesodei HaTorah 9:1)
  | temporaryEmergency   -- Permitted for an established prophet, except idolatry (Yevamot 90b)
  | reinforcingTorah     -- Standard prophetic exhortation (Deut 18:15–20)
  deriving DecidableEq, Repr

/--
Rambam's prophetic-admissibility criterion (*Yesodei HaTorah* 9:1–3):
Even when a claimant displays a wondrous sign (`hasSign = true`), permanent
abrogation of a Sinai statute is never admissible under Torah law.
-/
def propheticDirectiveAdmissible (establishedProphet hasSign involvesIdolatry : Bool)
    (d : PropheticDirective) : Bool :=
  match d with
  | .permanentAbrogation => false
  | .temporaryEmergency  => establishedProphet && !involvesIdolatry
  | .reinforcingTorah    => !involvesIdolatry && (establishedProphet || hasSign)

/--
**Theorem (`signs_cannot_validate_permanent_abrogation`):**
Under Deut 13:2–6 and Rambam *Yesodei HaTorah* 9:1, no wondrous sign or prior
status can validate permanent repeal of a Biblical commandment.
-/
theorem signs_cannot_validate_permanent_abrogation (est sign idol : Bool) :
    propheticDirectiveAdmissible est sign idol .permanentAbrogation = false := by
  rfl

/--
**Theorem (`temporary_emergency_distinct_from_abrogation`):**
By contrast, an established prophet acting without idolatry may issue a
temporary emergency suspension (*hora'at sha'ah*, e.g., Elijah at Carmel).
-/
theorem temporary_emergency_distinct_from_abrogation :
    propheticDirectiveAdmissible true true false .temporaryEmergency = true ∧
    propheticDirectiveAdmissible true true false .permanentAbrogation = false := by
  decide

/--
Structural classification of how a religious tradition claims its foundational
revelation was witnessed (Book pp. 27–30; Exod 19:9, 19:18–19; Kuzari I:25, I:87).
Note: avoids the Lean 4.34 reserved keyword `public`.
-/
inductive WitnessScope where
  | nonRevelatory      -- Philosophical or experiential path not claiming divine revelation
  | privateWitness     -- Claimed direct revelation to a single individual
  | smallGroupWitness  -- Claimed revelation to a small circle of disciples
  | nationalWitness    -- Claimed direct revelation witnessed by an entire nation
  deriving DecidableEq, Repr

/-- Epistemic profile of a revelatory claim. -/
structure RevelationProfile where
  scope               : WitnessScope
  witnessCount        : Nat
  claimsDivineOrigin  : Bool
  claimsImmutability  : Bool
  continuousChain     : Bool
  deriving DecidableEq, Repr

/--
Sinai national-revelation threshold: Exodus 12:37 records 600,000 adult males
(Book p. 30 notes ~3 million total men, women, and children).
-/
def sinaiAdultMaleThreshold : Nat := 600000

/--
Structural predicate characterizing a national-witness divine revelation
(Exod 19:9, 19:18–19, 20:15–16; Deut 4:32–36; Kuzari I:87; Rambam *Yesodei HaTorah* 8:1–2).
-/
def isNationalWitnessClaim (p : RevelationProfile) : Prop :=
  p.scope = .nationalWitness ∧
  p.claimsDivineOrigin = true ∧
  p.witnessCount ≥ sinaiAdultMaleThreshold

/-- Canonical profile of the Sinai revelation as described in Torah and Book p. 30. -/
def sinaiProfile : RevelationProfile :=
  { scope              := .nationalWitness
    witnessCount       := 3000000
    claimsDivineOrigin := true
    claimsImmutability := true
    continuousChain    := true }

/--
**Theorem (`sinai_satisfies_national_witness`):**
The Sinai profile satisfies the national-witness revelation predicate.
-/
theorem sinai_satisfies_national_witness : isNationalWitnessClaim sinaiProfile := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/--
**Theorem (`private_witness_not_national`):**
Any private-witness claim structurally fails the national-witness criterion.
-/
theorem private_witness_not_national (p : RevelationProfile)
    (h : p.scope = .privateWitness) : ¬ isNationalWitnessClaim p := by
  intro ⟨hscope, _, _⟩
  rw [h] at hscope
  cases hscope

/--
**Theorem (`non_revelatory_not_national`):**
Any non-revelatory philosophical system structurally fails the national-witness
divine-revelation criterion (Book pp. 29–30).
-/
theorem non_revelatory_not_national (p : RevelationProfile)
    (h : p.scope = .nonRevelatory) : ¬ isNationalWitnessClaim p := by
  intro ⟨hscope, _, _⟩
  rw [h] at hscope
  cases hscope

/--
**Theorem (`corroboration_threshold_separation`):**
For any independent-corroboration threshold `k` with `2 ≤ k ≤ 600000`,
a single-witness private claim (`witnessCount = 1`) fails the threshold,
whereas any national-witness claim meets or exceeds `k`.
-/
theorem corroboration_threshold_separation (k : Nat) (hk2 : 2 ≤ k)
    (hkMax : k ≤ sinaiAdultMaleThreshold)
    (pPriv pNat : RevelationProfile)
    (hPriv : pPriv.witnessCount = 1)
    (hNat : isNationalWitnessClaim pNat) :
    pPriv.witnessCount < k ∧ k ≤ pNat.witnessCount := by
  constructor
  · rw [hPriv]
    exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hk2
  · exact Nat.le_trans hkMax hNat.2.2


/-! ============================================================================
## 2. The Oral Torah: Under-Specification & Operational Semantics (Book pp. 31–34)
============================================================================ -/

/--
The six classic Written-vs-Oral Torah statutes examined in Book pp. 32–34.
-/
inductive WrittenStatute where
  | tefillin        -- Deut 6:8 (*totafot* between your eyes)
  | tzitzit         -- Num 15:37–38 (fringes on garment corners)
  | shabbatMelacha  -- Exod 31:15 (prohibition of *melacha*, not *avodah*)
  | britMilahOrlah  -- Gen 17:11 (circumcising *orlah*; cf. Lev 19:23)
  | yomKippurInuy   -- Num 29:7 / Lev 16:29 ("afflict yourselves")
  | shechita        -- Deut 12:21 ("slaughter... as I have commanded you")
  deriving DecidableEq, Repr

/--
Distinction between the two Hebrew labor terms noted on Book p. 33:
Exod 31:15 prohibits *melacha* (the 39 creative/constructive categories of
Mishnah Shabbat 7:2), not *avodah* (general physical exertion/work).
-/
inductive HebrewLaborTerm where
  | melacha  -- Creative/constructive act (39 Tabernacle categories; Shabbat 73a)
  | avodah   -- General toil / physical work (e.g., lifting heavy objects indoors)
  deriving DecidableEq, Repr

/-- Term used in Exodus 31:15 for the Shabbat prohibition. -/
def shabbatProhibitionTerm : HebrewLaborTerm := .melacha

/--
**Theorem (`melacha_distinct_from_avodah`):**
The Written Torah's Shabbat prohibition targets *melacha*, which is lexically
and halakhically distinct from generic physical exertion (*avodah*).
-/
theorem melacha_distinct_from_avodah :
    shabbatProhibitionTerm = .melacha ∧ shabbatProhibitionTerm ≠ .avodah := by
  decide

/--
A general syntactic specification mapping each written statute to the set of
practices compatible with the literal Written Text alone.
-/
structure WrittenSpec (Statute Practice : Type) where
  admissible : Statute → Practice → Prop

/--
A written statute `s` is **under-specified** if the Written Text alone admits
at least two distinct concrete practices `p₁ ≠ p₂`.
-/
def UnderSpecified {S P : Type} (spec : WrittenSpec S P) (s : S) : Prop :=
  ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ spec.admissible s p₁ ∧ spec.admissible s p₂

/--
Uniform communal observance of statute `s`: every member/generation `a : Agent`
performs the same concrete practice.
-/
def UniformObservance {Agent S P : Type} (obs : Agent → S → P) (s : S) : Prop :=
  ∀ a₁ a₂ : Agent, obs a₁ s = obs a₂ s

/--
An **Oral Tradition** (*Torah Sheba'al Peh*) supplies an operational semantics
`resolve : S → P` that selects one canonical admissible practice for every
written statute.
-/
structure OralTradition {S P : Type} (spec : WrittenSpec S P) where
  resolve : S → P
  sound   : ∀ s, spec.admissible s (resolve s)

/--
**Theorem (`underspecified_spec_requires_oral_semantics`):**
Whenever a written statute `s` is under-specified (admits two distinct syntactic
readings `p₁ ≠ p₂`) and there are at least two distinct agents or generations
(`a₁ ≠ a₂`), compliance with the Written Text alone does NOT force uniform
communal observance: there exists a completely text-compliant assignment of
practices across agents that fails uniformity.
-/
theorem underspecified_spec_requires_oral_semantics
    {Agent S P : Type} [DecidableEq Agent]
    (spec : WrittenSpec S P) (s : S)
    (hUnder : UnderSpecified spec s)
    (a₁ a₂ : Agent) (hDiff : a₁ ≠ a₂) :
    ∃ (obs : Agent → S → P),
      (∀ a, spec.admissible s (obs a s)) ∧ ¬ UniformObservance obs s := by
  rcases hUnder with ⟨p₁, p₂, hpNe, hp1, hp2⟩
  refine ⟨fun a _ => if a = a₁ then p₁ else p₂, ?_, ?_⟩
  · intro a
    by_cases h : a = a₁
    · simp [h, hp1]
    · simp [h, hp2]
  · intro hUnif
    have hEq := hUnif a₁ a₂
    have hNe2 : a₂ ≠ a₁ := fun h => hDiff h.symm
    simp [hNe2] at hEq
    exact hpNe hEq

/--
**Theorem (`oral_semantics_guarantees_uniformity`):**
Conversely, when all agents and generations follow a shared `OralTradition`
(`obs a s := oral.resolve s`), observance is simultaneously (1) faithful to the
Written Torah and (2) strictly uniform across all generations.
-/
theorem oral_semantics_guarantees_uniformity
    {Agent S P : Type} (spec : WrittenSpec S P)
    (oral : OralTradition spec) (s : S) :
    let obs : Agent → S → P := fun _ st => oral.resolve st
    (∀ a, spec.admissible s (obs a s)) ∧ UniformObservance obs s := by
  refine ⟨fun _ => oral.sound s, fun _ _ => rfl⟩

/--
**Theorem (`uniform_valid_observance_induces_oral_semantics`):**
Converse extraction theorem: if a non-empty community maintains uniform valid
observance across all statutes, that uniform practice uniquely defines an
external operational semantics (`OralTradition`) refining the Written Text.
-/
theorem uniform_valid_observance_induces_oral_semantics
    {Agent S P : Type} [Nonempty Agent]
    (spec : WrittenSpec S P)
    (obs : Agent → S → P)
    (hValid : ∀ a s, spec.admissible s (obs a s))
    (hUnif : ∀ s, UniformObservance obs s) :
    ∃ oral : OralTradition spec, ∀ a s, obs a s = oral.resolve s := by
  let ⟨a₀⟩ := ‹Nonempty Agent›
  refine ⟨⟨fun s => obs a₀ s, fun s => hValid a₀ s⟩, ?_⟩
  intro a s
  exact hUnif s a a₀

/--
Concrete candidate practices illustrating the syntactic ambiguity of each of the
six Written statutes from Book pp. 32–34.
-/
inductive CandidatePractice where
  -- Tefillin (Deut 6:8, Book p. 32)
  | tefillinBlackLeatherBoxes    -- Canonical Oral Torah (Menachot 35a)
  | tefillinColoredOrnament      -- Alternative syntactic reading (e.g., pink/green straps)
  -- Tzitzit (Num 15:37–38, Book p. 33)
  | tzitzitFourCornerKnotted     -- Canonical Oral Torah (Menachot 38a–39b)
  | tzitzitArbitraryTassels      -- Alternative syntactic reading
  -- Shabbat Melacha (Exod 31:15, Book p. 33)
  | shabbat39Melachot            -- Canonical Oral Torah (Mishnah Shabbat 7:2)
  | shabbatAvoidPhysicalExertion -- Misreading *melacha* as *avodah*
  -- Brit Milah / Orlah (Gen 17:11, Book pp. 33–34)
  | milahForeskin                -- Canonical Oral Torah (Shabbat 108a, 132a)
  | milahOtherAppendage          -- Syntactic ambiguity (hair/nail/earlobe)
  -- Yom Kippur Inuy (Num 29:7, Book p. 34)
  | yomKippurFiveAfflictionsFast -- Canonical Oral Torah (Yoma 73b–74b)
  | yomKippurSelfHarm            -- Literalistic misreading of "afflict yourselves"
  -- Shechita (Deut 12:21, Book p. 34)
  | shechitaOralKnifeProcedure   -- Canonical Oral Torah (Chullin 28a)
  | shechitaUnconstrainedKill    -- Reading without external procedure
  deriving DecidableEq, Repr

/-- Literal syntactic admissibility for the six canonical Written statutes. -/
def writtenTorahSpec : WrittenSpec WrittenStatute CandidatePractice where
  admissible
    | .tefillin,       .tefillinBlackLeatherBoxes    => True
    | .tefillin,       .tefillinColoredOrnament      => True
    | .tzitzit,        .tzitzitFourCornerKnotted     => True
    | .tzitzit,        .tzitzitArbitraryTassels      => True
    | .shabbatMelacha, .shabbat39Melachot            => True
    | .shabbatMelacha, .shabbatAvoidPhysicalExertion => True
    | .britMilahOrlah, .milahForeskin                => True
    | .britMilahOrlah, .milahOtherAppendage          => True
    | .yomKippurInuy,  .yomKippurFiveAfflictionsFast => True
    | .yomKippurInuy,  .yomKippurSelfHarm            => True
    | .shechita,       .shechitaOralKnifeProcedure   => True
    | .shechita,       .shechitaUnconstrainedKill    => True
    | _,               _                             => False

/-- The canonical Oral Torah (*Torah Sheba'al Peh*) operational semantics. -/
def canonicalOralTorah : OralTradition writtenTorahSpec where
  resolve
    | .tefillin       => .tefillinBlackLeatherBoxes
    | .tzitzit        => .tzitzitFourCornerKnotted
    | .shabbatMelacha => .shabbat39Melachot
    | .britMilahOrlah => .milahForeskin
    | .yomKippurInuy  => .yomKippurFiveAfflictionsFast
    | .shechita       => .shechitaOralKnifeProcedure
  sound
    | .tefillin       => trivial
    | .tzitzit        => trivial
    | .shabbatMelacha => trivial
    | .britMilahOrlah => trivial
    | .yomKippurInuy  => trivial
    | .shechita       => trivial

/--
**Theorem (`all_six_statutes_underspecified`):**
Every one of the six classic Written statutes highlighted in Book pp. 32–34 is
formally under-specified by the Written Text alone, and therefore requires the
Oral Torah (`canonicalOralTorah`) to secure uniform observance.
-/
theorem all_six_statutes_underspecified :
    ∀ s : WrittenStatute, UnderSpecified writtenTorahSpec s := by
  intro s
  cases s with
  | tefillin =>
      exact ⟨.tefillinBlackLeatherBoxes, .tefillinColoredOrnament, by decide, trivial, trivial⟩
  | tzitzit =>
      exact ⟨.tzitzitFourCornerKnotted, .tzitzitArbitraryTassels, by decide, trivial, trivial⟩
  | shabbatMelacha =>
      exact ⟨.shabbat39Melachot, .shabbatAvoidPhysicalExertion, by decide, trivial, trivial⟩
  | britMilahOrlah =>
      exact ⟨.milahForeskin, .milahOtherAppendage, by decide, trivial, trivial⟩
  | yomKippurInuy =>
      exact ⟨.yomKippurFiveAfflictionsFast, .yomKippurSelfHarm, by decide, trivial, trivial⟩
  | shechita =>
      exact ⟨.shechitaOralKnifeProcedure, .shechitaUnconstrainedKill, by decide, trivial, trivial⟩

/--
Explicit cross-reference structure for Deuteronomy 12:21 ("and you shall
slaughter... *ka'asher tziviticha* — as I have commanded you"; Chullin 28a):
the Written Torah explicitly cites a divine instruction whose procedure is
absent from the Written Text itself.
-/
structure ExternalReferenceStatute where
  statute                   : WrittenStatute
  citesPriorInstruction     : Bool
  procedurePrintedInWritten : Bool
  deriving DecidableEq, Repr

def shechitaDeut12_21 : ExternalReferenceStatute :=
  { statute                   := .shechita
    citesPriorInstruction     := true
    procedurePrintedInWritten := false }

/--
**Theorem (`shechita_witnesses_unwritten_instruction`):**
Deuteronomy 12:21 explicitly points to an unwritten instructional corpus
(`citesPriorInstruction = true ∧ procedurePrintedInWritten = false`).
-/
theorem shechita_witnesses_unwritten_instruction :
    shechitaDeut12_21.citesPriorInstruction = true ∧
    shechitaDeut12_21.procedurePrintedInWritten = false := by
  decide


/-! ============================================================================
## 3. Rabbinic Authority, the Sanhedrin & Protective Fences (Book pp. 90–96)
============================================================================ -/

/--
Institutional structure of the Great Sanhedrin (Num 11:16–17; Mishnah Sanhedrin 1:6;
Sanhedrin 2a, 17a; Book pp. 90–93).
-/
structure SanhedrinSpec where
  eldersCount        : Nat   -- 70 elders (Num 11:16)
  presidingNasi      : Nat   -- 1 presiding head (Moses / Nasi)
  semichaUnbroken    : Bool  -- Unbroken ordination chain from Moses (Num 27:22–23)
  nasiPresent        : Bool  -- Book p. 92 fn. 163: judgment requires Nasi
  deriving DecidableEq, Repr

/-- The classical Great Sanhedrin of 71 judges (70 elders + Moses/*Nasi*). -/
def greatSanhedrin : SanhedrinSpec :=
  { eldersCount     := 70
    presidingNasi   := 1
    semichaUnbroken := true
    nasiPresent     := true }

def SanhedrinSpec.totalMembers (s : SanhedrinSpec) : Nat :=
  s.eldersCount + s.presidingNasi

/--
**Theorem (`sanhedrin_quorum_71_and_odd`):**
The Great Sanhedrin comprises 71 judges (70 elders + presiding *Nasi*), which is
strictly odd so that a full binary vote cannot deadlock (Sanhedrin 2a, 3b).
-/
theorem sanhedrin_quorum_71_and_odd :
    greatSanhedrin.totalMembers = 71 ∧ greatSanhedrin.totalMembers % 2 = 1 := by
  decide

/--
**Theorem (`odd_quorum_no_binary_tie`):**
Whenever an odd-sized court (`n % 2 = 1`) casts `yesVotes + noVotes = n`,
a tie (`yesVotes = noVotes`) is impossible.
-/
theorem odd_quorum_no_binary_tie (n yesVotes noVotes : Nat)
    (hOdd : n % 2 = 1) (hSum : yesVotes + noVotes = n) :
    yesVotes ≠ noVotes := by
  intro hEq
  rw [hEq] at hSum
  have hEven : (noVotes + noVotes) % 2 = 0 := by omega
  rw [hSum] at hEven
  omega

/--
**Theorem (`sanhedrin_full_vote_decisive`):**
In a full vote of the 71-member Sanhedrin, one position strictly outweighs the other.
-/
theorem sanhedrin_full_vote_decisive (yesVotes noVotes : Nat)
    (hSum : yesVotes + noVotes = greatSanhedrin.totalMembers) :
    yesVotes > noVotes ∨ noVotes > yesVotes := by
  have hNe := odd_quorum_no_binary_tie greatSanhedrin.totalMembers yesVotes noVotes
    sanhedrin_quorum_71_and_odd.2 hSum
  omega

/--
Seven qualifications of a Sanhedrin judge (Exod 18:21; Deut 1:13;
Rambam *Hilchot Sanhedrin* 2:7; Book p. 91).
-/
structure JudgeQualifications where
  torahWisdom      : Bool
  humility         : Bool
  fearOfHeaven     : Bool
  disdainGain      : Bool
  loveOfTruth      : Bool
  loveOfHumanity   : Bool
  goodReputation   : Bool
  deriving DecidableEq, Repr

def JudgeQualifications.isQualified (q : JudgeQualifications) : Bool :=
  q.torahWisdom && q.humility && q.fearOfHeaven &&
  q.disdainGain && q.loveOfTruth && q.loveOfHumanity && q.goodReputation

/--
The **7 Positive *Mitzvot De'Rabanan*** instituted by the Sages of the Sanhedrin
(Book p. 90; Rambam *Sefer HaMitzvot* Shoresh 1; Shabbat 23a; Eruvin 21b).
-/
inductive MitzvahDeRabanan where
  | hallel          -- (1) Reciting Hallel (Pesachim 117a)
  | berachot        -- (2) Reciting Blessings (Berachot 35a)
  | netilatYadayim  -- (3) Washing Hands before eating bread (Shabbat 14b; Eruvin 21b)
  | eruv            -- (4) Eruv (Shabbat boundary/merging) (Eruvin 21b)
  | shabbatCandles  -- (5) Lighting Shabbat Candles (Shabbat 25b)
  | purim           -- (6) Purim (Megillah, Mishloach Manot, etc.) (Megillah 2a, 7a)
  | chanukah        -- (7) Chanukah lights (Shabbat 21b, 23a)
  deriving DecidableEq, Repr

/-- Exhaustive canonical list of all 7 Positive *Mitzvot De'Rabanan*. -/
def allMitzvotDeRabanan : List MitzvahDeRabanan :=
  [ .hallel
  , .berachot
  , .netilatYadayim
  , .eruv
  , .shabbatCandles
  , .purim
  , .chanukah ]

/--
**Theorem (`mitzvot_derabanan_count_eq_seven`):**
There are exactly 7 Positive *Mitzvot De'Rabanan*.
-/
theorem mitzvot_derabanan_count_eq_seven :
    allMitzvotDeRabanan.length = 7 := by
  decide

/--
**Theorem (`mitzvot_derabanan_pairwise_distinct`):**
All 7 entries in `allMitzvotDeRabanan` are pairwise distinct.
-/
theorem mitzvot_derabanan_pairwise_distinct :
    allMitzvotDeRabanan.Pairwise (· ≠ ·) := by
  decide

/--
**Theorem (`mitzvot_derabanan_complete`):**
Every constructor of `MitzvahDeRabanan` appears in `allMitzvotDeRabanan`.
-/
theorem mitzvot_derabanan_complete (m : MitzvahDeRabanan) :
    m ∈ allMitzvotDeRabanan := by
  cases m <;> decide

/--
Traditional total of 613 Biblical commandments (Makkot 23b) plus 7 Rabbinic
positive commandments = 620 (*Keter* / Crown; Bamidbar Rabbah 13:15).
-/
theorem biblical_plus_rabbinic_eq_620 :
    613 + allMitzvotDeRabanan.length = 620 := by
  decide

/-! ### Protective Fences (*Gezeirot / Seyag LaTorah*) as Safety-Margin Invariants -/

/--
A **Protective Fence (*Seyag LaTorah*)** (Avot 1:1; Lev 18:30; Yevamot 21a;
Book pp. 90, 94–97) is a Rabbinic boundary predicate `fenceForbidden` that
contains the entire Biblical prohibition `biblicalForbidden`.
-/
structure ProtectiveFence (Action : Type) where
  biblicalForbidden : Action → Prop
  fenceForbidden    : Action → Prop
  coversBiblical    : ∀ a, biblicalForbidden a → fenceForbidden a

/-- An action is safe under Biblical Torah law if it is not Biblically forbidden. -/
def SafeUnderTorah {A : Type} (f : ProtectiveFence A) (a : A) : Prop :=
  ¬ f.biblicalForbidden a

/-- An action is safe under the Rabbinic fence if it is not fenced out. -/
def SafeUnderFence {A : Type} (f : ProtectiveFence A) (a : A) : Prop :=
  ¬ f.fenceForbidden a

/--
**Theorem (`fence_guarantees_torah_safety`):**
Core safety-margin invariant of *Seyag LaTorah*: observing a valid protective
fence (`SafeUnderFence f a`) deductively guarantees never violating the
underlying Biblical prohibition (`SafeUnderTorah f a`).
-/
theorem fence_guarantees_torah_safety {A : Type} (f : ProtectiveFence A) (a : A)
    (hSafe : SafeUnderFence f a) : SafeUnderTorah f a := by
  intro hBib
  exact hSafe (f.coversBiblical a hBib)

/--
**Theorem (`nested_fence_composition_preserves_safety`):**
Composing an outer fence `f₂` around an inner fence `f₁` preserves the safety
invariant transitively (`SafeUnderFence f₂ a → SafeUnderFence f₁ a → SafeUnderTorah f₁ a`).
-/
theorem nested_fence_composition_preserves_safety {A : Type}
    (f₁ f₂ : ProtectiveFence A)
    (hNested : ∀ a, f₁.fenceForbidden a → f₂.fenceForbidden a)
    (a : A) (hSafe2 : SafeUnderFence f₂ a) :
    SafeUnderFence f₁ a ∧ SafeUnderTorah f₁ a := by
  have hSafe1 : SafeUnderFence f₁ a := fun h1 => hSafe2 (hNested a h1)
  exact ⟨hSafe1, fence_guarantees_torah_safety f₁ a hSafe1⟩

/--
**Theorem (`margin_tolerates_bounded_error`):**
Formalizes the book's peanut-allergy safety-margin analogy (Book p. 95):
If Biblical violation occurs at distance `0` (`dist a = 0`), and a fence enforces
a safety margin `m` (`dist a ≤ m` is fenced), then any agent operating safely
outside the fence (`dist a > m`) remains strictly safe from Biblical violation
even under an accidental slip of magnitude `ε ≤ m`.
-/
theorem margin_tolerates_bounded_error (dist margin err : Nat)
    (hOutsideFence : dist > margin)
    (hBoundedErr : err ≤ margin) :
    dist - err > 0 := by
  omega

/--
Concrete Book Example 1: **Poultry + Dairy Fence** (Chullin 104a–b, 113a;
Book pp. 90, 94–95). Biblical law forbids domesticated mammal meat + dairy;
the Sanhedrin fenced poultry + dairy to prevent accidental confusion.
-/
inductive FoodPairing where
  | redMeatAndDairy   -- Biblically forbidden (Exod 23:19, 34:26; Deut 14:21)
  | poultryAndDairy   -- Rabbinically fenced (Chullin 104a–b)
  | fishAndDairy      -- Permitted (outside fence)
  | pareveAndDairy    -- Permitted (outside fence)
  deriving DecidableEq, Repr

def meatDairyFence : ProtectiveFence FoodPairing where
  biblicalForbidden x := x = .redMeatAndDairy
  fenceForbidden x    := x = .redMeatAndDairy ∨ x = .poultryAndDairy
  coversBiblical _ hx := Or.inl hx

/--
**Theorem (`poultry_dairy_fence_has_strict_buffer`):**
The poultry+dairy fence covers the Biblical prohibition and provides a strict
non-empty buffer zone (`poultryAndDairy` is fenced while Biblically permitted).
-/
theorem poultry_dairy_fence_has_strict_buffer :
    (∀ x, SafeUnderFence meatDairyFence x → SafeUnderTorah meatDairyFence x) ∧
    (meatDairyFence.fenceForbidden .poultryAndDairy ∧
     SafeUnderTorah meatDairyFence .poultryAndDairy) := by
  refine ⟨fun x => fence_guarantees_torah_safety meatDairyFence x, Or.inr rfl, ?_⟩
  intro h
  cases h

/--
Concrete Book Example 2: **Nested *Yichud* (Seclusion) Fences** (Book p. 90 fn. 157;
Sanhedrin 21a–b; Avodah Zarah 36b).
- Biblical core: seclusion with biblically forbidden relations (*arayot*).
- King David & his court: extended to unmarried Jewish women.
- Court of Hillel & Shammai: extended to non-Jewish women as well.
-/
inductive SeclusionCase where
  | forbiddenRelation   -- Biblical *yichud*
  | unmarriedJewish     -- Fence added by King David's court
  | nonJewishWoman      -- Fence extended by Hillel & Shammai
  | permittedSpouse     -- Permitted (outside all fences)
  deriving DecidableEq, Repr

def yichudDavidFence : ProtectiveFence SeclusionCase where
  biblicalForbidden x := x = .forbiddenRelation
  fenceForbidden x    := x = .forbiddenRelation ∨ x = .unmarriedJewish
  coversBiblical _ hx := Or.inl hx

def yichudHillelShammaiFence : ProtectiveFence SeclusionCase where
  biblicalForbidden x := x = .forbiddenRelation
  fenceForbidden x    :=
    x = .forbiddenRelation ∨ x = .unmarriedJewish ∨ x = .nonJewishWoman
  coversBiblical _ hx := Or.inl hx

/--
**Theorem (`yichud_nested_fence_monotonicity`):**
Observing the full Hillel–Shammai *Yichud* fence strictly entails observing
both King David's fence and the underlying Biblical prohibition.
-/
theorem yichud_nested_fence_monotonicity (c : SeclusionCase)
    (hSafe : SafeUnderFence yichudHillelShammaiFence c) :
    SafeUnderFence yichudDavidFence c ∧ SafeUnderTorah yichudDavidFence c := by
  apply nested_fence_composition_preserves_safety yichudDavidFence yichudHillelShammaiFence
  · intro a ha
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact hSafe

/--
Concrete Book Example 3: ***Muktzeh* Fence on Shabbat** (Book p. 90 fn. 158;
Shabbat 123b). Refraining from moving set-aside tools/implements prevents
performing forbidden *melacha* (carrying or using craft tools on Shabbat).
-/
inductive ShabbatHandling where
  | performMelachaWithTool -- Biblically forbidden (Exod 31:15)
  | moveMuktzehTool        -- Rabbinically fenced (*muktzeh*)
  | handlePermittedItem    -- Permitted (outside fence)
  deriving DecidableEq, Repr

def muktzehFence : ProtectiveFence ShabbatHandling where
  biblicalForbidden x := x = .performMelachaWithTool
  fenceForbidden x    := x = .performMelachaWithTool ∨ x = .moveMuktzehTool
  coversBiblical _ hx := Or.inl hx

theorem muktzeh_preserves_shabbat_safety (a : ShabbatHandling)
    (h : SafeUnderFence muktzehFence a) : SafeUnderTorah muktzehFence a :=
  fence_guarantees_torah_safety muktzehFence a h

/--
Concrete Book Example 4: ***Kriyat HaTorah*** (Book p. 90 fn. 156; Bava Kamma 82a).
Instituting public Torah reading on Monday, Thursday, and Shabbat ensures that
no three consecutive days ever elapse without communal Torah engagement.
-/
def isReadingDay (dayMod7 : Nat) : Bool :=
  -- 0 = Sun, 1 = Mon, 2 = Tue, 3 = Wed, 4 = Thu, 5 = Fri, 6 = Shabbat
  dayMod7 == 1 || dayMod7 == 4 || dayMod7 == 6

/--
**Theorem (`kriyat_hatorah_no_three_day_gap`):**
For every day of the week `d ∈ {0..6}`, at least one of the next three days
(`d`, `d+1`, `d+2` modulo 7) is a Torah-reading day (Bava Kamma 82a: "they went
three days in the wilderness without water [Torah]", Exod 15:22).
-/
theorem kriyat_hatorah_no_three_day_gap :
    ∀ d : Fin 7,
      isReadingDay (d.val % 7) = true ∨
      isReadingDay ((d.val + 1) % 7) = true ∨
      isReadingDay ((d.val + 2) % 7) = true := by
  decide


/-! ============================================================================
## 4. *Lo BaShamayim Hi*, *Lo Tosif / Lo Tigra* & Timeless Torah (Book pp. 97–102)
============================================================================ -/

/--
Halakhic adjudication framework capturing **Deut 30:12 (*Lo BaShamayim Hi*)**
and **Bava Metzia 59b** (the Oven of Akhnai) together with **Exod 23:2**
(*Acharei Rabbim LeHatot* — follow the majority).
-/
structure AdjudicationState (Proposal : Type) where
  withinTorahFramework : Proposal → Prop  -- Respects fixed Sinai Torah axioms
  majorityApproved     : Proposal → Bool  -- Majority of authorized scholars (Exod 23:2)
  batKolSignal         : Proposal → Bool  -- Heavenly voice / ad hoc prophetic override

/--
Under *Lo BaShamayim Hi* (Deut 30:12; Bava Metzia 59b), a halakhic ruling is
binding iff it operates within the fixed Torah framework and is decided by
authorized majority — independent of ad hoc `batKolSignal` interventions.
-/
def validHalakhicRuling {Proposal : Type}
    (st : AdjudicationState Proposal) (p : Proposal) : Prop :=
  st.withinTorahFramework p ∧ st.majorityApproved p = true

/--
**Theorem (`lo_bashamayim_hi_bat_kol_independence`):**
Changing the heavenly-voice signal (`batKolSignal`) leaves `validHalakhicRuling`
strictly unchanged: Torah adjudication rests with authorized majority reasoning
inside the immutable Torah framework, not prophetic overrides (Bava Metzia 59b).
-/
theorem lo_bashamayim_hi_bat_kol_independence {Proposal : Type}
    (st : AdjudicationState Proposal) (altBatKol : Proposal → Bool) (p : Proposal) :
    validHalakhicRuling { st with batKolSignal := altBatKol } p ↔
    validHalakhicRuling st p := by
  rfl

/--
**Theorem (`majority_cannot_abrogate_core_torah`):**
Even a unanimous or majority vote cannot validate a proposal that steps outside
the immutable Biblical Torah framework (Deut 13:1; Rambam *Yesodei HaTorah* 9:1).
-/
theorem majority_cannot_abrogate_core_torah {Proposal : Type}
    (st : AdjudicationState Proposal) (p : Proposal)
    (hOutside : ¬ st.withinTorahFramework p) :
    ¬ validHalakhicRuling st p := by
  intro ⟨hIn, _⟩
  exact hOutside hIn

/--
Institutional authority rule for post-Sanhedrin eras (Book p. 96;
Mishnah Eduyot 1:5; Rambam *Hilchot Mamrim* 2:2):
Without an active, duly ordained Sanhedrin, no later authority may legislate
new universal Rabbinic enactments or annul prior Sanhedrin decrees.
-/
def canLegislateOrAnnulDecree (sanhedrinActive : Bool) : Bool :=
  sanhedrinActive

theorem post_sanhedrin_no_new_legislation :
    canLegislateOrAnnulDecree false = false := by
  rfl

/-! ### *Lo Tosif / Lo Tigra* (Deut 13:1) and Explicitly-Labeled Rabbinic Fences -/

/--
Normative origin tag of a Halakhic rule (Rambam *Hilchot Mamrim* 2:9;
Book pp. 94–95, 99).
-/
inductive NormOrigin where
  | deOraita   -- Permanent Biblical law from Sinai
  | deRabanan  -- Rabbinic enactment / protective fence under Deut 17:11 & Lev 18:30
  deriving DecidableEq, Repr

/-- A tagged legal corpus assigning each candidate norm its normative origin (if any). -/
abbrev TaggedCorpus (Law : Type) := Law → Option NormOrigin

/--
***Lo Tosif* & *Lo Tigra* Invariant (Deut 13:1):**
A transformation `c₀ ↦ c₁` respects both *Lo Tosif* ("do not add") and
*Lo Tigra* ("do not subtract") with respect to the Biblical Torah iff the set
of `deOraita` laws is strictly unchanged.
-/
def RespectsLoTosifLoTigra {Law : Type} (c₀ c₁ : TaggedCorpus Law) : Prop :=
  ∀ l : Law, c₁ l = some .deOraita ↔ c₀ l = some .deOraita

/--
Enacting an explicitly-labeled Rabbinic protective fence (`NormOrigin.deRabanan`)
for a currently unrestricted action `l₀`.
-/
def enactRabbinicFence {Law : Type} [DecidableEq Law]
    (c : TaggedCorpus Law) (l₀ : Law) : TaggedCorpus Law :=
  fun l => if l = l₀ ∧ c l₀ = none then some .deRabanan else c l

/--
**Theorem (`rabbinic_fence_respects_lo_tosif_lo_tigra`):**
(Book pp. 94–95; Rambam *Hilchot Mamrim* 2:9)
Because the Sages explicitly label protective fences as `deRabanan` rather than
claiming they are Biblical `deOraita` commands, enacting a protective fence
strictly satisfies BOTH *Lo Tosif* and *Lo Tigra*!
-/
theorem rabbinic_fence_respects_lo_tosif_lo_tigra {Law : Type} [DecidableEq Law]
    (c : TaggedCorpus Law) (l₀ : Law) :
    RespectsLoTosifLoTigra c (enactRabbinicFence c l₀) := by
  intro l
  unfold enactRabbinicFence
  by_cases h : l = l₀ ∧ c l₀ = none
  · rcases h with ⟨rfl, hnone⟩
    simp [hnone]
  · simp [h]

/--
Mislabeling a newly invented rule `l₀` (where `c l₀ = none`) as `deOraita`.
-/
def addMislabeledBiblicalRule {Law : Type} [DecidableEq Law]
    (c : TaggedCorpus Law) (l₀ : Law) : TaggedCorpus Law :=
  fun l => if l = l₀ then some .deOraita else c l

/--
**Theorem (`mislabeling_fence_violates_lo_tosif`):**
(Book p. 95; Rambam *Hilchot Mamrim* 2:9)
If someone declares a non-Biblical fence `l₀` (e.g., poultry+dairy) to be a
Biblical `deOraita` statute, that strictly violates `RespectsLoTosifLoTigra`.
-/
theorem mislabeling_fence_violates_lo_tosif {Law : Type} [DecidableEq Law]
    (c : TaggedCorpus Law) (l₀ : Law) (hNew : c l₀ = none) :
    ¬ RespectsLoTosifLoTigra c (addMislabeledBiblicalRule c l₀) := by
  intro hPres
  have h := (hPres l₀).mp (by simp [addMislabeledBiblicalRule])
  rw [hNew] at h
  cases h

/--
Abrogating an existing Biblical law `l₀` (setting its status to `none`).
-/
def abrogateLaw {Law : Type} [DecidableEq Law]
    (c : TaggedCorpus Law) (l₀ : Law) : TaggedCorpus Law :=
  fun l => if l = l₀ then none else c l

/--
**Theorem (`abrogating_mitzvah_violates_lo_tigra`):**
(Book pp. 99–100; Deut 13:1)
Removing any existing `deOraita` statute strictly violates `RespectsLoTosifLoTigra`
(violating *Lo Tigra* — "do not subtract").
-/
theorem abrogating_mitzvah_violates_lo_tigra {Law : Type} [DecidableEq Law]
    (c : TaggedCorpus Law) (l₀ : Law) (hBib : c l₀ = some .deOraita) :
    ¬ RespectsLoTosifLoTigra c (abrogateLaw c l₀) := by
  intro hPres
  have h := (hPres l₀).mpr hBib
  simp [abrogateLaw] at h

/--
Classical *Machloket* (using `Kernel.Machloket`) on the exact mechanism by which
Rabbinic protective fences harmonize with *Lo Tosif* (Deut 13:1):
- **Rambam** (*Hilchot Mamrim* 2:9): Explicit attribution as `deRabanan` (rather
  than claiming `deOraita` origin) ensures *Lo Tosif* is never violated.
- **Raavad** (*Hasagot* on *Mamrim* 2:9): *Lo Tosif* prohibits altering the
  prescribed internal structure of an existing mitzvah (e.g., 5 compartments in
  Tefillin or 5 species on Sukkot), whereas separate Rabbinic fences fall under
  the mandate of Lev 18:30 / Deut 17:11.
-/
def machloketLoTosifMechanism : Machloket String :=
  { topic      := "Mechanism harmonizing Rabbinic fences with Lo Tosif (Deut 13:1)"
    authorityA := "Rambam (Hilchot Mamrim 2:9)"
    readingA   := "Explicit labeling as De'Rabanan leaves the De'Oraita corpus invariant"
    authorityB := "Raavad (Hasagot on Mamrim 2:9)"
    readingB   := "Lo Tosif forbids altering an existing mitzvah's form, not enacting protective fences"
    source     := { kind := .commentary
                    ref  := "Rambam & Raavad, Mishneh Torah, Hilchot Mamrim 2:9"
                    note := "Two classical explanations of why protective fences do not violate Deut 13:1" } }

/-! ### Timeless Principles Applied to Novel Technologies (Book pp. 100–101) -/

/-- Representative subset of the 39 *Avot Melachot* (Mishnah Shabbat 7:2). -/
inductive MelachaCategory where
  | havarah   -- Kindling / combustion (Exod 35:3; Book p. 101)
  | bishul    -- Cooking / baking
  | kotev     -- Writing
  | boneh     -- Building
  deriving DecidableEq, Repr

/-- A technological action introduced in any historical era `eraIntroduced`. -/
structure TechAction where
  name           : String
  eraIntroduced  : Nat
  instantiates   : Option MelachaCategory
  deriving DecidableEq, Repr

/--
Principle-based applicability rule (Book p. 101; Eccl 12:12):
A timeless Torah principle prohibits any action — regardless of the era in which
the technology was invented — whose physical mechanism instantiates a prohibited
category.
-/
def prohibitedOnShabbat (act : TechAction) : Prop :=
  act.instantiates.isSome = true

def internalCombustionCar : TechAction :=
  { name          := "Pressing accelerator in internal-combustion automobile"
    eraIntroduced := 1886
    instantiates  := some .havarah }

/--
**Theorem (`timeless_principle_covers_novel_technology`):**
Even though an internal-combustion automobile was invented millennia after Sinai
(`eraIntroduced = 1886 > 0`), its combustion mechanism instantiates `havarah`
(kindling fire, Exod 35:3), so the timeless Shabbat prohibition applies directly
without modifying the Torah.
-/
theorem timeless_principle_covers_novel_technology :
    internalCombustionCar.eraIntroduced > 0 ∧
    prohibitedOnShabbat internalCombustionCar := by
  exact ⟨by decide, rfl⟩

/-! ### Epistemic Stance: Duty of Inquiry (*Da'at*) (Book pp. 101–102) -/

/--
Contrast highlighted in Book pp. 101–102 and Rambam *Yesodei HaTorah* 1:1
(*"Yesod ha-yesodot... leida"* — "to know"; Deut 4:39; Ezek 36:11).
-/
inductive EpistemicStance where
  | unexaminedAssertion  -- Acceptance without inquiry or evidence
  | evidentialInquiry    -- Investigation, questioning, and source-grounded knowledge (*da'at*)
  deriving DecidableEq, Repr

/-- Rambam's foundational imperative (*Yesodei HaTorah* 1:1): know, not merely assert. -/
def satisfiesDaatImperative (s : EpistemicStance) : Bool :=
  s == .evidentialInquiry

theorem daat_requires_inquiry :
    satisfiesDaatImperative .evidentialInquiry = true ∧
    satisfiesDaatImperative .unexaminedAssertion = false := by
  decide


/-! ============================================================================
## 5. Cross-Referenced Catalog & Verification
============================================================================ -/

/-- Rich catalog linking Book pp. 20–34 & 90–102 to Torah, Talmud, and Rambam. -/
def catalog : List Entry :=
  [ { id        := "P1B-01"
      title     := "Teleological Communication & Non-Contradiction of Claims"
      bookPages := "pp. 20-22"
      tier      := .deductive
      summary   := "If a purposeful Creator expects rational agents to fulfill an intended purpose, communication is required; contradictory core claims cannot jointly be sound."
      sources   :=
        [ { kind := .book,       ref := "The Indisputable Truth, pp. 20-22", note := "Purposeful creation, Deism critique, and logical non-contradiction" }
        , { kind := .commentary, ref := "Ramchal, Derech Hashem I:2",       note := "Teleological purpose of creation and divine communication" } ] }
  , { id        := "P1B-02"
      title     := "Covenant Immutability & Continuity Filter"
      bookPages := "pp. 22-29"
      tier      := .deductive
      summary   := "If Revelation R₁ carries an immutability clause, any later claim R₂ that simultaneously affirms R₁'s divine origin and permanently abrogates R₁'s binding laws creates a formal tension."
      sources   :=
        [ { kind := .book,       ref := "The Indisputable Truth, pp. 22-29",         note := "Comparative continuity criteria and eternal covenant verses" }
        , { kind := .torah,      ref := "Deuteronomy 13:1-5; Leviticus 26:44-45",    note := "Immutability of Torah; covenant never canceled" }
        , { kind := .torah,      ref := "I Samuel 12:22; 15:29; Malachi 3:6",        note := "God does not alter His covenant or abandon Israel" }
        , { kind := .talmud,     ref := "Yevamot 90b",                               note := "Distinction between permanent repeal and temporary hora'at sha'ah" }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 9:1-3",     note := "9th Principle: eternal validity of Torah; prophetic sign test" } ] }
  , { id        := "P1B-03"
      title     := "Private-Witness vs. National-Witness Revelation"
      bookPages := "pp. 27-30"
      tier      := .empirical
      summary   := "Structural separation between single-individual private witness claims, non-revelatory philosophies, and the mass national-witness Sinai event (~600,000 adult males / ~3 million total)."
      sources   :=
        [ { kind := .book,       ref := "The Indisputable Truth, pp. 27-30",     note := "Buddhism/unfalsifiable claims vs. mass revelation at Sinai" }
        , { kind := .torah,      ref := "Exodus 19:9, 19:18-19, 20:15-16",       note := "Entire nation witnesses Sinai revelation and Moses' prophecy" }
        , { kind := .torah,      ref := "Deuteronomy 4:32-36",                   note := "Unprecedented national auditory revelation" }
        , { kind := .commentary, ref := "Rabbi Yehudah HaLevi, Kuzari I:25, I:87", note := "Epistemic priority of national public witness over private report" }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 8:1-2", note := "Sinai national witness as ground of Moses' authentication" } ] }
  , { id        := "P1B-04"
      title     := "Oral Torah: Under-Specification & Operational Semantics"
      bookPages := "pp. 31-34"
      tier      := .deductive
      summary   := "Six Written statutes (Tefillin/Totafot, Tzitzit, Shabbat Melacha vs. Avodah, Brit Milah/Orlah, Yom Kippur Inuy, and Shechita) admit multiple syntactic readings; uniform communal observance requires an external operational semantics (OralTradition)."
      sources   :=
        [ { kind := .book,   ref := "The Indisputable Truth, pp. 31-34",                  note := "Six classic demonstrations that Written Torah requires Oral Torah" }
        , { kind := .torah,  ref := "Deut 6:8; Num 15:37-38; Exod 31:15",                 note := "Totafot, Tzitzit, and Shabbat Melacha" }
        , { kind := .torah,  ref := "Gen 17:11; Lev 19:23; Num 29:7; Deut 12:21",         note := "Orlah, Yom Kippur Inuy, and Shechita ('as I have commanded you')" }
        , { kind := .talmud, ref := "Eruvin 54b; Shabbat 73a; Menachot 34b-39b; Yoma 73b; Chullin 28a", note := "Sinai transmission process and canonical operational definitions" } ] }
  , { id        := "P1B-05"
      title     := "Sanhedrin Quorum, Qualifications & the 7 Positive Mitzvot De'Rabanan"
      bookPages := "pp. 90-93"
      tier      := .halakhic
      summary   := "The 71-member Great Sanhedrin (70 elders + Moses/Nasi) has an odd deadlock-free quorum, strict judicial qualifications, unbroken semicha, and instituted exactly 7 Positive Mitzvot De'Rabanan."
      sources   :=
        [ { kind := .book,       ref := "The Indisputable Truth, pp. 90-93",        note := "Sanhedrin structure, chain of Mesorah, and the 7 Rabbinic mitzvot" }
        , { kind := .torah,      ref := "Num 11:16-17; 27:22-23; Exod 18:21; Deut 1:13; 17:8-13", note := "70 elders, ordination, judicial virtues, and Lo Tasur mandate" }
        , { kind := .talmud,     ref := "Sanhedrin 2a, 17a; Shabbat 23a; Avot 1:1", note := "71-member court, Lo Tasur grounding for Rabbinic blessings, Mesorah chain" }
        , { kind := .commentary, ref := "Rambam, Intro to Mishneh Torah; Hilchot Sanhedrin 2:1-7", note := "Generational chain of transmission and judicial prerequisites" } ] }
  , { id        := "P1B-06"
      title     := "Protective Fences (Seyag LaTorah) as Safety-Margin Invariants"
      bookPages := "pp. 90, 94-97"
      tier      := .halakhic
      summary   := "Rabbinic protective fences (Kriyat HaTorah, nested Yichud, Muktzeh, poultry+dairy) satisfy BiblicalForbidden ⊆ FenceForbidden, guaranteeing zero Biblical transgressions and bounded error tolerance."
      sources   :=
        [ { kind := .book,   ref := "The Indisputable Truth, pp. 90, 94-97",            note := "Four classical fences and peanut-allergy safety-margin analogy" }
        , { kind := .torah,  ref := "Leviticus 18:30",                                  note := "U'shmartem et mishmarti — safeguard My charge" }
        , { kind := .talmud, ref := "Avot 1:1; Yevamot 21a; Bava Kamma 82a; Sanhedrin 21a; Shabbat 123b; Chullin 104a", note := "Fence mandate, Mon/Thu/Shabbat reading, Yichud, Muktzeh, poultry+dairy" } ] }
  , { id        := "P1B-07"
      title     := "Lo BaShamayim Hi, Lo Tosif / Lo Tigra & Timeless Applicability"
      bookPages := "pp. 96-102"
      tier      := .halakhic
      summary   := "Halakhic adjudication follows authorized majority within the fixed Torah rather than heavenly voices (Deut 30:12; BM 59b); explicitly tagging fences as De'Rabanan satisfies Lo Tosif/Lo Tigra (Deut 13:1); timeless principles cover novel technologies and require evidential inquiry (da'at)."
      sources   :=
        [ { kind := .book,       ref := "The Indisputable Truth, pp. 96-102",           note := "Denominations, immutability verses, combustion on Shabbat, and da'at" }
        , { kind := .torah,      ref := "Deut 13:1; 29:28; 30:12; Exod 23:2; 35:3; Ezek 36:11", note := "Lo Tosif/Lo Tigra, Lo BaShamayim Hi, majority rule, fire on Shabbat, knowledge" }
        , { kind := .talmud,     ref := "Bava Metzia 59b; Eduyot 1:5; Shabbat 73a",     note := "Oven of Akhnai, court annulment limits, 39 Melachot categories" }
        , { kind := .commentary, ref := "Rambam, Hilchot Mamrim 2:2, 2:9; Yesodei HaTorah 1:1", note := "Distinction between De'Rabanan fences and Lo Tosif; imperative to know" } ] }
  ]

/-- Verify that every catalog entry in Part 1B is properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Part1.ReligionsAndOralLaw
