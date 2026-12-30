import TorahAxioms.Kernel
import TorahAxioms.Philosophy

/-!
# Maimonides' 26 Propositions, Proof-by-Cases & Necessary Existence

A formalization of the medieval Jewish philosophical gold standard behind
*The Indisputable Truth* (Part 1, First Cause & Maimonidean Unity):

- **Maimonides (Rambam), *Guide for the Perplexed* (*Moreh Nevukhim*):**
  - Part II, Introduction — The 26 Aristotelian Propositions (25 demonstrated + 1 provisional)
  - Part II, Chapter 1 — The Four Philosophical Proofs (especially Proof 1 & Proof 3)
  - Part II, Chapter 2 — Maimonides' Proof-by-Cases (Creation-in-Time vs. Eternity)
  - Part I, Chapter 58 — Negative Theology (*To'arei HaShlilah*)
- **Maimonides, *Mishneh Torah, Hilchot Yesodei HaTorah* 1:1–7:**
  - The Primary Being (*Matzuy Rishon*), asymmetric ontological dependence,
    incorporeality, and absolute unity.

## Why Maimonides' Architecture Surpasses Pop-Apologetics
Simplified modern apologetics (like the medieval *Mutakallimun* critiqued in *Guide* I:71)
often stake monotheism entirely on proving that the universe had a temporal beginning
("Big Bang ⇒ Creator"). Maimonides recognizes the vulnerability of that single-branch
strategy and builds a far stronger **proof-by-cases** (*Guide* II:2):
- **Case 1 (Creation in Time):** A universe brought into existence after non-existence
  requires an external Creator (Prop 18).
- **Case 2 (Provisional Eternity — Prop 26):** Even if one grants Aristotle's hypothesis
  of eternal time and motion, contingent/moving reality still entails an incorporeal,
  absolutely simple, unique **Necessary Existent** (*Mechuyav HaMetziut*).

Thus the existence, unity, and incorporeality of God follow **independently of whether
the universe is finite or infinite in age**.

All proofs compile in pure Lean 4.34 (`Init` + `TorahAxioms.Kernel` + `TorahAxioms.Philosophy`),
with zero `sorry`, zero custom `axiom`, and transparent isolation of every modal/metaphysical
premise.
-/

namespace TorahAxioms.Philosophy.Rambam26Propositions

open TorahAxioms
open TorahAxioms.Philosophy

/-!
===============================================================================
## Part A: Catalog of All 26 Propositions (*Guide for the Perplexed*, Part II Intro)
===============================================================================
Rambam opens Part II of the *Guide* by stating 25 propositions established in
Aristotle's *Physics* and *Metaphysics*, plus 1 proposition (Prop 26: eternity of
time and motion) that Rambam explicitly does **not** accept as true, yet admits
provisionally as a hypothesis so that his proof of God's existence, unity, and
incorporeality holds even under his opponent's strongest premise.
-/

section Propositions26

/-- Epistemic status assigned by Maimonides in *Guide* II, Introduction. -/
inductive PropEpistemicStatus where
  | demonstrated          -- Accepted by Rambam as demonstrated by Aristotle & the Peripatetics (Props 1–25)
  | provisionalHypothesis -- Admitted only hypothetically by Rambam for proof-by-cases (Prop 26)
  deriving DecidableEq, Repr

/-- Thematic grouping of the 26 Propositions in Rambam's philosophical architecture. -/
inductive PropCategory where
  | finitudeAndRegress                 -- Props 1–3
  | changeAndMotion                    -- Props 4–9, 13–15, 17
  | corporealityAndForce               -- Props 10–12, 16
  | potentialityNecessityAndComposition -- Props 18–25
  | provisionalEternity                -- Prop 26
  deriving DecidableEq, Repr

/-- All 26 Propositions of Maimonides' *Guide for the Perplexed*, Part II, Introduction
(following Friedlander's English translation and Ibn Tibbon's Hebrew structure). -/
inductive Prop26 where
  | p1  -- Prop I: No actual infinite magnitude exists.
  | p2  -- Prop II: No infinite number of co-existing finite magnitudes exists.
  | p3  -- Prop III: No infinite series of causes and effects exists (even incorporeal Intelligences).
  | p4  -- Prop IV: Four categories of change: substance, quantity, quality, and place.
  | p5  -- Prop V: Motion implies change and transition from potentiality to actuality.
  | p6  -- Prop VI: Motion is essential, accidental, externally forced, or by participation.
  | p7  -- Prop VII: Everything changeable is divisible and corporeal; the indivisible cannot move.
  | p8  -- Prop VIII: Accidental motion must come to rest; it cannot continue forever.
  | p9  -- Prop IX: A body moves another body only while itself being in motion.
  | p10 -- Prop X: Whatever resides in a body is either an accident or an essential form (a bodily force).
  | p11 -- Prop XI: Forces in a body either divide with it (color) or are indivisible (soul/intellect).
  | p12 -- Prop XII: A force distributed throughout a finite body is finite.
  | p13 -- Prop XIII: Only circular locomotion can be continuous.
  | p14 -- Prop XIV: Locomotion is first in the natural order of changes.
  | p15 -- Prop XV: Time is an accident joined to motion; the unmoved has no relation to time.
  | p16 -- Prop XVI: Purely incorporeal beings cannot be numbered except as causes and effects.
  | p17 -- Prop XVII: Everything in motion has a moving agent (external or internal).
  | p18 -- Prop XVIII: Everything passing from potentiality to actuality requires an external agent.
  | p19 -- Prop XIX: Everything whose existence has causes has in itself merely possible existence.
  | p20 -- Prop XX: Whatever has necessary existence in itself has no cause whatever.
  | p21 -- Prop XXI: Every composite of two elements has their composition as cause of its existence.
  | p22 -- Prop XXII: Every body is composed of matter and form and subject to accidents.
  | p23 -- Prop XXIII: Whatever includes potentiality/possibility may at some time lack existence.
  | p24 -- Prop XXIV: Whatever is potentially something is necessarily material.
  | p25 -- Prop XXV: Every compound substance (matter + form) requires an agent/motor; matter does not self-move.
  | p26 -- Prop XXVI (Provisional): Time and motion are eternal, constant, and in actual existence.
  deriving DecidableEq, Repr

/-- Ordinal number (1–26) of each proposition in *Guide* II, Introduction. -/
def Prop26.number : Prop26 → Nat
  | .p1  => 1  | .p2  => 2  | .p3  => 3  | .p4  => 4  | .p5  => 5
  | .p6  => 6  | .p7  => 7  | .p8  => 8  | .p9  => 9  | .p10 => 10
  | .p11 => 11 | .p12 => 12 | .p13 => 13 | .p14 => 14 | .p15 => 15
  | .p16 => 16 | .p17 => 17 | .p18 => 18 | .p19 => 19 | .p20 => 20
  | .p21 => 21 | .p22 => 22 | .p23 => 23 | .p24 => 24 | .p25 => 25
  | .p26 => 26

/-- Whether Rambam accepts the proposition as demonstrated (1–25) or provisional (26). -/
def Prop26.status : Prop26 → PropEpistemicStatus
  | .p26 => .provisionalHypothesis
  | _    => .demonstrated

/-- Thematic category of each proposition. -/
def Prop26.category : Prop26 → PropCategory
  | .p1 | .p2 | .p3 => .finitudeAndRegress
  | .p4 | .p5 | .p6 | .p7 | .p8 | .p9 | .p13 | .p14 | .p15 | .p17 => .changeAndMotion
  | .p10 | .p11 | .p12 | .p16 => .corporealityAndForce
  | .p18 | .p19 | .p20 | .p21 | .p22 | .p23 | .p24 | .p25 => .potentialityNecessityAndComposition
  | .p26 => .provisionalEternity

/-- Concise summary of each of the 26 Propositions. -/
def Prop26.summary : Prop26 → String
  | .p1  => "An actual infinite magnitude is impossible."
  | .p2  => "Co-existence of an infinite number of finite magnitudes is impossible."
  | .p3  => "An infinite series of causes and effects is impossible, even among incorporeal beings."
  | .p4  => "Change occurs in four categories: substance, quantity, quality, and place."
  | .p5  => "Motion implies change and transition from potentiality to actuality."
  | .p6  => "Motion is essential, accidental, externally forced, or by participation."
  | .p7  => "Whatever changes is divisible and corporeal; the indivisible cannot move."
  | .p8  => "Accidental motion must come to rest and cannot continue forever."
  | .p9  => "A corporeal mover sets another body in motion only by moving itself."
  | .p10 => "Whatever resides in a body is an accident or essential form—a bodily force."
  | .p11 => "Bodily forces either divide with the body (accidents) or are indivisible (soul/intellect)."
  | .p12 => "A force occupying all parts of a finite body is finite."
  | .p13 => "No change can be continuous except circular locomotion."
  | .p14 => "Locomotion is first in the natural order of changes."
  | .p15 => "Time is an accident joined to motion; unmoved beings have no relation to time."
  | .p16 => "Purely incorporeal beings cannot be counted except as causes and effects."
  | .p17 => "Whatever moves requires a moving agent, external or internal."
  | .p18 => "Everything passing from potentiality to actuality requires an external agent."
  | .p19 => "Whatever owes its existence to causes has in itself merely possible existence."
  | .p20 => "Whatever has necessary existence in itself has no cause whatever."
  | .p21 => "Every composite has its composition as cause of existence and is not necessary in itself."
  | .p22 => "Every corporeal body is composed of matter and form and subject to accidents."
  | .p23 => "Whatever includes potentiality/possibility may at some time lack actual existence."
  | .p24 => "Whatever is potentially something is necessarily material."
  | .p25 => "Every compound substance needs a motor to prepare matter for form; matter does not self-move."
  | .p26 => "[Provisional] Time and motion are eternal, constant, and in actual existence."

/-- Canonical ordered list of all 26 Propositions. -/
def allProps26 : List Prop26 :=
  [ .p1,  .p2,  .p3,  .p4,  .p5,  .p6,  .p7,  .p8,  .p9,  .p10
  , .p11, .p12, .p13, .p14, .p15, .p16, .p17, .p18, .p19, .p20
  , .p21, .p22, .p23, .p24, .p25, .p26 ]

/-- The 25 Aristotelian propositions accepted by Rambam as demonstrated. -/
def demonstratedProps25 : List Prop26 :=
  allProps26.filter (fun p => p.status == .demonstrated)

/-- The single provisional proposition (Prop 26: Eternity of time and motion). -/
def provisionalProps1 : List Prop26 :=
  allProps26.filter (fun p => p.status == .provisionalHypothesis)

/-- There are exactly 26 propositions in *Guide* Part II, Introduction. -/
theorem allProps26_length : allProps26.length = 26 := by decide

/-- Exactly 25 propositions belong to the demonstrated Peripatetic core. -/
theorem demonstratedProps25_length : demonstratedProps25.length = 25 := by decide

/-- Exactly 1 proposition (Prop 26) is admitted provisionally. -/
theorem provisionalProps1_length : provisionalProps1.length = 1 := by decide

/-- Rambam's explicit structural split: 25 demonstrated + 1 provisional = 26. -/
theorem aristotelian_core_25_plus_provisional_1 :
    demonstratedProps25.length + provisionalProps1.length = 26 := by decide

/-- Proposition 26 is the unique provisional hypothesis in the list. -/
theorem prop26_is_unique_provisional : provisionalProps1 = [.p26] := by decide

/-- The list is strictly numbered 1 through 26 in canonical order. -/
theorem allProps26_numbered_1_to_26 :
    allProps26.map Prop26.number = List.range' 1 26 := by decide

/-- Every constructor of `Prop26` appears in `allProps26`. -/
theorem allProps26_exhaustive (p : Prop26) : p ∈ allProps26 := by
  cases p <;> decide

end Propositions26


/-!
===============================================================================
## Part B: Maimonides' Proof-by-Cases (*Guide* II:1–2; *Yesodei HaTorah* 1:5)
===============================================================================
In *Guide* II:2 (§1), Maimonides unveils his signature strategic innovation:
  "The fifth essence, i.e., the heavenly spheres, must either be transient...
   or, as our opponent assumes, it must be eternal. If the spheres are transient,
   then God is their Creator... If, on the other hand, the heavenly spheres be
   eternal, with a regular perpetual motion, the cause of this perpetual motion,
   according to the Propositions enumerated in the Introduction, must be
   something that is neither a body, nor a force residing in a body, and that
   is God, praised be His name!"

We formalize:
1. The **Case 1 sub-proof** (Creation in Time + Prop 18 + Prop 3 ⇒ Uncaused Creator).
2. The **Case 2 sub-proof** (First Proof 4-way elimination over an eternally moving sphere,
   *Guide* II:1 §§2–7; *Yesodei HaTorah* 1:5).
3. The **Master Proof-by-Cases Theorem** (`maimonides_exists_regardless_of_eternity`).
4. A **Countermodel** contrasting Rambam's two-branch proof with single-branch
   pop-apologetics / Kalam methods (*Guide* I:71).
-/

section ProofByCases

/--
**Prop 3 Entails No Self-Origination (*Guide* II:2 §1 & Prop 3):**
A well-founded causal relation admits no self-caused entity (`∀ x, ¬ Causes x x`).
-/
theorem prop3_implies_no_self_causation {U : Type} (Causes : U → U → Prop)
    (hProp3 : WellFounded Causes) : ∀ x : U, ¬ Causes x x := by
  intro x
  exact hProp3.induction (C := fun y => ¬ Causes y y) x fun y ih hyy => ih y hyy hyy

/--
**Case 1 Sub-Proof (Creation in Time — *Guide* II:2 §1, Prop 18 & Prop 3):**
Suppose the cosmos `w` came into existence after non-existence (`CameIntoExistence w`),
every newly originated entity requires an actualizer (Prop 18), and causal chains
have no infinite regress (Prop 3: `WellFounded Actualizes`, which also rules out
self-origination). Then there exists an uncaused `UltimateSource` distinct from `w`.
-/
theorem created_in_time_yields_uncaused_creator {U : Type}
    (Actualizes : U → U → Prop) (CameIntoExistence : U → Prop) (w : U)
    (hCreated : CameIntoExistence w)
    (hProp18 : ∀ x, CameIntoExistence x → ∃ y, Actualizes y x)
    (hProp3 : WellFounded Actualizes) :
    ∃ g : U, Uncaused Actualizes g ∧ g ≠ w := by
  obtain ⟨y, hy⟩ := hProp18 w hCreated
  obtain ⟨g, hg⟩ := exists_uncaused_cause Actualizes ⟨y⟩ hProp3
  refine ⟨g, hg, ?_⟩
  intro hgw
  subst hgw
  exact hg y hy

/--
**Rambam's First Proof — Exhaustive 4-Way Classification of the Prime Mover
(*Guide* II:1 §§2–7; Props 1, 2, 6, 8, 9, 10, 11, 12, 17, 26):**
Whatever moves the celestial sphere continuously must be one of four kinds:
1. A corporeal object external to the sphere;
2. An incorporeal being separate from the sphere;
3. A force distributed throughout the sphere's finite body;
4. An indivisible force residing within the sphere (like a soul in a body).
-/
inductive SphereMoverKind where
  | corporealExternal   -- Ruled out by Prop 9 + Prop 2 (infinite regress of moving bodies)
  | incorporealSeparate -- The sole surviving candidate (God, Prime Mover)
  | distributedBodily   -- Ruled out by Prop 1 + Prop 11 + Prop 12 (finite body ⇒ finite force)
  | indivisibleInBody   -- Ruled out by Prop 6 + Prop 8 (accidental motion must come to rest)
  deriving DecidableEq, Repr

/--
**Case 2 Sub-Proof (First Proof Elimination under Eternal Motion — *Guide* II:1 §§2–7):**
Under Prop 26 (eternal continuous motion of the sphere), eliminating:
- `corporealExternal` (Prop 9 + Prop 2: no infinite co-existing corporeal movers),
- `distributedBodily` (Prop 1 + Prop 12: finite body cannot exert infinite force),
- `indivisibleInBody` (Prop 6 + Prop 8: accidental motion must eventually cease),
forces the Prime Mover to be **incorporeal and separate from matter**.
-/
theorem first_proof_eliminates_corporeal_movers
    (m : SphereMoverKind)
    (hNoInfiniteBodies : m ≠ .corporealExternal)
    (hFiniteBodyFiniteForce : m ≠ .distributedBodily)
    (hAccidentalMotionStops : m ≠ .indivisibleInBody) :
    m = .incorporealSeparate := by
  cases m with
  | corporealExternal => exact False.elim (hNoInfiniteBodies rfl)
  | incorporealSeparate => rfl
  | distributedBodily => exact False.elim (hFiniteBodyFiniteForce rfl)
  | indivisibleInBody => exact False.elim (hAccidentalMotionStops rfl)

/--
**Maimonides' Master Proof-by-Cases (*Guide* II:1 & II:2 §1):**
Whether the universe was created in time (`CreatedInTime`) OR is eternal (`EternalUniverse`,
Prop 26), an `UltimateSource` (Necessary Existent / Prime Cause) exists.
-/
theorem maimonides_exists_regardless_of_eternity
    {U : Type} (CreatedInTime EternalUniverse : Prop) (UltimateSource : U → Prop)
    (hCase1 : CreatedInTime → ∃ g : U, UltimateSource g)
    (hCase2 : EternalUniverse → ∃ g : U, UltimateSource g)
    (hDichotomy : CreatedInTime ∨ EternalUniverse) :
    ∃ g : U, UltimateSource g := by
  cases hDichotomy with
  | inl hCreated => exact hCase1 hCreated
  | inr hEternal => exact hCase2 hEternal

/--
**Excluded-Middle Specialization of Rambam's Proof-by-Cases:**
When `EternalUniverse` is simply `¬ CreatedInTime`, no cosmological premise is
needed at all to discharge the dichotomy—`Classical.em` suffices!
-/
theorem maimonides_exists_by_excluded_middle
    {U : Type} (CreatedInTime : Prop) (UltimateSource : U → Prop)
    (hCase1 : CreatedInTime → ∃ g : U, UltimateSource g)
    (hCase2 : ¬ CreatedInTime → ∃ g : U, UltimateSource g) :
    ∃ g : U, UltimateSource g :=
  maimonides_exists_regardless_of_eternity
    CreatedInTime (¬ CreatedInTime) UltimateSource hCase1 hCase2 (Classical.em CreatedInTime)

/--
**Why Pop-Apologetics / Kalam Is Fragile Compared to Rambam (*Guide* I:71, II Intro):**
A single-branch argument (`CreatedInTime → ∃ g, UltimateSource g`) is satisfiable
in a model where `EternalUniverse` (`¬ CreatedInTime`) holds and NO `UltimateSource`
exists! Without Rambam's second branch (showing that even an eternal universe requires
a Necessary Existent), proving `∃ g, UltimateSource g` remains hostage to empirical
cosmological disputes over whether time had a beginning.
-/
theorem single_branch_apologetic_fragile_under_eternity :
    ∃ (U : Type) (CreatedInTime : Prop) (UltimateSource : U → Prop),
      (CreatedInTime → ∃ g : U, UltimateSource g) ∧
      ¬ CreatedInTime ∧
      ¬ (∃ g : U, UltimateSource g) := by
  refine ⟨Unit, False, fun _ => False, False.elim, id, ?_⟩
  rintro ⟨_, h⟩
  exact h

end ProofByCases


/-!
===============================================================================
## Part C: Rambam's 3rd Proof — Contingency vs. Necessity
(*Guide* II:1 §§11–12; *Mishneh Torah, Yesodei HaTorah* 1:1–3)
===============================================================================
Derived from Aristotle via Avicenna (Ibn Sina), Rambam calls this a proof
"the correctness of which is not doubted, disputed, or rejected, except by those
who have no knowledge of the method of proof" (*Guide* II:1 §12).

Structure of the proof:
1. Many things manifestly exist now (`∃ x, ExistsAt x now`).
2. **3-Way Trichotomy** over existing beings (`Necessary` vs. `Contingent`):
   - Case 1: All beings are ungenerated & incorruptible (`Necessary`) — refuted by
     observed change (things come into being and perish).
   - Case 2: All beings are generated & corruptible (`Contingent`) — refuted by
     Rambam's explicit modal bridge:
       (a) *Species-Level Plenitude over Infinite Time*: if universal non-existence
           is genuinely possible across all beings, it is realized at some past time `t₀`.
       (b) *Ex Nihilo Nihil Fit*: once nothing exists at `t₀`, nothing can bring
           anything back into existence later (`now`).
       Contradicts `∃ x, ExistsAt x now`!
   - Case 3 (Sole Survivor): Some beings are contingent and **at least one being is
     eternal/necessary** (`∃ e, status e = .necessary`).
3. **Avicennian Refinement (*Guide* II:1 §12; Props 3, 19, 20):**
   That necessary being is either *necessary in itself* (`NecessaryInItself`, Prop 20),
   or *necessary through an external cause* (Prop 19), whose causal chain terminates
   (Prop 3) in a being **Necessary in Itself** (*Mechuyav HaMetziut*).

We also construct an explicit **countermodel** (`overlapping_contingent_without_plenitude`)
showing why the species-level Plenitude premise is genuinely load-bearing!
-/

section ThirdProof

/-- Modal ontological status of an entity in Rambam's 3rd Proof (*Guide* II:1 §11). -/
inductive ModalStatus where
  | necessary   -- AlwaysExists: without beginning or end, not subject to corruption
  | contingent  -- SometimesExistsSometimesNot: generated & corruptible (possible of existence)
  | impossible  -- AlwaysAbsent: never exists
  deriving DecidableEq, Repr

/--
**Rambam's 3-Way Trichotomy (*Guide* II:1 §11):**
Given a class of actual beings (none of which is `impossible`), one of three
cases must hold:
1. All beings are `necessary` (no generation or corruption);
2. All beings are `contingent` (all subject to generation and corruption);
3. Some beings are `necessary` AND some beings are `contingent`.
-/
theorem rambam_trichotomy {U : Type} (status : U → ModalStatus)
    (hNoImp : ∀ x : U, status x ≠ .impossible) :
    (∀ x : U, status x = .necessary) ∨
    (∀ x : U, status x = .contingent) ∨
    ((∃ x : U, status x = .necessary) ∧ (∃ y : U, status y = .contingent)) := by
  have hbin : ∀ x : U, status x = .necessary ∨ status x = .contingent := by
    intro x
    cases hx : status x with
    | necessary => exact Or.inl rfl
    | contingent => exact Or.inr rfl
    | impossible => exact False.elim (hNoImp x hx)
  by_cases hAllNec : ∀ x : U, status x = .necessary
  · exact Or.inl hAllNec
  · by_cases hAllCont : ∀ x : U, status x = .contingent
    · exact Or.inr (Or.inl hAllCont)
    · right; right
      constructor
      · apply Classical.byContradiction
        intro hNoNec
        apply hAllCont
        intro x
        cases hbin x with
        | inl hn => exact False.elim (hNoNec ⟨x, hn⟩)
        | inr hc => exact hc
      · apply Classical.byContradiction
        intro hNoCont
        apply hAllNec
        intro x
        cases hbin x with
        | inl hn => exact hn
        | inr hc => exact False.elim (hNoCont ⟨x, hc⟩)

/-- Over any non-empty domain, Case 1 (all necessary) and Case 2 (all contingent)
are strictly mutually exclusive. -/
theorem rambam_cases_1_and_2_exclusive {U : Type} (status : U → ModalStatus)
    (hne : Nonempty U) :
    ¬ ((∀ x : U, status x = .necessary) ∧ (∀ x : U, status x = .contingent)) := by
  rintro ⟨hNec, hCont⟩
  let ⟨u⟩ := hne
  have h1 := hNec u
  have h2 := hCont u
  rw [h1] at h2
  cases h2

/--
**Stage 1 of Rambam's 3rd Proof (Existence of an Indestructible/Necessary Being — *Guide* II:1 §11):**
Surfacing EVERY premise transparently:
- `hObsNow`: Something actually exists at time `now` ("we see things existing, and find ourselves in existence").
- `hObsChange`: At least one observed thing is contingent (subject to generation and destruction).
- `hPlenitude`: Rambam's explicit species-level Plenitude principle (*Guide* II:1 §11:
  "that which is enunciated of a whole class of things as possible is necessarily actual"):
  if EVERY being were contingent, there would exist a past time `t₀ ≤ now` at which nothing existed.
- `hExNihilo`: Once nothing exists at `t₀`, nothing can come into existence at any later time `t₁ ≥ t₀`.
Conclusion: There exists a being whose modal status is `necessary`!
-/
theorem third_proof_stage1_eternal_being {U : Type}
    (status : U → ModalStatus)
    (ExistsAt : U → Nat → Prop)
    (now : Nat)
    (hNoImp : ∀ x : U, status x ≠ .impossible)
    (hObsNow : ∃ x : U, ExistsAt x now)
    (hObsChange : ∃ y : U, status y = .contingent)
    (hPlenitude : (∀ x : U, status x = .contingent) → ∃ t₀ : Nat, t₀ ≤ now ∧ ∀ x : U, ¬ ExistsAt x t₀)
    (hExNihilo : ∀ t₀ t₁ : Nat, t₀ ≤ t₁ → (∀ x : U, ¬ ExistsAt x t₀) → ∀ x : U, ¬ ExistsAt x t₁) :
    ∃ e : U, status e = .necessary := by
  obtain ⟨x₀, hx₀⟩ := hObsNow
  have htri := rambam_trichotomy status hNoImp
  rcases htri with hCase1 | hCase2 | ⟨hNec, _⟩
  · -- Case 1: All things are necessary — refuted by observed change
    obtain ⟨y, hy⟩ := hObsChange
    have hyn : status y = .necessary := hCase1 y
    rw [hy] at hyn
    cases hyn
  · -- Case 2: All things are contingent — refuted by Plenitude + Ex Nihilo Nihil Fit
    obtain ⟨t₀, hle, hEmpty⟩ := hPlenitude hCase2
    have hEmptyNow := hExNihilo t₀ now hle hEmpty x₀
    exact False.elim (hEmptyNow hx₀)
  · -- Case 3: Some being is necessary!
    exact hNec

/--
**Avicennian / Maimonidean Distinction (*Guide* II:1 §12; Props 19 & 20):**
An eternally existing being `e` is either:
- **Necessary in Itself** (*Mechuyav HaMetziut beChinat Atzmo*, Prop 20): uncaused (`Uncaused Sustains e`); or
- **Necessary through Another** (Prop 19): sustained by some external cause (`∃ c, Sustains c e`).
-/
def NecessaryInItself {U : Type} (Sustains : U → U → Prop) (g : U) : Prop :=
  Uncaused Sustains g

/--
**Full Theorem — Rambam's 3rd Proof (`third_proof_necessary_existent`, *Guide* II:1 §§11–12):**
Combining Stage 1 (elimination of Case 1 and Case 2) with Stage 2 (Prop 3 well-foundedness
of ontological sustenance + Prop 19/20 distinction between necessary-in-itself and
necessary-through-another):
There exists a **Necessary Existent in Itself** (`NecessaryInItself Sustains g`,
*Mechuyav HaMetziut*) whose existence does not depend on any external cause!
-/
theorem third_proof_necessary_existent {U : Type}
    (status : U → ModalStatus)
    (ExistsAt : U → Nat → Prop)
    (Sustains : U → U → Prop)
    (now : Nat)
    (hNoImp : ∀ x : U, status x ≠ .impossible)
    (hObsNow : ∃ x : U, ExistsAt x now)
    (hObsChange : ∃ y : U, status y = .contingent)
    (hPlenitude : (∀ x : U, status x = .contingent) → ∃ t₀ : Nat, t₀ ≤ now ∧ ∀ x : U, ¬ ExistsAt x t₀)
    (hExNihilo : ∀ t₀ t₁ : Nat, t₀ ≤ t₁ → (∀ x : U, ¬ ExistsAt x t₀) → ∀ x : U, ¬ ExistsAt x t₁)
    (hProp3 : WellFounded Sustains)
    (hNecClosedUpward : ∀ c e : U, Sustains c e → status e = .necessary → status c = .necessary) :
    ∃ g : U, status g = .necessary ∧ NecessaryInItself Sustains g := by
  obtain ⟨e₀, he₀⟩ :=
    third_proof_stage1_eternal_being status ExistsAt now hNoImp hObsNow hObsChange hPlenitude hExNihilo
  -- Walk upward along `Sustains` via well-founded induction until reaching an uncaused necessary being
  have hStep : ∀ e : U, status e = .necessary →
      ∃ g : U, status g = .necessary ∧ NecessaryInItself Sustains g := by
    intro e
    refine hProp3.induction (C := fun y => status y = .necessary →
      ∃ g : U, status g = .necessary ∧ NecessaryInItself Sustains g) e ?_
    intro y ih hyNec
    cases Classical.em (Uncaused Sustains y) with
    | inl hUnc => exact ⟨y, hyNec, hUnc⟩
    | inr hNotUnc =>
      have hex : ∃ c, Sustains c y :=
        Classical.byContradiction fun hnone =>
          hNotUnc (fun x hx => hnone ⟨x, hx⟩)
      obtain ⟨c, hc⟩ := hex
      exact ih c hc (hNecClosedUpward c y hc hyNec)
  exact hStep e₀ he₀

/--
**Illuminating Countermodel (Why Rambam's Plenitude Premise Is Load-Bearing):**
Consider an infinite chain of overlapping contingent generations `U := Nat` where
entity `n` exists strictly during the finite interval `[n, n + 1]`:
- Every individual entity `n` is finite/contingent (starts at `n`, perishes by `n + 2`);
- Yet at EVERY time `t : Nat`, entity `t` exists (`ExistsAt t t`), so universal
  non-existence NEVER occurs!
This countermodel proves formally why Rambam's 3rd Proof genuinely relies on the
species-level Plenitude step ("universal non-existence is realized at some time `t₀`"),
rather than merely individual perishability.
-/
theorem overlapping_contingent_beings_without_plenitude :
    ∃ (U : Type) (ExistsAt : U → Nat → Prop),
      (∀ u : U, ∃ t_dead : Nat, ¬ ExistsAt u t_dead) ∧
      (∀ t : Nat, ∃ u : U, ExistsAt u t) := by
  refine ⟨Nat, fun u t => u ≤ t ∧ t ≤ u + 1, ?_, ?_⟩
  · intro u
    refine ⟨u + 2, ?_⟩
    intro ⟨_, hle⟩
    omega
  · intro t
    exact ⟨t, Nat.le_refl t, Nat.le_succ t⟩

/--
**Yesodei HaTorah 1:1–3 — Asymmetric Ontological Dependence (*Matzuy Rishon*):**
Maimonides opens *Mishneh Torah* with the counterfactual core of Necessary Existence:
- (1:2) If one imagined that the Primary Being `g` did not exist, nothing else could exist.
- (1:3) If one imagined that nothing else existed, `g` alone would still exist.
We prove that `g` is the **unique** being whose non-existence collapses all existence!
-/
theorem yesodei_hatorah_asymmetric_truth {World U : Type}
    (Holds : World → U → Prop) (g : U)
    (h1_2 : ∀ w : World, ¬ Holds w g → ∀ x : U, ¬ Holds w x)
    (h1_3 : ∃ w₀ : World, Holds w₀ g ∧ ∀ x : U, x ≠ g → ¬ Holds w₀ x) :
    (∀ w : World, ¬ Holds w g → ∀ y : U, ¬ Holds w y) ∧
    (∀ x : U, (∀ w : World, ¬ Holds w x → ∀ y : U, ¬ Holds w y) → x = g) := by
  refine ⟨h1_2, fun x hxDep => ?_⟩
  apply Classical.byContradiction
  intro hne
  obtain ⟨w₀, hwg, hRest⟩ := h1_3
  exact hxDep w₀ (hRest x hne) g hwg

end ThirdProof


/-!
===============================================================================
## Part D: From Necessary Existence to Incorporeality & Unity
(*Guide* II:1 §§13–19; *Mishneh Torah, Yesodei HaTorah* 1:7)
===============================================================================
Once a Necessary Existent (`NecessaryInItself`) is established, Rambam derives
**Incorporeality** and **Absolute Unity** purely deductively from Propositions
1, 12, 16, 20, 21, and 22:

1. **Simplicity → Incorporeality (*Guide* II:1 §§13, 19):**
   - Prop 22: Every physical body is composite (`IsBody x → IsComposite x`).
   - Prop 21: Every composite depends on a cause uniting its parts (`IsComposite x → HasCause x`).
   - Prop 20: A Necessary Existent has no cause (`Necessary x → ¬ HasCause x`).
   - Therefore a Necessary Existent is neither composite nor corporeal!

2. **Infinite Power → Incorporeality (*Yesodei HaTorah* 1:7; Props 1 & 12):**
   - Every body is finite; every finite body has finite power.
   - God's power is unlimited/uninterrupted → God is not a body.

3. **Simplicity / Indistinguishability → Uniqueness (*Guide* II:1 §§14, 17):**
   - Two distinct Necessary Existents would share `Necessary` yet differ by a
     `Differentiator`, making at least one composite (`Essence + Differentiator`),
     contradicting simplicity!

4. **Incorporeality → Uniqueness (*Guide* II:1 §8 & Prop 16; *Yesodei HaTorah* 1:7):**
   - Purely incorporeal beings can only be distinguished numerically as cause and effect;
     since neither of two Necessary Existents is caused, they must be identical!
-/

section UnityAndIncorporeality

/-- Abstract metaphysical domain instantiating Rambam's Propositions 20, 21, 22. -/
structure MaimonideanMetaphysics (U : Type) where
  Necessary    : U → Prop
  HasCause     : U → Prop
  IsComposite  : U → Prop
  IsBody       : U → Prop
  IsForceInBody : U → Prop
  /-- Prop 20: Whatever has necessary existence in itself has no cause whatever. -/
  prop20_necessary_uncaused : ∀ x, Necessary x → ¬ HasCause x
  /-- Prop 21: Every composite depends on the cause uniting its parts. -/
  prop21_composite_caused   : ∀ x, IsComposite x → HasCause x
  /-- Prop 22: Every physical body is composite (matter + form + accidents). -/
  prop22_body_composite     : ∀ x, IsBody x → IsComposite x
  /-- Prop 10 & 19: A force residing in a body depends on that body as a cause/substrate. -/
  prop10_force_caused       : ∀ x, IsForceInBody x → HasCause x

/-- **Absolute Simplicity (*Guide* II:1 §13; Props 20 & 21):**
A Necessary Existent admits no internal composition whatever. -/
theorem necessary_existent_is_simple {U : Type} (M : MaimonideanMetaphysics U) {g : U}
    (hg : M.Necessary g) : ¬ M.IsComposite g :=
  fun hcomp => M.prop20_necessary_uncaused g hg (M.prop21_composite_caused g hcomp)

/-- **Incorporeality (*Guide* II:1 §§13, 19; Props 20, 21, 22):**
A Necessary Existent cannot be a physical body. -/
theorem necessary_existent_is_incorporeal {U : Type} (M : MaimonideanMetaphysics U) {g : U}
    (hg : M.Necessary g) : ¬ M.IsBody g :=
  fun hbody => necessary_existent_is_simple M hg (M.prop22_body_composite g hbody)

/-- **Not a Force in a Body (*Guide* II:1 §13; Props 10, 19, 20):**
A Necessary Existent cannot be an immanent force residing inside a physical body. -/
theorem necessary_existent_not_force_in_body {U : Type} (M : MaimonideanMetaphysics U) {g : U}
    (hg : M.Necessary g) : ¬ M.IsForceInBody g :=
  fun hforce => M.prop20_necessary_uncaused g hg (M.prop10_force_caused g hforce)

/--
**Yesodei HaTorah 1:7 Alternative Proof of Incorporeality (Props 1 & 12):**
Every body is finite (Prop 1); every finite body possesses only finite power (Prop 12).
Therefore any Being possessing infinite/uninterrupted power (`¬ FinitePower g`) is incorporeal!
-/
theorem infinite_power_implies_incorporeal {U : Type}
    (IsBody IsFinite FinitePower : U → Prop) {g : U}
    (hProp1  : ∀ x, IsBody x → IsFinite x)
    (hProp12 : ∀ x, IsFinite x → FinitePower x)
    (hInfPow : ¬ FinitePower g) :
    ¬ IsBody g :=
  fun hbody => hInfPow (hProp12 g (hProp1 g hbody))

/--
**Uniqueness from Simplicity / Indistinguishability (*Guide* II:1 §§14, 17):**
If two distinct Necessary Existents `g₁ ≠ g₂` existed, they would share Necessary
Existence yet differ by a distinguishing attribute (`Differentiator`) present in at
least one of them (`hDiff`). Any being having a distinguishing attribute added to
its shared essence is composite (`hDiffComp`, Prop 21), contradicting the absolute
simplicity of a Necessary Existent. Hence `g₁ = g₂`!
-/
theorem necessary_existent_is_unique {U : Type} (M : MaimonideanMetaphysics U)
    (HasDifferentiator : U → Prop)
    (hDiff : ∀ x y : U, M.Necessary x → M.Necessary y → x ≠ y →
      HasDifferentiator x ∨ HasDifferentiator y)
    (hDiffComp : ∀ x : U, HasDifferentiator x → M.IsComposite x)
    {g₁ g₂ : U} (hg₁ : M.Necessary g₁) (hg₂ : M.Necessary g₂) :
    g₁ = g₂ := by
  apply Classical.byContradiction
  intro hne
  cases hDiff g₁ g₂ hg₁ hg₂ hne with
  | inl hd1 => exact necessary_existent_is_simple M hg₁ (hDiffComp g₁ hd1)
  | inr hd2 => exact necessary_existent_is_simple M hg₂ (hDiffComp g₂ hd2)

/--
**Alternative Proof of Uniqueness from Incorporeality (*Guide* II:1 §8 & Prop 16;
*Yesodei HaTorah* 1:7):**
By Prop 16, purely incorporeal beings cannot be counted as distinct unless one is
the cause of the other. Because neither of two Necessary Existents can be caused,
they must be identical!
-/
theorem necessary_existent_unique_via_prop16 {U : Type}
    (M : MaimonideanMetaphysics U) (Causes : U → U → Prop)
    (hCauseLink : ∀ x y, Causes x y → M.HasCause y)
    (hProp16 : ∀ x y, ¬ M.IsBody x → ¬ M.IsBody y → x ≠ y → Causes x y ∨ Causes y x)
    {g₁ g₂ : U} (hg₁ : M.Necessary g₁) (hg₂ : M.Necessary g₂) :
    g₁ = g₂ := by
  apply Classical.byContradiction
  intro hne
  have hnb1 := necessary_existent_is_incorporeal M hg₁
  have hnb2 := necessary_existent_is_incorporeal M hg₂
  cases hProp16 g₁ g₂ hnb1 hnb2 hne with
  | inl h12 => exact M.prop20_necessary_uncaused g₂ hg₂ (hCauseLink g₁ g₂ h12)
  | inr h21 => exact M.prop20_necessary_uncaused g₁ hg₁ (hCauseLink g₂ g₁ h21)

/--
**Grand Maimonidean Synthesis (*Guide* II:1–2; *Yesodei HaTorah* 1:1–7):**
Given an existing Necessary Existent (from Part B / Part C) in a Maimonidean
metaphysics with differentiability-implies-composition, there exists a **unique**
Being who is uncaused, absolutely simple, incorporeal, and not a force in any body.
-/
theorem maimonides_existence_unity_incorporeality {U : Type}
    (M : MaimonideanMetaphysics U)
    (HasDifferentiator : U → Prop)
    (hExists : ∃ g : U, M.Necessary g)
    (hDiff : ∀ x y : U, M.Necessary x → M.Necessary y → x ≠ y →
      HasDifferentiator x ∨ HasDifferentiator y)
    (hDiffComp : ∀ x : U, HasDifferentiator x → M.IsComposite x) :
    ∃ g : U,
      M.Necessary g ∧
      ¬ M.HasCause g ∧
      ¬ M.IsComposite g ∧
      ¬ M.IsBody g ∧
      ¬ M.IsForceInBody g ∧
      (∀ g' : U, M.Necessary g' → g' = g) := by
  obtain ⟨g, hg⟩ := hExists
  refine ⟨g, hg,
    M.prop20_necessary_uncaused g hg,
    necessary_existent_is_simple M hg,
    necessary_existent_is_incorporeal M hg,
    necessary_existent_not_force_in_body M hg,
    fun g' hg' => necessary_existent_is_unique M HasDifferentiator hDiff hDiffComp hg' hg⟩

end UnityAndIncorporeality


/-!
===============================================================================
## Part E: Honest Epistemic Boundary — Negative Theology (*Guide* I:58)
===============================================================================
In *Guide for the Perplexed* I:58 (*To'arei HaShlilah*, *Via Negativa*), Rambam
draws one of philosophy's sharpest epistemic boundaries:
- Reason proves *that* God exists (necessary, simple, incorporeal, unique),
  NOT *what* God's positive essence is.
- A **positive essential attribute** distinct from God's essence would turn God
  into a composite (`Essence + Attribute`), implying plurality (*Guide* I:58 §2, §5).
- **Negative attributes** exclude false analogies and creaturely defects without
  adding parts to God's essence—and each negation genuinely narrows the space of
  human misconceptions (*Guide* I:58 §4, "not a mineral, not a plant").
- Even infinitely many creaturely negations preserve Divine transcendence without
  projecting human limits onto the Infinite (*Guide* I:58 §9).
-/

section NegativeTheology

/--
**Rejection of Positive Essential Attributes (*Guide* I:58 §§2, 5):**
If an attribute `A` superadds a distinct real element to a subject's essence
(`AddsDistinctComponent A x → M.IsComposite x`), then NO such positive essential
attribute can hold of a Necessary Existent `g`.
-/
theorem no_positive_essential_attributes {U Attr : Type}
    (M : MaimonideanMetaphysics U)
    (HasPositiveAttr : Attr → U → Prop)
    (hSuperadded : ∀ a x, HasPositiveAttr a x → M.IsComposite x)
    {g : U} (hg : M.Necessary g) :
    ∀ a : Attr, ¬ HasPositiveAttr a g :=
  fun a hpa => necessary_existent_is_simple M hg (hSuperadded a g hpa)

/--
**Soundness of *Via Negativa* (*To'arei HaShlilah*, *Guide* I:58 §§6–8):**
The four foundational Maimonidean negations—uncaused ("First"), non-composite
("Simple"), incorporeal ("Not a body"), and non-multiple ("One")—hold simultaneously
of `g` without adding a single positive component to `g`'s essence.
-/
theorem via_negativa_sound_for_necessary_existent {U : Type}
    (M : MaimonideanMetaphysics U)
    (HasDifferentiator : U → Prop)
    (hDiff : ∀ x y : U, M.Necessary x → M.Necessary y → x ≠ y →
      HasDifferentiator x ∨ HasDifferentiator y)
    (hDiffComp : ∀ x : U, HasDifferentiator x → M.IsComposite x)
    {g : U} (hg : M.Necessary g) :
    ¬ M.HasCause g ∧
    ¬ M.IsComposite g ∧
    ¬ M.IsBody g ∧
    ¬ M.IsForceInBody g ∧
    ¬ (∃ g' : U, g' ≠ g ∧ M.Necessary g') := by
  refine ⟨M.prop20_necessary_uncaused g hg,
          necessary_existent_is_simple M hg,
          necessary_existent_is_incorporeal M hg,
          necessary_existent_not_force_in_body M hg, ?_⟩
  rintro ⟨g', hne, hg'⟩
  exact hne (necessary_existent_is_unique M HasDifferentiator hDiff hDiffComp hg' hg)

/--
**Epistemic Progress Through Negation (*Guide* I:58 §4):**
Each negative predicate `excl : Concept → Bool` marks a misconception to exclude
(`excl c = true` means `c` is ruled out, e.g., "corporeal", "composite", "created").
A concept `c` remains admissible under a list of negations `negs` iff none excludes it.
-/
def AdmissibleUnder {Concept : Type} (negs : List (Concept → Bool)) (c : Concept) : Bool :=
  negs.all (fun excl => !excl c)

/-- Adding a new negative attribute monotonically narrows (never enlarges) the set
of surviving conceptions (*Guide* I:58 §4). -/
theorem adding_negation_narrows_misconceptions {Concept : Type}
    (excl : Concept → Bool) (negs : List (Concept → Bool)) (c : Concept)
    (hadm : AdmissibleUnder (excl :: negs) c = true) :
    AdmissibleUnder negs c = true := by
  simp only [AdmissibleUnder, List.all_cons, Bool.and_eq_true] at hadm
  exact hadm.2

/-- If a previously surviving misconception `bad` violates the new negation `excl`,
adding `excl` strictly eliminates `bad` while preserving every valid conception
that does not exhibit the excluded defect. -/
theorem new_negation_strictly_eliminates_misconception {Concept : Type}
    (excl : Concept → Bool) (negs : List (Concept → Bool)) (bad : Concept)
    (hBad : excl bad = true) :
    AdmissibleUnder (excl :: negs) bad = false := by
  simp [AdmissibleUnder, hBad]

/--
**Transcendence Guardrail (*Guide* I:58 §8–9 — Ineffability of Essence):**
Even after excluding every finite creaturely category (`IsCreaturelyCategory`),
if reality transcends creaturely categories (`¬ IsCreaturelyCategory g`), negations
alone never reduce God's essence to a creaturely class—preserving the honest
epistemic boundary of *Guide* I:58 §9 ("In the contemplation of His essence, our
comprehension and knowledge prove insufficient").
-/
theorem via_negativa_preserves_transcendence {U Cat : Type}
    (BelongsTo : U → Cat → Prop) (g : U)
    (hTranscendent : ∀ k : Cat, ¬ BelongsTo g k) :
    ¬ (∃ k : Cat, BelongsTo g k) := by
  rintro ⟨k, hk⟩
  exact hTranscendent k hk

end NegativeTheology


/-!
===============================================================================
## Part F: Metadata Catalog & Citation Audit
===============================================================================
-/

/-- Cross-referenced catalog of formalized theorems in `Rambam26Propositions`. -/
def catalog : List Entry :=
  [ { id        := "RAMBAM-01"
      title     := "The 26 Propositions Architecture (25 Demonstrated + 1 Provisional)"
      bookPages := "Part 1, pp. 10–14, 162–163 (background to First Cause & 13 Principles)"
      tier      := .deductive
      summary   := "Complete formal enumeration of all 26 Propositions of *Guide* Part II, Introduction (`Prop26`, `allProps26_length`, `aristotelian_core_25_plus_provisional_1`, `prop26_is_unique_provisional`, `allProps26_exhaustive`), isolating Proposition 26 (Eternity of Time & Motion) as Rambam's sole provisional hypothesis."
      sources   :=
        [ { kind := .commentary, ref := "Rambam, Guide for the Perplexed (Moreh Nevukhim) II, Introduction, Props 1–26", note := "25 Peripatetic propositions accepted as demonstrated plus Prop 26 admitted hypothetically." }
        , { kind := .book,       ref := "Part 1, 'The First Cause', 'Rambam's 13 Principles', pp. 10–14, 162–163", note := "Modern presentation of the First Cause and Maimonidean theological foundations." }
        ] }
  , { id        := "RAMBAM-02"
      title     := "Maimonides' Proof-by-Cases: Creation in Time vs. Eternity of the Universe"
      bookPages := "Part 1, pp. 10–14 (PDF pp. 16–20)"
      tier      := .deductive
      summary   := "Formalizes Rambam's decisive upgrade over single-branch temporal-origin apologetics: Case 1 (`created_in_time_yields_uncaused_creator`) and Case 2 (`first_proof_eliminates_corporeal_movers`) combine via `maimonides_exists_regardless_of_eternity` and `maimonides_exists_by_excluded_middle` to establish an Ultimate Source regardless of the universe's age; `single_branch_apologetic_fragile_under_eternity` proves why single-branch Kalam/pop-apologetics lack this invariance."
      sources   :=
        [ { kind := .commentary, ref := "Rambam, Guide for the Perplexed II:1 §§1–9, II:2 §1; I:71", note := "Explicit proof-by-cases over transient vs. eternal spheres, critiquing Mutakallimun reliance on creation-in-time." }
        , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Yesodei HaTorah 1:5", note := "Continuous revolution of the sphere requires an incorporeal mover without hand or bodily dimension." }
        , { kind := .torah,      ref := "Gen 1:1; Exod 20:2", note := "Creation in the beginning and knowledge of Hashem as foundational reality." }
        ] }
  , { id        := "RAMBAM-03"
      title     := "Rambam's 3rd Proof: Contingency, Necessity & Asymmetric Dependence"
      bookPages := "Part 1, pp. 10–14 (PDF pp. 16–20)"
      tier      := .deductive
      summary   := "Formalizes the 3-way modal trichotomy (`rambam_trichotomy`), Stage 1 (`third_proof_stage1_eternal_being`), and full Avicennian/Maimonidean refinement (`third_proof_necessary_existent`) yielding a Necessary Existent in Itself (*Mechuyav HaMetziut*). Transparently exposes the species-level Plenitude premise via countermodel (`overlapping_contingent_beings_without_plenitude`) and formalizes the counterfactual asymmetry of *Yesodei HaTorah* 1:1–3 (`yesodei_hatorah_asymmetric_truth`)."
      sources   :=
        [ { kind := .commentary, ref := "Rambam, Guide for the Perplexed II:1 §§11–12 (Props 3, 19, 20)", note := "Third Philosophical Argument: trichotomy of necessary/contingent beings and distinction between necessary-in-itself vs. necessary-through-another." }
        , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Yesodei HaTorah 1:1–4", note := "Primary Being (Matzuy Rishon) upon whom all depend while He depends on none." }
        , { kind := .torah,      ref := "Jer 10:10; Deut 4:35", note := "'Hashem Elokim Emet' and 'Ein od milvado'—unique necessary truth of Divine existence." }
        ] }
  , { id        := "RAMBAM-04"
      title     := "From Necessary Existence to Simplicity, Incorporeality & Absolute Unity"
      bookPages := "Part 1, pp. 13–14, 20, 162–163"
      tier      := .deductive
      summary   := "Deduces simplicity (`necessary_existent_is_simple`), incorporeality (`necessary_existent_is_incorporeal`, `necessary_existent_not_force_in_body`, `infinite_power_implies_incorporeal`), and monotheistic uniqueness via both composition (`necessary_existent_is_unique`) and Prop 16 (`necessary_existent_unique_via_prop16`), unified in `maimonides_existence_unity_incorporeality`."
      sources   :=
        [ { kind := .commentary, ref := "Rambam, Guide for the Perplexed II:1 §§13–19 (Props 1, 10, 12, 16, 20–22)", note := "Proofs that a Necessary Existent cannot be composite, corporeal, a force in a body, or dual." }
        , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Yesodei HaTorah 1:6–7", note := "Absolute unity unlike genus or divisible body; infinite power entails incorporeality and uniqueness." }
        , { kind := .torah,      ref := "Deut 6:4; Exod 20:3; Isa 44:6", note := "Shema Yisrael (Hashem Echad) and rejection of any second deity." }
        ] }
  , { id        := "RAMBAM-05"
      title     := "Epistemic Humility & Negative Theology (To'arei HaShlilah)"
      bookPages := "Part 1, pp. 13–14 ('What is G-d?')"
      tier      := .interpretive
      summary   := "Formalizes Rambam's *Via Negativa*: positive essential attributes contradict simplicity (`no_positive_essential_attributes`), foundational negations hold soundly without adding parts (`via_negativa_sound_for_necessary_existent`), each new negation monotonically eliminates misconceptions (`adding_negation_narrows_misconceptions`, `new_negation_strictly_eliminates_misconception`), and Divine essence remains transcendent (`via_negativa_preserves_transcendence`)."
      sources   :=
        [ { kind := .commentary, ref := "Rambam, Guide for the Perplexed I:58 §§1–9", note := "Negative attributes are the true attributes of God; narrowing misconceptions without claiming comprehension of Divine essence." }
        , { kind := .torah,      ref := "Exod 33:20; Psalm 65:2", note := "Limits of human comprehension of Divine essence ('To You, silence is praise')." }
        ] }
  ]

/-- Verification that every catalog entry in `Rambam26Propositions` is properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by decide

end TorahAxioms.Philosophy.Rambam26Propositions
