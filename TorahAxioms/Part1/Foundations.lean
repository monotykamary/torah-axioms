import TorahAxioms.Kernel
import TorahAxioms.Philosophy

/-!
# Part 1A: Foundations — Epistemology, First Cause, Design, Fine-Tuning & Objective Ethics

Formalization of *The Indisputable Truth*, Part 1A (Book pp. 1–20; PDF pp. 7–26),
cross-referenced with Written Torah, Talmud, Midrash, and classical Jewish philosophy
(Rambam, Chovot HaLevavot, Kuzari, Saadia Gaon, Pirkei Avot).

## Structure & Epistemic Honesty
Each section separates:
1. **Deductive core** (`EpistemicTier.deductive`): theorems proven strictly in Lean 4
   from explicitly stated premises.
2. **Decision-theoretic / ethical models** (`EpistemicTier.ethical`): formalizations of
   intellectual honesty, forced practical choice, asymmetric stakes, and universal ethics.
3. **Empirical / metaphysical bridge premises** (`EpistemicTier.empirical`): clearly noted
   where physics, cosmology, probability measures, or historical transmission enter.

All theorems compile in pure Lean 4.34 (`Init` only, zero `sorry`, zero custom `axiom`).
-/

namespace TorahAxioms.Part1.Foundations

open TorahAxioms
open TorahAxioms.Philosophy

/-!
===============================================================================
## Section 1: Epistemic Groundwork (Book pp. 1–10; PDF pp. 7–16)
===============================================================================
Covers:
- Objective reality & the Law of Non-Contradiction (p. 2)
- Cognitive bias, confirmation bias, authority bias, & judicial objectivity (pp. 3–6)
- Forced practical choice vs. theoretical agnosticism (pp. 6–7)
- Possibility vs. Probability & Multiplicative Cumulative Evidence (pp. 7–9)
- Asymmetric-stakes decision threshold & the 51% rule (p. 8–9, fn. 10–11)
-/

section Epistemology

/-- **Law of Non-Contradiction (Book p. 2):**
No proposition and its negation can both be true in the same reality.
Cross-ref: Shabbat 55a ("The seal of the Holy One is Truth"), Jer 10:10. -/
theorem law_of_non_contradiction (P : Prop) : ¬ (P ∧ ¬ P) :=
  fun ⟨hp, hnp⟩ => hnp hp

/-- **Law of Excluded Middle (Book p. 2):**
For any well-defined claim about objective reality (e.g., whether a Creator exists),
either it holds or its negation holds. -/
theorem law_of_excluded_middle (P : Prop) : P ∨ ¬ P :=
  Classical.em P

/-- **Non-Relativity of Contradictory Beliefs (Book p. 2):**
If two agents hold strictly contradictory beliefs (`beliefA ↔ P` and `beliefB ↔ ¬ P`),
they cannot both be right, and exactly one of them matches objective reality. -/
theorem contradictory_beliefs_exactly_one_true {P beliefA beliefB : Prop}
    (hA : beliefA ↔ P) (hB : beliefB ↔ ¬ P) :
    ¬ (beliefA ∧ beliefB) ∧ (beliefA ∨ beliefB) := by
  constructor
  · intro ⟨ha, hb⟩
    exact (hB.mp hb) (hA.mp ha)
  · cases Classical.em P with
    | inl hp => exact Or.inl (hA.mpr hp)
    | inr hnp => exact Or.inr (hB.mpr hnp)

/-- **Reality Is Invariant Under Opinion (Book p. 2, X-ray / broken arm):**
Two observers holding opposite opinions about a proposition `Truth` cannot both
match reality; opinion does not alter objective truth. -/
theorem opposite_opinions_cannot_both_match_truth {Agent : Type}
    (Believes : Agent → Prop) (Truth : Prop) (a b : Agent)
    (hopp : Believes a ↔ ¬ Believes b) :
    ¬ ((Believes a ↔ Truth) ∧ (Believes b ↔ Truth)) := by
  intro ⟨ha, hb⟩
  cases Classical.em Truth with
  | inl ht =>
    have hba : Believes a := ha.mpr ht
    have hbb : Believes b := hb.mpr ht
    exact (hopp.mp hba) hbb
  | inr hnt =>
    have hnba : ¬ Believes a := fun h => hnt (ha.mp h)
    have hnbb : ¬ Believes b := fun h => hnt (hb.mp h)
    exact hnba (hopp.mpr hnbb)

/-- An epistemic evaluator mapping claims to verdicts, alongside desire, authority, and evidence. -/
structure EvaluatorModel (Claim : Type) where
  truth            : Claim → Prop
  evidenceSupports : Claim → Prop
  desire           : Claim → Prop
  authoritySays    : Claim → Prop
  verdict          : Claim → Prop

/-- A "judge" (Book p. 6) aligns verdicts with the evidence rather than desire or title. -/
def EvaluatorModel.IsJudge {Claim : Type} (m : EvaluatorModel Claim) : Prop :=
  ∀ c, m.verdict c ↔ m.evidenceSupports c

/-- A confirmation-biased evaluator ("lawyer" for personal desire, Book pp. 3–6)
aligns verdicts with personal desire rather than objective truth. -/
def EvaluatorModel.IsConfirmationBiased {Claim : Type} (m : EvaluatorModel Claim) : Prop :=
  ∀ c, m.verdict c ↔ m.desire c

/-- An authority-biased evaluator (Book p. 3) accepts claims solely because an authority asserts them. -/
def EvaluatorModel.IsAuthorityBiased {Claim : Type} (m : EvaluatorModel Claim) : Prop :=
  ∀ c, m.verdict c ↔ m.authoritySays c

/-- **Confirmation Bias Errs Whenever Truth Opposes Desire (Book pp. 4–6):**
If an evaluator lets desire dictate verdicts, then on any claim where reality runs
contrary to desire (cognitive dissonance), the evaluator is guaranteed to err.
Cross-ref: Exod 23:8, Deut 16:19, Ketubot 105b (bribery/bias blinds judgment). -/
theorem confirmation_bias_errs_under_dissonance {Claim : Type}
    (m : EvaluatorModel Claim) (hcb : m.IsConfirmationBiased)
    (c : Claim) (hdiss : ¬ (m.truth c ↔ m.desire c)) :
    ¬ (m.verdict c ↔ m.truth c) := by
  intro hvt
  apply hdiss
  exact ⟨fun ht => (hcb c).mp (hvt.mpr ht), fun hd => hvt.mp ((hcb c).mpr hd)⟩

/-- **Authority Bias Errs on Fallible Authority (Book p. 3):**
If an authority makes even one false claim, an authority-biased evaluator accepts a falsehood. -/
theorem authority_bias_errs_on_fallible_authority {Claim : Type}
    (m : EvaluatorModel Claim) (hab : m.IsAuthorityBiased)
    (c : Claim) (hauth : m.authoritySays c) (hfalse : ¬ m.truth c) :
    m.verdict c ∧ ¬ m.truth c :=
  ⟨(hab c).mpr hauth, hfalse⟩

/-- **Judicial Objectivity Decouples Truth from Desire (Book p. 6):**
When evidence tracks truth, a judge reaches truth regardless of whether desire
agrees with or opposes the claim. -/
theorem judge_tracks_truth_despite_desire {Claim : Type}
    (m : EvaluatorModel Claim) (hj : m.IsJudge)
    (hrel : ∀ c, m.evidenceSupports c ↔ m.truth c) :
    ∀ c, (m.desire c ∨ ¬ m.desire c) → (m.verdict c ↔ m.truth c) := by
  intro c _
  exact ⟨fun hv => (hrel c).mp ((hj c).mp hv), fun ht => (hj c).mpr ((hrel c).mpr ht)⟩

/-- **Informed Critique Principle (Book p. 4, the unread-Shakespeare critic):**
A critique qualifies as informed only if the critic has examined the subject. -/
def InformedCritique {Subject : Type} (Examined : Subject → Prop) (Critiques : Subject → Prop)
    (s : Subject) : Prop :=
  Critiques s ∧ Examined s

/-- An uninformed critic cannot offer an informed critique. -/
theorem uninformed_critique_invalid {Subject : Type}
    (Examined Critiques : Subject → Prop) (s : Subject) (huninf : ¬ Examined s) :
    ¬ InformedCritique Examined Critiques s :=
  fun ⟨_, hex⟩ => huninf hex

/-- Three epistemic postures regarding a claim (Book pp. 6–7): affirm, deny, or suspend judgment. -/
inductive EpistemicPosture where
  | affirm
  | deny
  | undecided
  deriving DecidableEq, Repr

/-- **Forced Practical Choice (Book pp. 6–7, Practical Agnosticism):**
Even when belief is 3-valued (`affirm`, `deny`, `undecided`), any concrete yes/no
action policy (`act : EpistemicPosture → Bool`) that distinguishes affirming from denying
forces the `undecided` agent to act identically either to an affirmer or to a denier.
Note: This establishes that *behavioral neutrality* is impossible in forced binary choices;
it does not by itself claim epistemic certainty. -/
theorem practical_agnosticism_collapses_to_action
    (act : EpistemicPosture → Bool)
    (haff : act .affirm = true) (hden : act .deny = false) :
    act .undecided = act .affirm ∨ act .undecided = act .deny := by
  cases h : act .undecided with
  | true => exact Or.inl (by rw [haff])
  | false => exact Or.inr (by rw [hden])

/-! ### Possibility vs. Probability & Cumulative Evidence (Book pp. 7–9) -/

/-- A rational probability `num / den` with `den > 0` and `num ≤ den`. -/
structure RationalProb where
  num : Nat
  den : Nat
  hden : den > 0
  hle : num ≤ den
  deriving Repr

/-- An event is *possible* when it has strictly positive probability. -/
def RationalProb.IsPossible (p : RationalProb) : Prop := p.num > 0

/-- An event is *probable* (more likely than not) when `p > 1/2`, i.e., `2 * num > den`. -/
def RationalProb.IsProbable (p : RationalProb) : Prop := 2 * p.num > p.den

/-- Every probable event is possible. -/
theorem probable_implies_possible (p : RationalProb) (hp : p.IsProbable) : p.IsPossible := by
  unfold RationalProb.IsProbable at hp
  unfold RationalProb.IsPossible
  have := p.hden
  omega

/-- **Possibility Does Not Imply Probability (Book pp. 8–9):**
Mere logical possibility (e.g. `1 / 1000`) is strictly weaker than probability (`> 1/2`). -/
theorem possible_does_not_imply_probable :
    ∃ p : RationalProb, p.IsPossible ∧ ¬ p.IsProbable := by
  refine ⟨⟨1, 1000, by omega, by omega⟩, ?_, ?_⟩
  · simp [RationalProb.IsPossible]
  · simp [RationalProb.IsProbable]

/-- Exact positive rational odds `num : den` (`num > 0`, `den > 0`), used for
Bayes-factor / cumulative-evidence updates without floating-point rounding. -/
structure PositiveOdds where
  num : Nat
  den : Nat
  hnum : num > 0
  hden : den > 0
  deriving Repr

/-- Exact odds comparison: `a` represents strictly greater odds than `b` iff `a.num * b.den > b.num * a.den`. -/
def PositiveOdds.gt (a b : PositiveOdds) : Prop :=
  b.num * a.den < a.num * b.den

/-- Odds strictly exceed 1:1 (equivalently, posterior probability strictly exceeds 50%). -/
def PositiveOdds.exceedsEven (o : PositiveOdds) : Prop :=
  o.den < o.num

/-- A single independent line of evidence with Bayes factor `num / den` (`num > 0, den > 0`).
`Favorable` means `num > den` (the evidence is strictly more likely under H than ¬H). -/
abbrev BayesFactor := PositiveOdds

def BayesFactor.IsFavorable (bf : BayesFactor) : Prop :=
  bf.den < bf.num

/-- Multiply prior odds by one independent Bayes factor.
Note (epistemic premise): multiplying raw Bayes factors requires conditional
independence of the evidence lines given `H` and `¬H`. -/
def PositiveOdds.update (o : PositiveOdds) (bf : BayesFactor) : PositiveOdds where
  num := o.num * bf.num
  den := o.den * bf.den
  hnum := Nat.mul_pos o.hnum bf.hnum
  hden := Nat.mul_pos o.hden bf.hden

/-- Accumulate a list of independent Bayes factors onto prior odds. -/
def PositiveOdds.accumulate (prior : PositiveOdds) (factors : List BayesFactor) : PositiveOdds :=
  factors.foldl PositiveOdds.update prior

/-- Helper: `a * (b * c) < (a * d) * b` when `a > 0, b > 0, c < d`. -/
private theorem mul_cross_lt {a b c d : Nat} (ha : a > 0) (hb : b > 0) (hcd : c < d) :
    a * (b * c) < (a * d) * b := by
  have h1 : a * b > 0 := Nat.mul_pos ha hb
  have h2 : a * b * c < a * b * d := Nat.mul_lt_mul_of_pos_left hcd h1
  have eq1 : a * (b * c) = a * b * c := (Nat.mul_assoc a b c).symm
  have eq2 : (a * d) * b = a * b * d := by
    rw [Nat.mul_assoc, Nat.mul_comm d b, ← Nat.mul_assoc]
  rw [eq1, eq2]
  exact h2

/-- **Cumulative Evidence Strictly Raises Odds (Book p. 9):**
Updating positive odds by any favorable independent piece of evidence (`bf.num > bf.den`)
strictly increases the posterior odds. -/
theorem update_favorable_strictly_increases (o : PositiveOdds) (bf : BayesFactor)
    (hfav : bf.IsFavorable) :
    (o.update bf).gt o := by
  unfold PositiveOdds.gt PositiveOdds.update
  exact mul_cross_lt o.hnum o.hden hfav

/-- Helper: `2^k > k` for all `k : Nat`. -/
private theorem nat_lt_two_pow (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Helper: accumulating `k` copies of a 2:1 Bayes factor multiplies numerator by `2^k`. -/
private theorem accumulate_double_factors (prior : PositiveOdds) (k : Nat) :
    let bf2 : BayesFactor := ⟨2, 1, by omega, by omega⟩
    let res := prior.accumulate (List.replicate k bf2)
    res.num = prior.num * 2 ^ k ∧ res.den = prior.den := by
  induction k generalizing prior with
  | zero =>
    simp [PositiveOdds.accumulate, List.replicate]
  | succ n ih =>
    simp only [PositiveOdds.accumulate, List.replicate, List.foldl]
    have hstep := ih (prior.update ⟨2, 1, by omega, by omega⟩)
    simp only [PositiveOdds.accumulate] at hstep
    obtain ⟨hnum, hden⟩ := hstep
    constructor
    · rw [hnum, Nat.pow_succ]
      simp only [PositiveOdds.update]
      rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n)]
    · rw [hden]
      simp only [PositiveOdds.update, Nat.mul_one]

/-- **Cumulative Evidence Overcomes Any Skeptical Non-Zero Prior (Book p. 9):**
Even if an inquirer starts with arbitrarily skeptical (non-zero) prior odds `prior`,
sufficiently many independent lines of moderately favorable evidence (here 2:1 each)
push the combined posterior odds strictly past 1:1 (`> 50%` probability). -/
theorem cumulative_evidence_overcomes_low_prior (prior : PositiveOdds) :
    ∃ (factors : List BayesFactor),
      (∀ bf ∈ factors, bf.IsFavorable) ∧
      (prior.accumulate factors).exceedsEven := by
  let bf2 : BayesFactor := ⟨2, 1, by omega, by omega⟩
  refine ⟨List.replicate prior.den bf2, ?_, ?_⟩
  · intro bf hmem
    have heq : bf = bf2 := List.eq_of_mem_replicate hmem
    rw [heq]
    simp [BayesFactor.IsFavorable, bf2]
  · unfold PositiveOdds.exceedsEven
    have ⟨hnum, hden⟩ := accumulate_double_factors prior prior.den
    rw [hnum, hden]
    have hpow : prior.den < 2 ^ prior.den := nat_lt_two_pow prior.den
    have h1 : 1 * 2 ^ prior.den ≤ prior.num * 2 ^ prior.den :=
      Nat.mul_le_mul_right (2 ^ prior.den) prior.hnum
    rw [Nat.one_mul] at h1
    omega

/-! ### Exact Asymmetric-Stakes Decision Threshold (Book pp. 8–9, fn. 10–11) -/

/-- **Exact Expected-Utility Threshold (Book pp. 8–9, fn. 10–11):**
In a 2-state decision problem with probability `p ∈ [0, 100]` (percent),
upside gain `G = uObsT - uIgnT` when true, and downside cost `C = uIgnF - uObsF` when false,
observing strictly beats ignoring if and only if `p * (G + C) > 100 * C`.

This transparently exposes BOTH insights from pp. 8–9:
- When `G ≥ C` and `G > 0` (asymmetric spiritual upside, fn. 11), `p > 50` suffices
  (matching `TorahAxioms.Philosophy.majority_probability_suffices`).
- When `C ≫ G` (e.g., driving in a lethal storm, fn. 10), a much higher probability
  threshold is required.
- Note (epistemic honesty): As proven in `Philosophy.many_religions_breaks_binary_wager`,
  extending from 2 states to multiple exclusive traditions requires additional comparative
  evidence (addressed in Part 1B). -/
theorem asymmetric_stakes_exact_threshold
    (p uObsT uObsF uIgnT uIgnF : Int) :
    eu2 p uObsT uObsF > eu2 p uIgnT uIgnF ↔
    p * ((uObsT - uIgnT) + (uIgnF - uObsF)) > 100 * (uIgnF - uObsF) := by
  unfold eu2
  have h1 : p * ((uObsT - uIgnT) + (uIgnF - uObsF)) =
      p * uObsT - p * uIgnT + p * uIgnF - p * uObsF := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : (100 - p) * uObsF = 100 * uObsF - p * uObsF := Int.sub_mul 100 p uObsF
  have h3 : (100 - p) * uIgnF = 100 * uIgnF - p * uIgnF := Int.sub_mul 100 p uIgnF
  have h4 : 100 * (uIgnF - uObsF) = 100 * uIgnF - 100 * uObsF := Int.mul_sub 100 uIgnF uObsF
  rw [h1, h2, h3, h4]
  omega

/-- Re-exporting the 51% corollary from `TorahAxioms.Philosophy` via the exact threshold. -/
theorem fifty_one_percent_rule
    (p uObsT uObsF uIgnT uIgnF : Int)
    (hp : p > 50) (hp100 : p ≤ 100)
    (hgain : uObsT > uIgnT)
    (hasym : uObsT - uIgnT ≥ uIgnF - uObsF) :
    eu2 p uObsT uObsF > eu2 p uIgnT uIgnF :=
  majority_probability_suffices p uObsT uObsF uIgnT uIgnF hp hp100 hgain hasym

end Epistemology


/-!
===============================================================================
## Section 2: First Cause / Cosmological Argument (Book pp. 10–14 & 20)
===============================================================================
Cross-references:
- Genesis 1:1 (*Bereishit bara Elokim*)
- Deuteronomy 6:4 (*Shema Yisrael... Hashem Echad*)
- Rambam, *Hilchot Yesodei HaTorah* 1:1–7 (First Existent, Unity, Incorporeality)
- Rambam, *Moreh Nevukhim* II:1, II:13; Ramban on Gen 1:1 (*yesh me'ayin*)
-/

section Cosmological

/-- **Binary Cosmological Dichotomy (Book p. 10):**
Either the causal order of the universe is well-founded (no infinite backward regress)
or it admits an infinite backward regress. -/
theorem cosmological_dichotomy {U : Type} (Causes : U → U → Prop) :
    WellFounded Causes ∨ ¬ WellFounded Causes :=
  Classical.em (WellFounded Causes)

/-- **Transcendence of the First Cause (Book pp. 12–14):**
Suppose the cosmos `U` is non-empty, admits no infinite backward causal regress
(`WellFounded Causes`), and every finite/physical entity requires a cause
(`∀ x, IsFinitePhysical x → ∃ y, Causes y x`).
Then there exists an uncaused First Cause `g` that is *neither finite nor physical*
(beyond space, time, matter, and energy). -/
theorem first_cause_is_nonphysical {U : Type} (Causes : U → U → Prop)
    (IsFinitePhysical : U → Prop)
    (hne : Nonempty U)
    (hwf : WellFounded Causes)
    (hfin : ∀ x : U, IsFinitePhysical x → ∃ y : U, Causes y x) :
    ∃ g : U, Uncaused Causes g ∧ ¬ IsFinitePhysical g := by
  obtain ⟨g, hg⟩ := exists_uncaused_cause Causes hne hwf
  refine ⟨g, hg, fun hphys => ?_⟩
  obtain ⟨y, hy⟩ := hfin g hphys
  exact hg y hy

/-- **Universal Source Theorem — Maimonidean Unity (Rambam, *Yesodei HaTorah* 1:1–7; Book p. 20):**
Under well-founded causation (`WellFounded Causes`) and causal unity (`CommonAncestor Causes`),
the unique uncaused cause `g` is the causal ancestor of *every* entity in existence. -/
theorem unique_first_cause_is_universal_source {U : Type} (Causes : U → U → Prop)
    (hne : Nonempty U) (hwf : WellFounded Causes) (hca : CommonAncestor Causes) :
    ∃ g : U, Uncaused Causes g ∧
      (∀ g', Uncaused Causes g' → g' = g) ∧
      (∀ x : U, Ancestor Causes g x) := by
  obtain ⟨g, hg, huniq⟩ := unique_uncaused_cause Causes hne hwf hca
  refine ⟨g, hg, huniq, fun x => ?_⟩
  obtain ⟨z, hzx, hzg⟩ := hca x g
  have hzeq : z = g := ancestor_of_uncaused_eq hg hzg
  rw [← hzeq]
  exact hzx

/-- **"Who Created G-d?" Is a Category Error (Book p. 14, fn. 20):**
By definition of an uncaused First Cause (`Uncaused Causes g`), no entity can cause `g`.
Asking for a cause of the Infinite contradicts the concept itself, just as `0 : Nat`
has no predecessor ("nothing north of the North Pole" / "no time before t = 0"). -/
theorem uncaused_has_no_creator {U : Type} {Causes : U → U → Prop} {g : U}
    (hg : Uncaused Causes g) :
    ¬ ∃ x : U, Causes x g :=
  fun ⟨x, hx⟩ => hg x hx

/-- Concrete mathematical analogue of "before t = 0" (Book p. 14, fn. 20):
in the natural-number timeline `0, 1, 2, ...`, there is no moment strictly preceding `0`. -/
theorem no_time_before_zero : ¬ ∃ t : Nat, t + 1 = 0 :=
  fun ⟨_, h⟩ => Nat.noConfusion h

/-- Structured Maimonidean First Cause bundle (*Hilchot Yesodei HaTorah* 1:1–7; Book pp. 13–14, 20).
Note (epistemic honesty): As `Philosophy.unique_uncaused_not_necessarily_personal` demonstrates,
causal well-foundedness and unity establish a transcendent, unique First Cause, while
wisdom, will, and moral concern enter via the subsequent Design and Moral arguments. -/
structure MaimonideanFirstCause (U : Type) (Causes : U → U → Prop)
    (IsFinitePhysical : U → Prop) where
  creator        : U
  uncaused       : Uncaused Causes creator
  unique         : ∀ g, Uncaused Causes g → g = creator
  transcendent   : ¬ IsFinitePhysical creator
  universalSource : ∀ x, Ancestor Causes creator x

/-- Construct the full Maimonidean First Cause bundle from the four cosmological premises. -/
noncomputable def buildMaimonideanFirstCause {U : Type} (Causes : U → U → Prop)
    (IsFinitePhysical : U → Prop)
    (hne : Nonempty U)
    (hwf : WellFounded Causes)
    (hca : CommonAncestor Causes)
    (hfin : ∀ x : U, IsFinitePhysical x → ∃ y : U, Causes y x) :
    MaimonideanFirstCause U Causes IsFinitePhysical :=
  let h := unique_first_cause_is_universal_source Causes hne hwf hca
  let g := Classical.choose h
  let hg := Classical.choose_spec h
  { creator := g
    uncaused := hg.1
    unique := hg.2.1
    transcendent := fun hphys =>
      let ⟨y, hy⟩ := hfin g hphys
      hg.1 y hy
    universalSource := hg.2.2 }

end Cosmological


/-!
===============================================================================
## Section 3: Intelligent Design & Specified Complexity (Book pp. 15–16)
===============================================================================
Cross-references:
- Psalm 104:24 (*Mah rabu ma'asekha Hashem, kulam bechokhmah asita*)
- Psalm 19:2 (*Hashamayim mesaprim kevod Kel*)
- Berakhot 10a (analogy of human body/soul to the Creator)
- Chovot HaLevavot, *Shaar HaBechinah* (Gate of Examination of Creation)
- Midrash Temurah / R. Akiva's house-and-builder / garment-and-weaver analogy

Epistemic note: The combinatorial and entropy theorems below are strictly deductive
(`EpistemicTier.deductive`) for unguided uniform random search and closed monotone
systems. Applying them to biological origins depends on empirical premises about
whether natural processes act as blind search or via structured fitness landscapes
(discussed further in the book's Appendix).
-/

section IntelligentDesign

/-- Helper: `2 ^ n ≤ s ^ n` whenever `2 ≤ s`. -/
private theorem two_pow_le_pow {s : Nat} (hs : 2 ≤ s) (n : Nat) : 2 ^ n ≤ s ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih hs

/-- Helper: `s ^ n > 0` whenever `s > 0`. -/
private theorem pow_pos_of_pos {s : Nat} (hs : s > 0) (n : Nat) : s ^ n > 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih hs

/-- Helper: `s ^ n` is monotone increasing in `n` when `s ≥ 2`. -/
private theorem pow_le_pow_right_of_two_le {s m n : Nat} (hs : 2 ≤ s) (hmn : m ≤ n) :
    s ^ m ≤ s ^ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    rw [Nat.pow_succ]
    have h1 : s ^ k * 1 ≤ s ^ k * s := Nat.mul_le_mul_left (s ^ k) (by omega)
    rw [Nat.mul_one] at h1
    exact Nat.le_trans ih h1

/-- **Combinatorial Rarity of Specified Complexity (Book pp. 15–16):**
In a system of `n` independent components, each with `s ≥ 2` states, the configuration
space has size `s ^ n`. For ANY fixed functional target count `F` and ANY desired
improbability denominator `M` (meaning chance `< 1 / M`), once component count `n`
reaches `F * M`, the probability of hitting a functional configuration in a single
blind uniform trial is strictly less than `1 / M` (`F * M < s ^ n`). -/
theorem specified_complexity_rarity (s F M : Nat) (hs : 2 ≤ s) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → F * M < s ^ n := by
  refine ⟨F * M, fun n hn => ?_⟩
  have h1 : F * M < 2 ^ (F * M) := nat_lt_two_pow (F * M)
  have h2 : 2 ^ (F * M) ≤ s ^ (F * M) := two_pow_le_pow hs (F * M)
  have h3 : s ^ (F * M) ≤ s ^ n := pow_le_pow_right_of_two_le hs hn
  omega

/-- **Blind Random Search Bound (Union Bound over `T` Trials):**
Even if an unguided random process performs `T` trials over a space of size `s ^ n`
with `F` functional targets, whenever `T * F * M < s ^ n`, the union-bound success
probability `T * F / s ^ n` remains strictly below `1 / M`. -/
theorem blind_search_remains_improbable (s F T M : Nat) (hs : 2 ≤ s) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → T * F * M < s ^ n := by
  refine ⟨T * F * M, fun n hn => ?_⟩
  have h1 : T * F * M < 2 ^ (T * F * M) := nat_lt_two_pow (T * F * M)
  have h2 : 2 ^ (T * F * M) ≤ s ^ (T * F * M) := two_pow_le_pow hs (T * F * M)
  have h3 : s ^ (T * F * M) ≤ s ^ n := pow_le_pow_right_of_two_le hs hn
  omega

/-- **A Fortiori Design Comparison (Book p. 16: iPhone vs. Human Brain):**
If system B (e.g., the human brain) requires strictly more independent functional
components than system A (e.g., an iPhone) (`nA < nB`) with per-component state count
`s ≥ 2` and no larger functional target count (`FB ≤ FA`, `FA > 0`), then system B
is strictly less probable under blind uniform search than system A:
`FB / s^nB < FA / s^nA` (expressed exactly as `FB * s^nA < FA * s^nB`). -/
theorem more_complex_system_strictly_rarer
    (s nA nB FA FB : Nat)
    (hs : 2 ≤ s) (hcomp : nA < nB) (hFA : FA > 0) (hF : FB ≤ FA) :
    FB * s ^ nA < FA * s ^ nB := by
  have hpow_pos : s ^ nA > 0 := pow_pos_of_pos (by omega) nA
  have hpow_lt : s ^ nA < s ^ nB := by
    have hsucc : s ^ (nA + 1) ≤ s ^ nB := pow_le_pow_right_of_two_le hs hcomp
    rw [Nat.pow_succ] at hsucc
    have h2 : s ^ nA * 2 ≤ s ^ nA * s := Nat.mul_le_mul_left (s ^ nA) hs
    omega
  have h1 : FB * s ^ nA ≤ FA * s ^ nA := Nat.mul_le_mul_right (s ^ nA) hF
  have h2 : FA * s ^ nA < FA * s ^ nB := Nat.mul_lt_mul_of_pos_left hpow_lt hFA
  omega

/-- **Second Law / Entropy Model (Book pp. 15–16):**
In any closed dynamical system where every spontaneous step is entropy-nondecreasing
(`entropy s ≤ entropy s'`), a net increase in order (decrease in entropy) cannot occur
through a closed spontaneous step—an external order-supplying force or energy gradient
is mathematically necessary. -/
theorem order_increase_requires_external_agency {State : Type}
    (entropy : State → Nat) (ClosedStep : State → State → Prop)
    (h2ndLaw : ∀ s s', ClosedStep s s' → entropy s ≤ entropy s')
    (s s' : State) (hmoreOrdered : entropy s' < entropy s) :
    ¬ ClosedStep s s' := by
  intro hstep
  have hle := h2ndLaw s s' hstep
  omega

end IntelligentDesign


/-!
===============================================================================
## Section 4: Fine-Tuned Universe (Book pp. 17–18; PDF pp. 23–24)
===============================================================================
Cross-references:
- Isaiah 45:18 (*Lo tohu bera'ah, lashevet yetzarah* — formed to be inhabited)
- Pirkei Avot 5:1 ("With ten utterances was the world created")
- Chagigah 12a (exact cosmic measure and balance)
- Psalm 148:6 (fixed statutes of nature)

Epistemic note: The exponential shrinkage of joint parameter windows below is a
strictly deductive mathematical theorem (`EpistemicTier.deductive`). Whether the
physical constants vary independently over uniform prior ranges (or whether an
underlying physical law / multiverse alters the measure) is an empirical question
in cosmology (`EpistemicTier.empirical`).
-/

section FineTuning

/-- A single independent life-permitting parameter window `window / range`
with `0 < window < range`. -/
structure ParamWindow where
  name   : String
  window : Nat
  range  : Nat
  hpos   : window > 0
  hfine  : window < range
  deriving Repr

/-- Joint numerator and denominator `(∏ window, ∏ range)` for a list of independent
fine-tuned physical parameters. -/
def jointFraction : List ParamWindow → Nat × Nat
  | [] => (1, 1)
  | p :: ps =>
    let (w, r) := jointFraction ps
    (p.window * w, p.range * r)

/-- Helper: both components of `jointFraction` remain strictly positive. -/
theorem jointFraction_pos (ps : List ParamWindow) :
    (jointFraction ps).1 > 0 ∧ (jointFraction ps).2 > 0 := by
  induction ps with
  | nil => exact ⟨by decide, by decide⟩
  | cons p rest ih =>
    simp only [jointFraction]
    exact ⟨Nat.mul_pos p.hpos ih.1, Nat.mul_pos (Nat.lt_trans p.hpos p.hfine) ih.2⟩

/-- **Adding an Independent Fine-Tuned Parameter Strictly Shrinks Life-Permitting Probability (Book p. 17):**
In exact cross-multiplied arithmetic, `(p.window * w) / (p.range * r) < w / r`. -/
theorem adding_param_strictly_shrinks_window (p : ParamWindow) (ps : List ParamWindow) :
    let (w, r) := jointFraction ps
    let (w', r') := jointFraction (p :: ps)
    w' * r < w * r' := by
  simp only [jointFraction]
  have ⟨hw, hr⟩ := jointFraction_pos ps
  have hwr : (jointFraction ps).1 * (jointFraction ps).2 > 0 := Nat.mul_pos hw hr
  have hlt : p.window * ((jointFraction ps).1 * (jointFraction ps).2) <
             p.range  * ((jointFraction ps).1 * (jointFraction ps).2) :=
    Nat.mul_lt_mul_of_pos_right p.hfine hwr
  have eq1 : p.window * (jointFraction ps).1 * (jointFraction ps).2 =
             p.window * ((jointFraction ps).1 * (jointFraction ps).2) :=
    Nat.mul_assoc _ _ _
  have eq2 : (jointFraction ps).1 * (p.range * (jointFraction ps).2) =
             p.range * ((jointFraction ps).1 * (jointFraction ps).2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (jointFraction ps).1 p.range, Nat.mul_assoc]
  rw [eq1, eq2]
  exact hlt

/-- **Exponential Fine-Tuning Decay (Book pp. 17–18):**
If each of `k = ps.length` independent parameters is fine-tuned to at least precision `1 / d`
(i.e. `d * p.window ≤ p.range`), then the joint life-permitting fraction shrinks at least
exponentially: `d ^ ps.length * jointNum ≤ jointDen` (i.e. `jointNum / jointDen ≤ 1 / d^k`). -/
theorem fine_tuning_exponential_decay (d : Nat) (ps : List ParamWindow)
    (hprec : ∀ p ∈ ps, d * p.window ≤ p.range) :
    d ^ ps.length * (jointFraction ps).1 ≤ (jointFraction ps).2 := by
  induction ps with
  | nil =>
    simp [jointFraction]
  | cons p rest ih =>
    simp only [List.length_cons, jointFraction, Nat.pow_succ]
    have hp : d * p.window ≤ p.range := hprec p (List.Mem.head rest)
    have hrest : d ^ rest.length * (jointFraction rest).1 ≤ (jointFraction rest).2 :=
      ih (fun q hq => hprec q (List.Mem.tail p hq))
    have hmul : (d * p.window) * (d ^ rest.length * (jointFraction rest).1) ≤
                p.range * (jointFraction rest).2 :=
      Nat.mul_le_mul hp hrest
    have hrearr : d ^ rest.length * d * (p.window * (jointFraction rest).1) =
                  (d * p.window) * (d ^ rest.length * (jointFraction rest).1) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc d p.window _, ← Nat.mul_assoc,
          Nat.mul_comm (d ^ rest.length) (d * p.window), Nat.mul_assoc]
    rw [hrearr]
    exact hmul

/-- Concrete illustration of the book's dice analogy (Book p. 17: rolling double-six `k` times):
each independent double-six roll has probability `1 / 36`, so `k` consecutive rolls
have exact denominator `36 ^ k`, which grows by a factor of `36` per roll. -/
theorem double_six_decay (k : Nat) :
    let roll : ParamWindow := ⟨"double-six", 1, 36, by decide, by decide⟩
    let (w, r) := jointFraction (List.replicate k roll)
    w = 1 ∧ r = 36 ^ k := by
  induction k with
  | zero => simp [jointFraction, List.replicate]
  | succ n ih =>
    simp only [List.replicate, jointFraction]
    obtain ⟨hw, hr⟩ := ih
    rw [hw, hr, Nat.one_mul, Nat.pow_succ, Nat.mul_comm]
    exact ⟨rfl, rfl⟩

/-- Concrete numerical bound: just 10 independent parameters each fine-tuned to 1-in-100
already yields a joint probability `≤ 1 / 100^10 = 1 / 10^20`. -/
theorem ten_fine_tuned_constants_bound :
    let p : ParamWindow := ⟨"constant", 1, 100, by decide, by decide⟩
    let (w, r) := jointFraction (List.replicate 10 p)
    100 ^ 10 * w ≤ r := by
  dsimp only
  let p : ParamWindow := ⟨"constant", 1, 100, by decide, by decide⟩
  have h := fine_tuning_exponential_decay 100 (List.replicate 10 p) (by
    intro q hq
    have heq : q = p := List.eq_of_mem_replicate hq
    rw [heq]
    simp [p])
  simp only [List.length_replicate] at h
  exact h

end FineTuning


/-!
===============================================================================
## Section 5: Moral Argument & Need for Objective Ethics (Book pp. 18–20)
===============================================================================
Cross-references:
- Genesis 1:27 (*BeTzelem Elokim bara oto* — objective human worth)
- Pirkei Avot 3:14 (*Chaviv adam shenivra betzelem*)
- Leviticus 19:18 (*Ve'ahavta lere'akha kamokha*)
- Shabbat 31a (Hillel's Golden Rule: "What is hateful to you, do not do to your fellow")
- Sanhedrin 56a (Seven Noahide Laws — universal moral obligations for humanity)
- Saadia Gaon, *Emunot veDe'ot* III:1–2; Eruvin 100b (rational moral truths)

Epistemic note: The theorems below deductively establish why subjective preference
and shifting social majorities cannot ground time-invariant, universal moral adjudication.
Identifying the metaphysical ground of objective moral law specifically with a personal
Lawgiver (Hashem) is a meta-ethical thesis shared by Torah philosophy and classical theism.
-/

section ObjectiveEthics

/-- A subjective or agent-relative moral code: moral verdict depends on the agent/society. -/
abbrev SubjectiveEthic (Agent Act : Type) := Agent → Act → Prop

/-- An objective, agent-independent moral law: moral status depends solely on the act. -/
abbrev ObjectiveEthic (Act : Type) := Act → Prop

/-- A subjective ethic is *universally invariant* if every two agents agree on every act. -/
def UniversallyInvariant {Agent Act : Type} (E : SubjectiveEthic Agent Act) : Prop :=
  ∀ a b act, E a act ↔ E b act

/-- **Equivalence of Universal Invariance and Objective Moral Law (Book pp. 18–19):**
Over any non-empty community of moral agents, an agent-indexed code is universally
invariant if and only if it reduces to an agent-independent objective moral law `M`. -/
theorem invariant_subjective_iff_objective {Agent Act : Type} [Nonempty Agent]
    (E : SubjectiveEthic Agent Act) :
    UniversallyInvariant E ↔ ∃ M : ObjectiveEthic Act, ∀ a act, E a act ↔ M act := by
  constructor
  · intro hinv
    let ⟨a₀⟩ := ‹Nonempty Agent›
    exact ⟨E a₀, fun a act => hinv a a₀ act⟩
  · intro ⟨M, hM⟩ a b act
    exact ⟨fun ha => (hM b act).mpr ((hM a act).mp ha),
           fun hb => (hM a act).mpr ((hM b act).mp hb)⟩

/-- **Pure Relativism Cannot Adjudicate Inter-Societal Conflict (Book p. 19):**
If rightness is defined solely relative to each society (`E a act` for society `a`,
`E b act` for society `b`), then two societies holding opposite moral verdicts on `act`
are each internally self-consistent under relativism; no contradiction arises that
could condemn either society without invoking a society-independent standard. -/
theorem relativism_admits_unresolved_conflict :
    ∃ (Society Act : Type) (E : SubjectiveEthic Society Act) (s₁ s₂ : Society) (act : Act),
      E s₁ act ∧ ¬ E s₂ act ∧ ¬ UniversallyInvariant E := by
  refine ⟨Bool, Unit, fun s _ => s = true, true, false, (), rfl, by decide, ?_⟩
  intro hinv
  have h := (hinv true false ()).mp rfl
  exact Bool.noConfusion h

/-- **An Objective Moral Law Adjudicates Moral Conflict (Book p. 19):**
Whenever two societies hold contradictory moral verdicts on an act (`E s₁ act` and `¬ E s₂ act`),
relative to any objective standard `M : ObjectiveEthic Act`, **exactly one** society aligns
with objective morality and **at least one** is objectively mistaken. -/
theorem objective_law_adjudicates_conflict {Society Act : Type}
    (E : SubjectiveEthic Society Act) (M : ObjectiveEthic Act)
    (s₁ s₂ : Society) (act : Act)
    (h1 : E s₁ act) (h2 : ¬ E s₂ act) :
    (¬ (E s₁ act ↔ M act) ∨ ¬ (E s₂ act ↔ M act)) ∧
    ((E s₁ act ↔ M act) ∨ (E s₂ act ↔ M act)) := by
  cases Classical.em (M act) with
  | inl hm =>
    refine ⟨Or.inr (fun heq => h2 (heq.mpr hm)), Or.inl ⟨fun _ => hm, fun _ => h1⟩⟩
  | inr hnm =>
    refine ⟨Or.inl (fun heq => hnm (heq.mp h1)), Or.inr ⟨fun h => False.elim (h2 h), fun h => False.elim (hnm h)⟩⟩

/-- **Shifting Majority Consensus Cannot Be an Absolute Moral Standard (Book p. 19):**
If societal majority approval shifts over time (approving an act at time `t₁` and
condemning it at time `t₂` — e.g., historical shifts on infanticide or human sacrifice),
then majority opinion cannot be equivalent to any time-invariant absolute moral law `M`. -/
theorem shifting_majority_not_absolute {Time Act : Type}
    (MajorityApproves : Time → Act → Prop)
    (t₁ t₂ : Time) (act : Act)
    (h1 : MajorityApproves t₁ act) (h2 : ¬ MajorityApproves t₂ act) :
    ¬ ∃ M : ObjectiveEthic Act, ∀ t, MajorityApproves t act ↔ M act := by
  intro ⟨M, hM⟩
  have hm : M act := (hM t₁).mp h1
  exact h2 ((hM t₂).mpr hm)

/-- **Purpose & Communication / Anti-Deism Structural Theorem (Book p. 20):**
Suppose a Creator establishes a specific purpose `p` for humanity (`HasPurpose p`), and
humanity cannot knowingly discover that specific transcendent purpose without it being
communicated (`¬ Communicated p → ¬ KnowableByHuman p`). Then if the Creator remains
silent (Deism: `¬ Communicated p`), humanity cannot knowingly fulfill `p`. -/
theorem purposeful_creation_without_communication_unknowable {Purpose : Type}
    (HasPurpose Communicated KnowableByHuman : Purpose → Prop)
    (p : Purpose)
    (_hpurp : HasPurpose p)
    (hdep : ¬ Communicated p → ¬ KnowableByHuman p)
    (hdeism : ¬ Communicated p) :
    ¬ KnowableByHuman p :=
  hdep hdeism

/-- Contrapositive (Book p. 20): if a transcendent purpose is meant to be knowingly
fulfilled by humanity (`KnowableByHuman p`), and it is not discoverable without
communication, then communication (revelation) must occur. -/
theorem knowable_transcendent_purpose_implies_communication {Purpose : Type}
    (Communicated KnowableByHuman : Purpose → Prop)
    (p : Purpose)
    (hdep : ¬ Communicated p → ¬ KnowableByHuman p)
    (hknow : KnowableByHuman p) :
    Communicated p :=
  Classical.byContradiction fun hnc => hdep hnc hknow

end ObjectiveEthics


/-!
===============================================================================
## Section 6: Classical Jewish Philosophical Machloket & Annotated Catalog
===============================================================================
-/

/-- A classical Jewish *machloket* (principled debate) closely connected to Part 1A:
What is the primary epistemic doorway to knowing G-d?
- **Rambam** (*Yesodei HaTorah* 1:1; *Moreh Nevukhim* II:1): Philosophical demonstration
  from cosmology, necessity, and design ("the G-d of Abraham, Isaac, and Jacob" known
  through intellect contemplating creation).
- **R. Yehudah Halevi** (*Kuzari* I:11–25): Direct historical national experience
  ("Who brought you out of Egypt"), because philosophical inference alone yields a
  First Cause without yet establishing covenantal relationship (a nuance the book
  itself acknowledges in fn. 29 on p. 18!). -/
def epistemicDoorwayMachloket : Machloket String :=
  { topic      := "Primary Epistemic Pathway to Knowing G-d (Part 1A → Part 1B)"
    authorityA := "Rambam (Yesodei HaTorah 1:1; Moreh Nevukhim II:1)"
    readingA   := "Rational contemplation of causality, cosmic order, and natural law establishes knowledge of the First Existent."
    authorityB := "R. Yehudah Halevi (Kuzari I:11–25)"
    readingB   := "Philosophical First Cause establishes a Creator, while covenantal involvement is anchored in shared historical revelation at Sinai."
    source     := { kind := .commentary
                    ref  := "Rambam, Yesodei HaTorah 1:1 vs. Kuzari I:11–25 (cf. Book p. 18, fn. 29)"
                    note := "Part 1A uses the Rambam/Chovot HaLevavot pathway; fn. 29 explicitly bridges to the Kuzari/Sinai pathway in Part 1B." } }

/-- Annotated catalog of every formalized topic in Part 1A (Book pp. 1–20),
linking book pages, epistemic tiers, and Torah/Talmud/Midrash/commentary sources. -/
def catalog : List Entry :=
  [ { id        := "P1A-01"
      title     := "Objective Reality & Law of Non-Contradiction"
      bookPages := "pp. 1–2 (PDF pp. 7–8)"
      tier      := .deductive
      summary   := "Contradictory propositions cannot both be true (`law_of_non_contradiction`, `contradictory_beliefs_exactly_one_true`), and objective reality is invariant under human opinion (`opposite_opinions_cannot_both_match_truth`)."
      sources   :=
        [ { kind := .book,   ref := "Part 1, 'Reality is NOT Relative', pp. 1–2", note := "Believer vs. atheist; broken arm X-ray analogy." }
        , { kind := .torah,  ref := "Deut 32:4; Jer 10:10", note := "El Emunah; Hashem Elokim Emet — objective truth grounded in G-d." }
        , { kind := .talmud, ref := "Shabbat 55a; Yoma 69b", note := "Chotamo shel HaKadosh Baruch Hu Emet — 'The seal of the Holy One is Truth'." }
        ] }
  , { id        := "P1A-02"
      title     := "Cognitive Bias, Authority Bias & Judicial Objectivity"
      bookPages := "pp. 3–6 (PDF pp. 9–12)"
      tier      := .ethical
      summary   := "Confirmation bias fails whenever truth opposes desire (`confirmation_bias_errs_under_dissonance`); authority bias fails on fallible authorities (`authority_bias_errs_on_fallible_authority`); judicial objectivity decouples truth-tracking from desire (`judge_tracks_truth_despite_desire`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, 'Bias', 'Lack of Knowledge', 'Cognitive Dissonance', pp. 3–6", note := "'Be a judge, not a lawyer' (citing R. Noach Weinberg, 48 Ways to Wisdom)." }
        , { kind := .torah,      ref := "Exod 23:8; Deut 16:19", note := "Bribery and personal stake blind even the eyes of the wise." }
        , { kind := .talmud,     ref := "Ketubot 105b; Pirkei Avot 1:8, 4:1", note := "Subtle emotional bias skews judgment; wisdom requires learning openly from every person." }
        , { kind := .commentary, ref := "Chovot HaLevavot, Introduction", note := "Clearing the intellect of habit, passion, and social inertia before inquiry." }
        ] }
  , { id        := "P1A-03"
      title     := "Forced Practical Choice, Cumulative Evidence & Asymmetric Stakes"
      bookPages := "pp. 6–10 (PDF pp. 12–16)"
      tier      := .ethical
      summary   := "Practical binary choice collapses behavioral agnosticism (`practical_agnosticism_collapses_to_action`); possibility is weaker than probability (`possible_does_not_imply_probable`); independent favorable evidence strictly multiplies odds and overcomes low non-zero priors (`update_favorable_strictly_increases`, `cumulative_evidence_overcomes_low_prior`); exact expected-utility threshold exposes when 51% suffices (`asymmetric_stakes_exact_threshold`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, 'The Options', 'Probability vs. Improbability', 'Belief vs Knowledge', pp. 6–10 & fn. 10–11", note := "Forced option, cumulative proof, 51% rule, and knowing vs. blind faith." }
        , { kind := .torah,      ref := "Exod 23:2; Deut 4:39", note := "Acharei rabim lehatot (majority/probability principle) & 'Veyadata hayom' ('Know today')." }
        , { kind := .talmud,     ref := "Chullin 11a", note := "Halakhic reasoning operates on rov (probability/majority) rather than unattainable 100% certainty." }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 1:1", note := "The foundation of foundations is to *know* (leida), not merely hold blind belief." }
        ] }
  , { id        := "P1A-04"
      title     := "First Cause, Transcendence & Maimonidean Unity"
      bookPages := "pp. 10–14, 20 (PDF pp. 16–20, 26)"
      tier      := .deductive
      summary   := "No infinite regress plus every finite/physical entity requiring a cause entails a non-physical, transcendent uncaused cause (`first_cause_is_nonphysical`); adding causal unity yields a unique universal source (`unique_first_cause_is_universal_source`, `buildMaimonideanFirstCause`); 'who created G-d?' is a category error (`uncaused_has_no_creator`, `no_time_before_zero`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, 'The First Cause', 'What is G-d?', pp. 10–14, 20 & fn. 20, 31", note := "Big Bang, ex nihilo, transcendence of space/time, 'north of the North Pole' analogy." }
        , { kind := .torah,      ref := "Gen 1:1; Deut 6:4; Isa 44:6", note := "Bereishit bara Elokim; Shema (Hashem Echad); 'I am first and I am last'." }
        , { kind := .commentary, ref := "Rambam, Hilchot Yesodei HaTorah 1:1–7; Moreh Nevukhim II:1, II:13", note := "Necessary First Existent, absolute unity, incorporeality, and creation ex nihilo." }
        , { kind := .commentary, ref := "Ramban on Gen 1:1", note := "Hebrew 'bara' uniquely signifies creation yesh me'ayin (something from nothing)." }
        ] }
  , { id        := "P1A-05"
      title     := "Intelligent Design, Specified Complexity & Entropy"
      bookPages := "pp. 15–16 (PDF pp. 21–22)"
      tier      := .deductive
      summary   := "Configuration space grows exponentially (`s^n`), making specified functional targets arbitrarily rare under blind uniform search (`specified_complexity_rarity`, `blind_search_remains_improbable`); greater component complexity strictly lowers blind-chance probability (`more_complex_system_strictly_rarer`); net entropy reduction requires external input (`order_increase_requires_external_agency`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, 'Intelligent Design', pp. 15–16", note := "iPhone in the desert vs. human brain complexity; Second Law of Thermodynamics." }
        , { kind := .torah,      ref := "Psalm 104:24; Psalm 19:2", note := "How manifold are Your works, O Hashem — in wisdom have You made them all." }
        , { kind := .talmud,     ref := "Berakhot 10a", note := "Contemplation of the human organism reflects the Creator's sustaining presence." }
        , { kind := .midrash,    ref := "Midrash Temurah 5 (R. Akiva)", note := "Just as a house testifies to its builder and a garment to its weaver, creation testifies to its Maker." }
        , { kind := .commentary, ref := "Rabbeinu Bachya ibn Paquda, Chovot HaLevavot, Shaar HaBechinah ch. 1–5", note := "Classical Jewish systematic exposition of design and wisdom in nature." }
        ] }
  , { id        := "P1A-06"
      title     := "Fine-Tuned Universe & Exponential Parameter Windows"
      bookPages := "pp. 17–18 (PDF pp. 23–24)"
      tier      := .empirical
      summary   := "Adding each independent fine-tuned parameter strictly shrinks the joint life-permitting window (`adding_param_strictly_shrinks_window`), decaying at least exponentially as `1 / d^k` (`fine_tuning_exponential_decay`, `double_six_decay`, `ten_fine_tuned_constants_bound`). Deductive math paired with empirical cosmological premises."
      sources   :=
        [ { kind := .book,   ref := "Part 1, 'Fine-Tuned Universe', pp. 17–18", note := "Planetary/cosmological parameters, enzyme probability, double-six dice analogy." }
        , { kind := .torah,  ref := "Isa 45:18; Psalm 148:6", note := "'He did not create it for chaos; He formed it to be inhabited'; fixed cosmic laws." }
        , { kind := .talmud, ref := "Pirkei Avot 5:1; Chagigah 12a", note := "World created with ten utterances and precise cosmic measure." }
        ] }
  , { id        := "P1A-07"
      title     := "Objective Ethics, Moral Adjudication & Communication of Purpose"
      bookPages := "pp. 18–20 (PDF pp. 24–26)"
      tier      := .ethical
      summary   := "Universal moral invariance is equivalent to an agent-independent objective moral law (`invariant_subjective_iff_objective`); pure relativism cannot adjudicate inter-societal conflict (`relativism_admits_unresolved_conflict`) whereas objective law does (`objective_law_adjudicates_conflict`); shifting majorities cannot define absolute morality (`shifting_majority_not_absolute`); purposeful creation meant to be knowingly fulfilled requires communication (`knowable_transcendent_purpose_implies_communication`)."
      sources   :=
        [ { kind := .book,       ref := "Part 1, 'Moral Argument: The Need for Religion', 'Which Religion is G-d given?', pp. 18–20", note := "Cultural relativism, shifting majorities, objective moral arbiter, critique of Deism." }
        , { kind := .torah,      ref := "Gen 1:27; Lev 19:18; Gen 20:11", note := "Tzelem Elokim (universal human dignity); Love your neighbor; fear of G-d as moral anchor." }
        , { kind := .talmud,     ref := "Pirkei Avot 3:14; Shabbat 31a; Sanhedrin 56a; Eruvin 100b", note := "Beloved is humanity created in the Divine image; Hillel's Golden Rule; Seven Noahide Laws." }
        , { kind := .commentary, ref := "Saadia Gaon, Emunot veDe'ot III:1–2; Rambam, Hilchot Melakhim 8:11", note := "Rational ethical obligations harmonized with Divine moral command." }
        ] }
  ]

/-- Verification that every catalog entry in Part 1A is non-empty and properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by decide

end TorahAxioms.Part1.Foundations
