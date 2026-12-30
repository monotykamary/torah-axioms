# TorahAxioms — Reader's Companion Guide

A machine-verified Lean 4.37.1 exploration of *The Indisputable Truth* (Emet Press, Jan 2024 PDF, Book pp. 1–218), cross-referenced directly with live **Sefaria** primary texts from the **Written Torah**, **Mishnah & Babylonian Talmud**, **Midrash**, and **classical Jewish philosophy** (Rambam, Ramban, Judah Halevi's *Kuzari*, Ramchal, Rashi, R. Samson Raphael Hirsch, R. Eliyahu Dessler, and the Chofetz Chaim).

> **Ethos:** This project is not an attempt to win debates or disprove anyone. It is an honest, respectful quest to uncover the **enduring truths, legal structures, ethical invariants, and philosophical architectures** that have persisted across millennia—and to show clearly which insights are pure deductive/structural invariants, which are halakhic frameworks, which are ethical wisdom, and which rest on empirical or historical premises.

---

## Verified Snapshot

* **Lean Version:** Lean 4.37.1 (`Init` core only — zero Mathlib dependencies)
* **Scale:** **19 Lean files · 14,285 LOC · 525 proven theorems**
* **Purity:** **0 `sorry` · 0 custom `axiom` · 0 `admit` · 0 `unsafe` · 0 `native_decide`** (audited via `Audit.lean` `#print axioms`)
* **Catalog:** **93 topical entries · 301 primary citations**
  * `deductive`: 26 · `halakhic`: 25 · `ethical`: 24 · `interpretive`: 7 · `empirical`: 11
* **Primary Texts Pinned Live from Sefaria:** **69 verbatim Hebrew/Aramaic + English passages** (25 Torah, 10 Mishnah/Avot, 26 Bavli, 2 Midrash, 6 Rambam)
* **Complete Exile Mitzvot Corpus:** **77 positive + 194 negative = 271 applicable commandments** (matching Book pp. 201–203 / Rambam *Mishneh Torah* / Chofetz Chaim)

Run locally:
```sh
lake build && lake env lean Audit.lean && lake exe torah-axioms
```

---

## Seven Enduring Truths That Persist Across 3,000+ Years

When you strip away modern polemics and look at what survives rigorously across the Written Torah, the Talmud, medieval philosophy, and *The Indisputable Truth*, seven deep structural truths stand out:

### 1. Moral Dignity Anchored Outside the Self (*Bereishit Rabbah* 24:7)
* **Where:** `TorahAxioms/Philosophy/MussarAndEthics.lean`
* **The Insight:** Rabbi Akiva called *"Love your neighbor as yourself"* (Lev. 19:18) the great principle of the Torah. Ben Azzai proposed an even deeper axiom: *"In the image of God He made humanity"* (Gen. 5:1). Lean verifies the exact loophole identified in *Bereishit Rabbah* 24:7:
  * `reciprocity_loophole_under_self_contempt`: If someone despises themselves, naive reciprocity (*"as yourself"*) still permits degrading another person.
  * `tzelem_elokim_closes_loophole`: Grounding dignity unconditionally in *Tzelem Elokim* closes the loophole for every human being regardless of the actor's self-regard.
* Paired with:
  * **Non-Fungible Human Life** (*Sanhedrin* 37a): `material_never_outweighs_single_life` and `divine_stamp_irreplaceable` (unlike identical coins struck by a human mint, every human soul is unique—so *"For my sake the world was created"* coexists with universal equality without arrogance).
  * **Rava's Blood Symmetry** (*Pesachim* 25b; *Sanhedrin* 74a): `vchai_bahem_overrides_normal_mitzvot` (*Pikuach Nefesh* overrides normal mitzvot so you *live* by them) bounded by `symmetry_forbids_sacrificing_innocent` (*"Who says your blood is redder than theirs?"*).

### 2. Constitutional Rule of Law — Balanced by Moral Humility (*Bava Metzia* 58b–59b)
* **Where:** `TorahAxioms/Sugyot/BavaMetzia59b.lean`
* **The Insight:** In the famous *Oven of Akhnai* debate, four miracles—uprooting a carob tree, reversing a stream, leaning the study-hall walls, and a heavenly voice (*Bat Kol*)—endorse Rabbi Eliezer, yet Rabbi Joshua invokes *Lo BaShamayim Hi* ("It is not in Heaven", Deut. 30:12) and majority rule (Exod. 23:2).
  * `oracle_independence`: The court's ruling is provably invariant across every miraculous oracle.
  * `god_smiles_constitutional_soundness`: Resolves the paradox of God smiling *"Nitzchuni Banai"* ("My children have defeated Me")—by obeying the majority against an ad hoc voice, the sages are actually **obeying the Lawgiver's higher-order Sinai Constitution**.
  * `legal_victory_does_not_imply_ethical_blamelessness`: The Talmud refuses to celebrate a legal win that humiliates a colleague (*Ona'at Devarim*). Even when `legalCorrect = true`, humiliating Rabbi Eliezer opens the *Gates of Tears* (`gates_of_tears_always_open`), showing that **being right legally never licenses cruelty**.

### 3. Accountability Without Despair — The Architecture of *Teshuvah* (*Yoma* 85b–87a)
* **Where:** `TorahAxioms/Sugyot/Yoma85b86b.lean` & `TorahAxioms/Part2/TheodicyAndPractice.lean`
* **The Insight:** Classical Judaism pairs strict moral accountability with radical hope:
  * `teshuvah_necessary_for_every_tier`: Across Rabbi Yishmael's 4-tier atonement lattice (*Aseh* → *Lo Ta'aseh* → *Karet* → *Chillul Hashem*), no ritual works without genuine inner return.
  * `yom_kippur_blocked_without_interpersonal_repair` & `cruel_refusal_shifts_moral_burden`: Wrongs against another person cannot be bypassed through ritual alone; you must repair and seek forgiveness—yet after 3 sincere witnessed attempts (*Yoma* 87a), moral fault shifts to a cruel refuser so the penitent is not held hostage forever.
  * `resh_lakish_okimta_resolution`: Reconciles Resh Lakish's seeming self-contradiction (*Yoma* 86b): return out of fear downgrades intentional wrong (`Zadon → Shogeg`), while return out of love transforms past failure into growth and merit (`Zadon → Zechut`).
  * `refute_all_or_nothing_fallacy`: Every single mitzvah or good act strictly increases merit (*Avot* 2:1); perfectionism is formally false.

### 4. Purpose, Hiddenness, and Earned Closeness (Ramchal + *Yevamot* 24b)
* **Where:** `TorahAxioms/Part2/PurposeAndMitzvot.lean` & `TorahAxioms/Appendix/ScienceAndTradition.lean`
* **The Insight:** Connecting Ramchal's "Bread of Shame" (*Nahama D'Kisufa*, Part 2A) with *Yevamot* 24b (why converts aren't accepted once Messianic clarity arrives) and Rabbi Akiva's *"Everything is foreseen, yet freedom is given"* (*Avot* 3:15):
  * `ramchal_teleological_derivation` & `epistemic_hiddenness_needed_for_maximal_good`: If earned goodness strictly outvalues unearned gifts, then an arena of genuine uncertainty and moral choice is not a defect in creation—it is a logical prerequisite for meaningful freedom.
  * `rabbi_akiva_compatibility`: Formalizes how atemporal observation of a choice does not causally compel the agent's will inside time.
  * `sixtieth_is_exact_perception_threshold`: Connects *Berakhot* 57b (Shabbat is `1/60` of *Olam HaBa*) directly to *Chullin* 98a (*Bitul b'Shishim*): `1/60` is the exact threshold where a real taste remains perceptible without overwhelming choice.

### 5. Text as Specification, Tradition as Operational Semantics (Oral Torah & PaRDeS)
* **Where:** `TorahAxioms/Part1/ReligionsAndOralLaw.lean` & `TorahAxioms/Appendix/ScienceAndTradition.lean`
* **The Insight:** Why can't you read the Written Torah cold as a bare translation?
  * `all_six_statutes_underspecified` & `oral_semantics_guarantees_uniformity`: Core statutes (*tefillin*, *tzitzit*, *melacha*, *shechita*, *orlah*, *inuy*) are relationally under-specified in text alone; uniform generational practice requires an operational semantics.
  * `pardes_projection_not_injective_any_deep_layer`: Projecting a 4-dimensional meaning space (`Pshat × Remez × Drash × Sod`) onto surface text alone is provably non-injective.
  * `rabbinic_fence_respects_lo_tosif_lo_tigra`: Explicit provenance typing (`deOraita` vs. `deRabanan`) turns Rambam's *Hilchot Mamrim* 2:9 into an exact invariance proof—protective fences (*Seyag LaTorah*) create a provable safety buffer without mutating Biblical law.

### 6. Intellectual Rigor Stronger Than Pop-Apologetics (Maimonides' Proof-by-Cases & *Bava Kamma* 25a)
* **Where:** `TorahAxioms/Philosophy/Rambam26Propositions.lean` & `TorahAxioms/Sugyot/BavaKamma25a.lean`
* **The Insight:** Going back to the primary classical masters reveals far deeper logic than modern summaries:
  * `maimonides_exists_regardless_of_eternity`: Where simplified apologetics stake everything on a finite-age universe, Maimonides (*Guide* II:1–2) proves a Necessary Existent (*Mechuyav HaMetziut*) **by cases**—whether the cosmos began in time *or* is eternal—and derives simplicity, incorporeality, and uniqueness (`maimonides_existence_unity_incorporeality`) while preserving humility via *Via Negativa* (*Guide* I:58).
  * `exact_meta_rule_characterizes_split` (*Bava Kamma* 25a): The entire 5-stage *Kal va-Chomer* / *Dayo* debate between Rabbi Tarfon and the Sages—complete with Miriam's 7 days (Num. 12:14–15), zero verse redundancy, and Rav Pappa & Abaye's *Keri be-Zav* cross-check—reduces cleanly to one exact meta-axiom (`applyDayoWhenVacuous : Bool`).

### 7. Honest Cumulative Inquiry & Intellectual Humility (*Avot* 4:1)
* **Where:** `TorahAxioms/Philosophy/CumulativeEpistemology.lean` & `TorahAxioms/Part1/Foundations.lean`
* **The Insight:** How should a truth-seeker weigh cumulative arguments?
  * `independent_evidence_compounds` vs. `naive_echo_fabricates_arbitrary_confidence`: Truly independent converging pillars genuinely multiply odds, whereas repeating correlated echoes of the same premise must not be double-counted.
  * `humility_vs_dogmatism_divergence` (Cromwell's Rule): A closed-minded `0` prior can never learn from any amount of evidence; keeping even a tiny open-minded prior (*anavah*, *Avot* 4:1) allows calibrated truth to converge from any starting point.

---

## Complete Module & File Map

| Layer | File | LOC | Theorems | Scope |
| --- | --- | ---: | ---: | --- |
| **Kernel** | `TorahAxioms/Kernel.lean` | 73 | — | `Citation`, `EpistemicTier`, `Entry`, `Machloket` |
| **Core Overviews** | `TorahAxioms/Philosophy.lean` | 274 | 11 | Axiom-hunting overview (First Cause, Wager, Kuzari, Oral Law, `Rambam13`) |
| | `TorahAxioms/Talmud.lean` | 229 | 11 | Core Talmudic inference engine (*Dayo*, *Okimta*, *Rov/Kavu'a*, *Sfek Sfeika*, *Bitul*) |
| **Book Part 1** | `TorahAxioms/Part1/Foundations.lean` | 909 | 42 | Book pp. 1–20: Epistemology, Asymmetric Stakes, First Cause, Design, Fine-Tuning, Objective Ethics |
| | `TorahAxioms/Part1/ReligionsAndOralLaw.lean` | 1,144 | 39 | Book pp. 20–34, 90–102: Covenant Continuity, Oral Torah Semantics, Sanhedrin 71, 7 *De'Rabanan*, Fences, *Lo Tosif* |
| | `TorahAxioms/Part1/EvidenceAndSinai.lean` | 1,028 | 52 | Book pp. 34–90: *Molad* (456–457 ms vs. NASA & Babylonian System B), *Berakhot* 32b stars, Kosher Logic, Prophecy Asymmetry, Kuzari, Archaeology, Psychology |
| **Book Part 2** | `TorahAxioms/Part2/PurposeAndMitzvot.lean` | 1,168 | 50 | Book pp. 103–141: Ramchal Teleology, 613 Mitzvot, *Lishmah*, *Avot* 4:1 Contentment, Marriage Game Theory, *Chesed* Network, Shabbat `1/60`, Messiah |
| | `TorahAxioms/Part2/TheodicyAndPractice.lean` | 1,111 | 47 | Book pp. 142–185: Two-Horizon Theodicy, Generational Retention, Rambam's 13 Principles, *Kavanah* *Machloket*, *Teshuvah*, Minyan & Rabbi |
| **Book Appendix** | `TorahAxioms/Appendix/ScienceAndTradition.lean` | 1,021 | 42 | Book pp. 186–218: Two Clocks & Schroeder Sum, Body vs. *Neshama*, Rabbi Akiva Free Will, Symmetric Bias, PaRDeS, `(2k+1)` Scroll Error Correction, 7 Noahide Laws, *Tinok Shenishba*, *Arevut* |
| **Primary Corpus** | `TorahAxioms/Primary/PinnedTexts.lean` | 616 | 11 | 69 live Sefaria verbatim Hebrew/Aramaic + English passages & 7 charitable book-citation audit findings |
| | `TorahAxioms/Primary/ApplicableMitzvot271.lean` | 716 | 18 | All 77 positive + 194 negative = 271 applicable mitzvot, 14-Sefer breakdown (`Korbanot = 0`, `Taharah = 0`), `171 / 171` exile-suspension symmetry, 7 Noahide embedding |
| **Full Sugyot** | `TorahAxioms/Sugyot/BavaKamma25a.lean` | 840 | 30 | Full 5-stage *Bava Kamma* 25a dialectic (*Kal va-Chomer*, Miriam Num. 12:14–15, *Heikha d'Mifrich*, *Keri be-Zav*) |
| | `TorahAxioms/Sugyot/BavaMetzia59b.lean` | 864 | 20 | Full *Oven of Akhnai* (*Lo BaShamayim Hi*, *"Nitzchuni Banai"*, *Ona'at Devarim* & *Sha'arei Dema'ot*) |
| | `TorahAxioms/Sugyot/Yoma85b86b.lean` | 970 | 26 | Full *Yoma* 85b–87a & Rambam *Teshuvah* 1–2 (4-tier lattice, 3-attempt repair, Resh Lakish & Rav Nachman *Okimta*, *Teshuvah Gemurah*) |
| **Deep Philosophy** | `TorahAxioms/Philosophy/Rambam26Propositions.lean` | 869 | 32 | *Guide for the Perplexed* Part II (all 26 Propositions, Proof-by-Cases, 3rd Proof Necessary Existent, Simplicity/Unity/Incorporeality, *Via Negativa*) |
| | `TorahAxioms/Philosophy/MussarAndEthics.lean` | 933 | 39 | Akiva vs. Ben Azzai (*Bereishit Rabbah* 24:7), Hillel 1:14, Ben Zoma 4:1, *Sanhedrin* 37a, *Pikuach Nefesh* & Rava's Blood Symmetry |
| | `TorahAxioms/Philosophy/CumulativeEpistemology.lean` | 1,434 | 53 | Exact Bayes-factor algebra, Double-Counting Theorem, Cromwell's Rule, `n`-hypothesis decision theory & minimax regret, calibrated convergence |
| **Root & CLI** | `TorahAxioms.lean` & `Main.lean` | 86 | 2 | Unified 93-entry catalog verification & live summary executable |

---

## Charitable Book-Citation Audit Highlights (`PinnedTexts.lean`)

Cross-checking the book against the 69 live Sefaria passages turned up both pleasant confirmations and gentle clarifications:

* **Faithful preservation:** On *Berakhot* 32b (Book p. 37), the book accurately reproduces the Hebrew `אַלְפֵי רִבּוֹא` ("thousand myriads" = `1,064,340,000,000,000,000`), even preserving a factor that Sefaria's Davidson English translation inadvertently dropped. On *Niddah* 51b (p. 46) and *Deut.* 4:32–33 (p. 68), it matches the primary text closely.
* **Exact mathematical cross-check:** On *Rosh Hashanah* 25a (pp. 35–36), Lean proves Rabban Gamliel's `765,433 / 25,920` days sits strictly `456–457 ms` from NASA's J2000.0 mean synodic month (`29.530588853` days) *and* is algebraically identical to Babylonian System B sexagesimal `29;31,50,08,20`.
* **Gentle textual clarification:** On p. 200, the book writes *"all 304,805 words were identical"* — `304,805` is the Masoretic count of **letters** (*otiyot*; words are ~79,976), and Yemenite vs. Ashkenazi/Sephardi scrolls share >99.997% letter identity with ~9 minor *malei/chaser* spelling variants that alter neither meaning nor halakha.
