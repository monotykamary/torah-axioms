<p align="center">
  <img src="assets/banner.svg" alt="torah-axioms — Machine-verified Lean 4 formalization of Torah, Talmud, Rambam, and The Indisputable Truth" width="100%" />
</p>

<p align="center">
  <a href="https://github.com/monotykamary/torah-axioms/actions/workflows/lean.yml"><img src="https://img.shields.io/badge/Lean%204-v4.37.1-7ee0b5?style=flat-square&logo=lean&logoColor=07101c" alt="Lean 4.37.1" /></a>
  <img src="https://img.shields.io/badge/Theorems-525%20QED-f2c57c?style=flat-square" alt="525 Theorems" />
  <img src="https://img.shields.io/badge/sorry%20%2F%20custom%20axioms-0-7ee0b5?style=flat-square" alt="Zero sorry, zero custom axioms" />
  <img src="https://img.shields.io/badge/Mathlib-Zero%20Deps-8ecae6?style=flat-square" alt="Zero Mathlib Dependencies" />
  <img src="https://img.shields.io/badge/Sefaria%20Texts-69%20Pinned-b5d99c?style=flat-square" alt="69 Pinned Sefaria Texts" />
  <img src="https://img.shields.io/badge/License-MIT-94a3b8?style=flat-square" alt="MIT License" />
</p>

# torah-axioms

A pure **Lean 4.37.1** formalization exploring the **enduring truths, legal structures, ethical invariants, and philosophical architectures** that persist across the **Written Torah**, the **Mishnah & Babylonian Talmud**, **Maimonides (*Rambam*)**, and ***The Indisputable Truth*** (Emet Press, Book pp. 1–218).

> **Ethos:** This project is not polemics and is not trying to "prove anyone wrong." In the spirit of classical *talmud Torah*—rigorous inquiry (*kushya*), isolating exact premises, and preserving principled disagreement (*machloket*) side by side—it asks: *what truths have survived 3,000+ years of Jewish thought, what axioms make each argument hold, and how do modern summaries connect back to the primary texts?*

---

## Architecture & Verification Pipeline

<p align="center">
  <img src="assets/architecture.svg" alt="Verification Architecture and Cross-Reference Pipeline" width="100%" />
</p>

### By the Numbers

| Metric | Verified Result |
| --- | --- |
| **Lean 4 Source Files** | **19 files · 14,285 LOC** (`Init` core only — zero Mathlib, compiles in ~2s) |
| **Machine-Verified Theorems** | **525 theorems** |
| **Kernel Purity** | **0 `sorry` · 0 custom `axiom` · 0 `admit` · 0 `unsafe` · 0 `native_decide`** |
| **Cross-Referenced Catalog** | **93 topical entries · 301 citations** (`deductive`: 26, `halakhic`: 25, `ethical`: 24, `empirical`: 11, `interpretive`: 7) |
| **Pinned Sefaria Primary Texts** | **69 verbatim Hebrew/Aramaic + English passages** (25 Torah, 10 Mishnah/Avot, 26 Bavli, 2 Midrash, 6 Rambam) |
| **Exile Mitzvot Corpus** | **77 positive + 194 negative = 271 applicable mitzvot** (exposing the `171 / 171` exile-suspension symmetry) |
| **Full Talmudic *Sugyot*** | **3 landmark line-by-line dialectics** (*Bava Kamma* 25a, *Bava Metzia* 58b–59b, *Yoma* 85b–87a) |

---

## Highlighted Verified Proofs

<p align="center">
  <img src="assets/enduring-truths.svg" alt="Three highlighted formal proofs: Bava Metzia 59b, Rosh Hashanah 25a, and Bereishit Rabbah 24:7" width="100%" />
</p>

Read the full thematic synthesis of the **7 enduring truths** in [**GUIDE.md**](GUIDE.md).

### Quick Taste of What Lean Checks
* **Maimonides' Proof-by-Cases (`maimonides_exists_regardless_of_eternity`):** Unlike simplified apologetics that hinge on a finite-age universe, Rambam (*Guide for the Perplexed* II:1–2) proves a Necessary Existent (*Mechuyav HaMetziut*) **by cases**—whether the cosmos began in time *or* is eternal—and derives simplicity, incorporeality, and uniqueness while preserving humility via *Via Negativa* (*Guide* I:58).
* **The Full 5-Stage *Bava Kamma* 25a Dialectic (`exact_meta_rule_characterizes_split`):** Formalizes R. Tarfon vs. the Sages on *Kal va-Chomer* and *Dayo*, Miriam's 7 days (*Num.* 12:14–15) with zero verse redundancy, R. Tarfon's matrix transposition + incremental counter-move, the exact boolean meta-rule for *Heikha d'Mifrich*, and cross-validation on Rav Pappa & Abaye's *Keri be-Zav* challenge.
* **The Oven of Akhnai (`god_smiles_constitutional_soundness` & `legal_victory_does_not_imply_ethical_blamelessness`):** Proves *Lo BaShamayim Hi* oracle-independence against all four miracles in *Bava Metzia* 59b, dissolves the paradox of *"Nitzchuni Banai!"*, and proves the Gemara's ethical counterbalance (*Ona'at Devarim* & *"The gates of tears are never locked"*).
* **The Architecture of Return (`Yoma85b86b.lean`):** Formalizes R. Yishmael's exact 4-tier atonement & suspension lattice (*Yoma* 86a), the 3-attempt witnessed interpersonal repair rule & cruel-refusal burden transfer (*Yoma* 87a), Resh Lakish's & Rav Nachman's *Okimta* resolutions (*Yoma* 86b), Rambam's 5-condition *Teshuvah Gemurah* test, and the *Echta V'Ashuv* anti-exploit guard.
* **Rabban Gamliel's *Molad* (`molad_millisecond_bracket`):** Exact integer cross-multiplied proof (zero floats) that *Rosh Hashanah* 25a's `29d 12h 793ch` (`765,433 / 25,920` days) sits `456–457 ms` from NASA's J2000.0 mean synodic month (`29.530588853` days) and is algebraically identical to Babylonian System B `29;31,50,08,20`.
* **Universal Ethical Invariants (`MussarAndEthics.lean`):** Formalizes the *Bereishit Rabbah* 24:7 loophole in naive reciprocity closed by Ben Azzai's *Tzelem Elokim*, Hillel's 3-part tension (*Avot* 1:14), Ben Zoma's 4 definitions (*Avot* 4:1), *Sanhedrin* 37a's non-fungible single-life & unique-coin theorems, and Rava's *"whose blood is redder?"* symmetry (*Pesachim* 25b).
* **Cumulative Epistemology (`CumulativeEpistemology.lean`):** Exact Bayes-factor algebra, the finite sample-space Double-Counting Theorem (distinguishing independent converging pillars from correlated echoes), Cromwell's Rule (*Avot* 4:1 openness vs. closed-minded dogmatism), and `n`-hypothesis comparative decision theory & minimax regret.

---

## Module Map

| Layer | Module | LOC | Theorems | Topics & Primary Cross-References |
| --- | --- | ---: | ---: | --- |
| **Kernel** | [`TorahAxioms/Kernel.lean`](TorahAxioms/Kernel.lean) | 73 | — | `Citation`, `EpistemicTier`, `Entry`, `Machloket` |
| **Core Overviews** | [`TorahAxioms/Philosophy.lean`](TorahAxioms/Philosophy.lean) | 274 | 11 | Axiom-boundary overview (First Cause, Wager, Kuzari, Oral Law, `Rambam13`) |
| | [`TorahAxioms/Talmud.lean`](TorahAxioms/Talmud.lean) | 229 | 11 | Core Talmudic inference engine (*Dayo*, *Okimta*, *Rov/Kavu'a*, *Sfek Sfeika*, *Bitul*) |
| **Book Part 1** | [`TorahAxioms/Part1/Foundations.lean`](TorahAxioms/Part1/Foundations.lean) | 909 | 42 | Epistemology, Asymmetric Stakes, First Cause, Design, Fine-Tuning, Objective Ethics |
| | [`TorahAxioms/Part1/ReligionsAndOralLaw.lean`](TorahAxioms/Part1/ReligionsAndOralLaw.lean) | 1,144 | 39 | Covenant Continuity, Oral Torah Semantics, Sanhedrin 71, 7 *De'Rabanan*, Fences, *Lo Tosif* |
| | [`TorahAxioms/Part1/EvidenceAndSinai.lean`](TorahAxioms/Part1/EvidenceAndSinai.lean) | 1,028 | 52 | *Molad* vs. NASA, *Berakhot* 32b Stars, Kosher Logic, Prophecy Asymmetry, Kuzari, Psychology |
| **Book Part 2** | [`TorahAxioms/Part2/PurposeAndMitzvot.lean`](TorahAxioms/Part2/PurposeAndMitzvot.lean) | 1,168 | 50 | Ramchal Teleology, 613 Mitzvot, *Lishmah*, *Avot* 4:1 Contentment, Marriage, Shabbat `1/60`, Messiah |
| | [`TorahAxioms/Part2/TheodicyAndPractice.lean`](TorahAxioms/Part2/TheodicyAndPractice.lean) | 1,111 | 47 | Two-Horizon Theodicy, Generational Retention, 13 Principles, *Kavanah* *Machloket*, *Teshuvah* |
| **Book Appendix** | [`TorahAxioms/Appendix/ScienceAndTradition.lean`](TorahAxioms/Appendix/ScienceAndTradition.lean) | 1,021 | 42 | Two Clocks & Schroeder Sum, Body vs. *Neshama*, Rabbi Akiva Free Will, PaRDeS, Scroll ECC, 7 Noahide Laws |
| **Primary Corpus** | [`TorahAxioms/Primary/PinnedTexts.lean`](TorahAxioms/Primary/PinnedTexts.lean) | 616 | 11 | 69 live Sefaria verbatim Hebrew/Aramaic + English passages & 7 factual citation-audit items |
| | [`TorahAxioms/Primary/ApplicableMitzvot271.lean`](TorahAxioms/Primary/ApplicableMitzvot271.lean) | 716 | 18 | All 77 positive + 194 negative = 271 applicable mitzvot, 14-Sefer breakdown, `171/171` symmetry |
| **Full *Sugyot*** | [`TorahAxioms/Sugyot/BavaKamma25a.lean`](TorahAxioms/Sugyot/BavaKamma25a.lean) | 840 | 30 | Full 5-stage *Bava Kamma* 25a dialectic (*Kal va-Chomer*, *Dayo*, *Heikha d'Mifrich*, *Keri be-Zav*) |
| | [`TorahAxioms/Sugyot/BavaMetzia59b.lean`](TorahAxioms/Sugyot/BavaMetzia59b.lean) | 864 | 20 | Full *Oven of Akhnai* (*Lo BaShamayim Hi*, *"Nitzchuni Banai"*, *Ona'at Devarim*, *Sha'arei Dema'ot*) |
| | [`TorahAxioms/Sugyot/Yoma85b86b.lean`](TorahAxioms/Sugyot/Yoma85b86b.lean) | 970 | 26 | Full *Yoma* 85b–87a & Rambam *Teshuvah* 1–2 (4-tier lattice, 3-attempt repair, *Okimta*, *Teshuvah Gemurah*) |
| **Deep Philosophy** | [`TorahAxioms/Philosophy/Rambam26Propositions.lean`](TorahAxioms/Philosophy/Rambam26Propositions.lean) | 869 | 32 | *Guide for the Perplexed* Part II (all 26 Propositions, Proof-by-Cases, Necessary Existent, *Via Negativa*) |
| | [`TorahAxioms/Philosophy/MussarAndEthics.lean`](TorahAxioms/Philosophy/MussarAndEthics.lean) | 933 | 39 | Akiva vs. Ben Azzai, Hillel 1:14, Ben Zoma 4:1, *Sanhedrin* 37a, *Pikuach Nefesh* & Blood Symmetry |
| | [`TorahAxioms/Philosophy/CumulativeEpistemology.lean`](TorahAxioms/Philosophy/CumulativeEpistemology.lean) | 1,434 | 53 | Exact Bayes factors, Double-Counting Theorem, Cromwell's Rule, `n`-state decision theory & minimax regret |
| **Root & CLI** | [`TorahAxioms.lean`](TorahAxioms.lean), [`Main.lean`](Main.lean), [`Audit.lean`](Audit.lean) | 150 | 2 | Unified 93-entry catalog verification, `#print axioms` audit, and live summary executable |

---

## Quickstart & Local Verification

Requires only Lean 4 via [elan](https://github.com/leanprover/elan) (the repo pins `leanprover/lean4:v4.37.1` in [`lean-toolchain`](lean-toolchain) and has zero external package dependencies):

```sh
git clone https://github.com/monotykamary/torah-axioms.git
cd torah-axioms
lake build
lake env lean Audit.lean
lake exe torah-axioms
```

Expected output of `lake exe torah-axioms`:

```text
==================================================================
TorahAxioms — Deep Lean 4.37.1 Formalization
  *The Indisputable Truth* (Book pp. 1-218)
  Cross-referenced with Live Sefaria Torah, Talmud, Midrash & Rambam
==================================================================
Catalog entries verified   : 93
Total source citations     : 301
  - deductive              : 26
  - halakhic               : 25
  - ethical                : 24
  - interpretive           : 7
  - empirical              : 11
------------------------------------------------------------------
Pinned Sefaria passages    : 69 (Hebrew/Aramaic + English)
Book citation audit items  : 7
Applicable mitzvot encoded : 77 pos + 194 neg = 271
Exile-suspension symmetry  : 248 - 77 = 171, 365 - 194 = 171
Rambam Guide II Props      : 26 (25 demonstrated + 1 provisional)
Rambam 13 Principles       : 13
Noahide Laws (Sanh. 56a)   : 7
------------------------------------------------------------------
Bava Kamma 25a (R. Tarfon) : 2
Bava Kamma 25a (Sages)     : 1
Bava Metzia 59b (Akhnai)   : majority=TorahAxioms.Sugyot.BavaMetzia59b.CourtVerdict.impure (oracle-independent)
Rosh Hashanah 25a Molad    : 765433 / 25920 days
Berakhot 32b stars         : 1064340000000000000
==================================================================
```

---

## Attribution & Disclaimer

* Primary Hebrew/Aramaic and English texts pinned in `TorahAxioms/Primary/PinnedTexts.lean` are sourced via the open [Sefaria API](https://www.sefaria.org).
* Inspired in part by the clean text-pinning & side-by-side readings ethos of [`Solarity-AI/torah-in-lean`](https://github.com/Solarity-AI/torah-in-lean).
* **Not halakhic advice:** This repository is a mathematical, philosophical, and educational exploration. Consult a qualified rabbi for practical halakhic decisions.

## License

[MIT](LICENSE)
