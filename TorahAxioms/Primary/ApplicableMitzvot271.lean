import TorahAxioms.Kernel

/-!
# Primary Source: The 271 Applicable Commandments Today (*Sefer HaMitzvot HaKatzar*)

Complete, typed Lean 4 encoding of ALL **271 Applicable Commandments**
(**77 Positive** + **194 Negative**) that remain obligatory in exile without a
standing Temple, as compiled in *The Indisputable Truth* (Book pp. 201–203 /
PDF pp. 207–209), adapted from Rambam's *Mishneh Torah* and the Chofetz Chaim's
*Sefer HaMitzvot HaKatzar*.

Every single commandment is tagged with:
- its exact ordinal number (`1..77` for positive; `1..194` for negative),
- its polarity (`positive` / `negative`),
- its corresponding book among Rambam's 14 *Sefarim* of *Mishneh Torah*,
- its relational axis (*Bein Adam LaMakom*, *Bein Adam LaChaveiro*, or `both`),
- its primary Written Torah verse anchor,
- its faithful title from Book pp. 201–203.

Structural theorems verified by pure Lean 4 kernel reduction (zero `sorry`,
zero custom axioms, zero `native_decide`):
1. Exact cardinalities: `77` positive + `194` negative = `271` total, plus the
   striking exile-suspension symmetry (`248 - 77 = 171` and `365 - 194 = 171`,
   accounting for all `342` suspended Temple/Land-bound commandments).
2. Exact consecutive numbering (`1..77` and `1..194`), polarity validity,
   non-empty Written Torah verse anchors, and non-empty titles across all 271 entries.
3. Zero exile entries in `seferKorbanot` (Sacrifices) and `seferTaharah`
   (Ritual Purity) — structurally demonstrating why 613 drops to 271 without
   the Temple.
4. Exact per-Sefer breakdown across all 14 books of *Mishneh Torah* summing to 271.
5. Exact relational-axis distribution proving both *Bein Adam LaMakom* and
   *Bein Adam LaChaveiro* (plus dual-axis commandments) are heavily represented.
6. Explicit embedding of all **Seven Laws of Noah** (*Sanhedrin* 58b; Rambam,
   *Hilchot Melachim* 9:1; Book pp. 203–205) inside the 271 applicable mitzvot.
-/

namespace TorahAxioms.Primary.ApplicableMitzvot271

open TorahAxioms

/-! ## 1. Core Inductive Types & Record Schema -/

/-- Polarity of a Biblical commandment: positive obligation (*Aseh*) vs. prohibition (*Lo Ta'aseh*). -/
inductive Polarity where
  | positive -- Mitzvat Aseh (77 applicable in exile out of 248)
  | negative -- Mitzvat Lo Ta'aseh (194 applicable in exile out of 365)
  deriving DecidableEq, Repr

/-- All 14 books (*Sefarim*) of Rambam's *Mishneh Torah* (*Yad HaChazakah*). -/
inductive MishnehTorahSefer where
  | seferHaMada    -- 1. Knowledge (Foundations of Faith, Character, Torah Study, Idolatry, Teshuvah)
  | seferAhava     -- 2. Love (Prayer, Shema, Tefillin, Tzitzit, Mezuzah, Berachot, Milah)
  | seferZmanim    -- 3. Seasons (Shabbat, Festivals, Chametz/Matzah, Shofar, Sukkah, Lulav)
  | seferNashim    -- 4. Women (Marriage, Divorce, Yibbum/Chalitzah)
  | seferKedusha   -- 5. Holiness (Forbidden Relations, Kosher Foods, Shechitah)
  | seferHaflaah   -- 6. Utterances (Oaths, Vows, Nazirite, Valuations)
  | seferZeraim    -- 7. Seeds (Agricultural/Priestly Gifts, Charity, Shemittah, Kilayim)
  | seferAvoda     -- 8. Temple Service (Sanctuary Reverence, Vessels, Entry, Sacred Offerings)
  | seferKorbanot  -- 9. Sacrifices (Paschal Offering, Festival Offerings, Sin Offerings — 0 in exile)
  | seferTaharah   -- 10. Ritual Purity (Corpse/Tzara'at Impurity, Red Heifer, Vessels — 0 in exile)
  | seferNezikin   -- 11. Damages (Theft, Robbery, Lost Property, Assault, Saving Life, Hazards)
  | seferKinyan    -- 12. Acquisition (Commerce, Fair Pricing, Verbal Honesty, Neighbors)
  | seferMishpatim -- 13. Civil Laws (Hiring, Wages, Loans, Interest, Pledges, Inheritance)
  | seferShofetim  -- 14. Judges (Courts, Testimony, Parents, Mourning, Kings, Amalek)
  deriving DecidableEq, Repr

/-- Relational axis of a commandment (*Mishnah Yoma* 8:9; Book pp. 116–118). -/
inductive RelationalAxis where
  | beinAdamLaMakom    -- Between a person and G-d
  | beinAdamLaChaveiro -- Between a person and fellow human beings
  | both               -- Simultaneously spans duties to G-d and fellow human beings
  deriving DecidableEq, Repr

/-- A single applicable Biblical commandment from the 271-mitzvah exile catalog. -/
structure Mitzvah271 where
  num        : Nat
  polarity   : Polarity
  sefer      : MishnehTorahSefer
  axis       : RelationalAxis
  torahVerse : String
  title      : String
  deriving DecidableEq, Repr


/-! ## 2. All 77 Positive Commandments Applicable Today (Book p. 201 / PDF p. 207) -/

/--
All 77 Positive Commandments (*Mitzvot Aseh*) observable today, arranged in the exact
*Mishneh Torah* Sefer order given in *The Indisputable Truth*, p. 201.
-/
def positiveMitzvot : List Mitzvah271 :=
  [ -- Sefer HaMada: Foundations of Faith (1–13)
    { num := 1,  polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaMakom,    torahVerse := "Exod 20:2",       title := "To believe that there is a G-d in existence" }
  , { num := 2,  polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaMakom,    torahVerse := "Deut 6:4",        title := "To know the unity of Hashem, to believe with complete faith that Hashem is one" }
  , { num := 3,  polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaMakom,    torahVerse := "Deut 6:5",        title := "To love Hashem with all one's heart, spirit and might" }
  , { num := 4,  polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaMakom,    torahVerse := "Deut 6:13",       title := "To fear Hashem" }
  , { num := 5,  polarity := .positive, sefer := .seferHaMada, axis := .both,               torahVerse := "Lev 22:32",       title := "To sanctify Hashem publicly" }
  , { num := 6,  polarity := .positive, sefer := .seferHaMada, axis := .both,               torahVerse := "Deut 28:9",       title := "To walk in the ways of Hashem with all of one's ability" }
  , { num := 7,  polarity := .positive, sefer := .seferHaMada, axis := .both,               torahVerse := "Deut 10:20",      title := "To be attached to Torah scholars and their disciples" }
  , { num := 8,  polarity := .positive, sefer := .seferHaMada, axis := .both,               torahVerse := "Deut 6:7",        title := "To learn Torah and teach it" }
  , { num := 9,  polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:32",       title := "To rise up before an older person and a Torah scholar" }
  , { num := 10, polarity := .positive, sefer := .seferHaMada, axis := .both,               torahVerse := "Num 5:7",         title := "To turn away from sin and confess one's sins before Hashem" }
  , { num := 11, polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:18",       title := "To bear affection for everyone in Jewry as for oneself" }
  , { num := 12, polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaChaveiro, torahVerse := "Deut 10:19",      title := "To bear affection for a convert, stranger, proselyte" }
  , { num := 13, polarity := .positive, sefer := .seferHaMada, axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:17",       title := "To rebuke the sinner" }

    -- Sefer Ahava: Love and Remember Hashem (14–23)
  , { num := 14, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Exod 23:25",      title := "To pray every day to Hashem" }
  , { num := 15, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Deut 6:8",        title := "To bind tefillin on one's hand" }
  , { num := 16, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Deut 6:8",        title := "To bind tefillin on one's head" }
  , { num := 17, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Num 15:38",       title := "To make tzitzit at the corners of your garments" }
  , { num := 18, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Deut 6:7",        title := "To recite the Shema morning and evening" }
  , { num := 19, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Deut 6:9",        title := "To affix a mezuzah at the entrance of the home" }
  , { num := 20, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Deut 8:10",       title := "To say the grace after meals (Birkat Hamazon) after eating bread" }
  , { num := 21, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Deut 31:19",      title := "That every Jew should write a Torah scroll" }
  , { num := 22, polarity := .positive, sefer := .seferAhava,  axis := .beinAdamLaMakom,    torahVerse := "Gen 17:10",       title := "To circumcise every boy on the eighth day after birth" }
  , { num := 23, polarity := .positive, sefer := .seferAhava,  axis := .both,               torahVerse := "Num 6:23",        title := "That the kohanim are to bless the Jewish people" }

    -- Sefer Zmanim: Sacred Moments and Festivals (24–41)
  , { num := 24, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Exod 20:8",       title := "To declare Shabbat holy with words (Kiddush)" }
  , { num := 25, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Exod 23:12",      title := "To rest from work (Melachah) on the Shabbat" }
  , { num := 26, polarity := .positive, sefer := .seferZmanim, axis := .both,               torahVerse := "Deut 16:14",      title := "To be joyous on the Festivals" }
  , { num := 27, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Exod 12:15",      title := "To clear away chametz on the 14th of Nisan" }
  , { num := 28, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Exod 12:18",      title := "To eat matzot on the first night of Pesach" }
  , { num := 29, polarity := .positive, sefer := .seferZmanim, axis := .both,               torahVerse := "Exod 13:8",       title := "To tell about the Exodus from Egypt on the night of the 15th of Nisan" }
  , { num := 30, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Exod 12:16",      title := "To rest from work (Melachah) on the first day of Pesach" }
  , { num := 31, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:15",       title := "To count seven whole weeks from the second day of Pesach (Counting the Omer)" }
  , { num := 32, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Exod 12:16",      title := "To rest from work (Melachah) on the seventh day of Pesach" }
  , { num := 33, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:21",       title := "To rest from work (Melachah) on the festival of Shavuot" }
  , { num := 34, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:24",       title := "To rest from work (Melachah) on Rosh Hashanah" }
  , { num := 35, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Num 29:1",        title := "To hear the Shofar on Rosh Hashanah" }
  , { num := 36, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:32",       title := "To rest from work (Melachah) on Yom Kippur" }
  , { num := 37, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 16:29",       title := "To fast on Yom Kippur" }
  , { num := 38, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:35",       title := "To rest from work (Melachah) on the first day of Sukkot" }
  , { num := 39, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:42",       title := "To dwell in the sukkah all seven days of the Festival" }
  , { num := 40, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:40",       title := "To take up the lulav and etrog on Sukkot" }
  , { num := 41, polarity := .positive, sefer := .seferZmanim, axis := .beinAdamLaMakom,    torahVerse := "Lev 23:36",       title := "To rest from work (Melachah) on Shemini Atzeret" }

    -- Sefer Nashim: Family and Sexual Relations (42–45)
  , { num := 42, polarity := .positive, sefer := .seferNashim, axis := .both,               torahVerse := "Gen 1:28",        title := "To marry in order to be fruitful and multiply" }
  , { num := 43, polarity := .positive, sefer := .seferNashim, axis := .both,               torahVerse := "Deut 24:1",       title := "To marry with kiddushin" }
  , { num := 44, polarity := .positive, sefer := .seferNashim, axis := .both,               torahVerse := "Deut 25:5",       title := "To marry the wife of one's brother who has died without children (a yevamah)" }
  , { num := 45, polarity := .positive, sefer := .seferNashim, axis := .both,               torahVerse := "Deut 25:9",       title := "That a yevamah (childless widow) should remove the shoe of the yavam if he does not want to marry her" }

    -- Sefer Kedusha: Purity of Food and Sexual Relations (46–48)
  , { num := 46, polarity := .positive, sefer := .seferKedusha, axis := .beinAdamLaMakom,   torahVerse := "Deut 12:21",      title := "To ritually slaughter a domestic or untamed animal, or fowl, to prepare it for eating" }
  , { num := 47, polarity := .positive, sefer := .seferKedusha, axis := .beinAdamLaMakom,   torahVerse := "Lev 17:13",       title := "To cover the blood of ritually slaughtered pure untamed animals or fowl" }
  , { num := 48, polarity := .positive, sefer := .seferKedusha, axis := .beinAdamLaMakom,   torahVerse := "Deut 22:7",       title := "To send the mother away from the nest when taking the eggs" }

    -- Sefer Haflaah: Vows and Oaths (49–51; note Book p. 201 places #50 inheritance here alongside vows)
  , { num := 49, polarity := .positive, sefer := .seferHaflaah, axis := .both,              torahVerse := "Deut 23:24",      title := "To fulfill the words that come from one's lips" }
  , { num := 50, polarity := .positive, sefer := .seferHaflaah, axis := .beinAdamLaChaveiro, torahVerse := "Num 27:8",       title := "To judge about inheritance of land" }
  , { num := 51, polarity := .positive, sefer := .seferHaflaah, axis := .beinAdamLaMakom,   torahVerse := "Num 30:3",        title := "To judge cases of nullifying vows and oaths" }

    -- Sefer Zeraim: Produce, Wealth and the Land (52–60; Book p. 201 groups priestly firstborn gifts #55–57 here)
  , { num := 52, polarity := .positive, sefer := .seferZeraim, axis := .both,               torahVerse := "Deut 18:3",       title := "That whoever slaughters a pure animal is to give the foreleg, cheeks, and maw to the kohen" }
  , { num := 53, polarity := .positive, sefer := .seferZeraim, axis := .both,               torahVerse := "Deut 18:4",       title := "To give the kohen the first wool" }
  , { num := 54, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaMakom,    torahVerse := "Num 18:15",       title := "That a Jew is to redeem a son who is firstborn to his Jewish mother" }
  , { num := 55, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaMakom,    torahVerse := "Exod 13:2",       title := "To consecrate firstborn males" }
  , { num := 56, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaMakom,    torahVerse := "Exod 13:13",      title := "To redeem a firstborn male donkey for a lamb" }
  , { num := 57, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaMakom,    torahVerse := "Exod 13:13",      title := "To break the neck of a firstborn male donkey if it is not redeemed" }
  , { num := 58, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaMakom,    torahVerse := "Num 15:20",       title := "To separate challah from bread and give it to a kohen" }
  , { num := 59, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 15:8",       title := "To give charity to poor Jews" }
  , { num := 60, polarity := .positive, sefer := .seferZeraim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 15:2",       title := "To release a loan in the year of Shemittah" }

    -- Sefer Avoda: Temple and Offerings (61–62)
  , { num := 61, polarity := .positive, sefer := .seferAvoda,  axis := .beinAdamLaMakom,    torahVerse := "Lev 19:30",       title := "To have a reverent fear of the Sanctuary" }
  , { num := 62, polarity := .positive, sefer := .seferAvoda,  axis := .both,               torahVerse := "Lev 21:8",        title := "To accord honor to a kohen" }

    -- Sefer Nezikin: Injury to Person and Property (63–67)
  , { num := 63, polarity := .positive, sefer := .seferNezikin, axis := .beinAdamLaChaveiro, torahVerse := "Lev 5:23",       title := "To return whatever one has stolen" }
  , { num := 64, polarity := .positive, sefer := .seferNezikin, axis := .beinAdamLaChaveiro, torahVerse := "Deut 22:1",      title := "To return a lost item to a fellow Jew" }
  , { num := 65, polarity := .positive, sefer := .seferNezikin, axis := .beinAdamLaChaveiro, torahVerse := "Exod 23:5",      title := "To unload the burden of another person's animal" }
  , { num := 66, polarity := .positive, sefer := .seferNezikin, axis := .beinAdamLaChaveiro, torahVerse := "Deut 22:4",      title := "To help another person load their animal" }
  , { num := 67, polarity := .positive, sefer := .seferNezikin, axis := .beinAdamLaChaveiro, torahVerse := "Deut 22:8",      title := "To make a fence around a roof and remove other hazards from one's house" }

    -- Sefer Kinyan: Commerce and Chattels (68)
  , { num := 68, polarity := .positive, sefer := .seferKinyan, axis := .beinAdamLaChaveiro, torahVerse := "Lev 25:14",       title := "To judge on matters of buying and selling" }

    -- Sefer Mishpatim: Compensation and Transfer of Property (69–72)
  , { num := 69, polarity := .positive, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:24",   title := "To lend money to poor Jews" }
  , { num := 70, polarity := .positive, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:13",   title := "To give a pledge object back to its owner if he needs it" }
  , { num := 71, polarity := .positive, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 23:25",   title := "That an owner should allow a field-hand to eat from the work of his hands" }
  , { num := 72, polarity := .positive, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:15",   title := "To give wages on the same day that a person works" }

    -- Sefer Shofetim: Judges and Judgment (73–77)
  , { num := 73, polarity := .positive, sefer := .seferShofetim, axis := .both,             torahVerse := "Exod 20:12",      title := "To respect one's father and mother" }
  , { num := 74, polarity := .positive, sefer := .seferShofetim, axis := .both,             torahVerse := "Lev 21:2-3",      title := "That a kohen is to defile himself for a close kin in attending their burial" }
  , { num := 75, polarity := .positive, sefer := .seferShofetim, axis := .both,             torahVerse := "Lev 19:3",        title := "To have reverence for one's father and mother" }
  , { num := 76, polarity := .positive, sefer := .seferShofetim, axis := .beinAdamLaMakom,  torahVerse := "Deut 25:17",      title := "To remember what Amalek did to us" }
  , { num := 77, polarity := .positive, sefer := .seferShofetim, axis := .beinAdamLaMakom,  torahVerse := "Deut 25:19",      title := "To destroy the descendants of Amalek" }
  ]


/-! ## 3. All 194 Negative Commandments Applicable Today (Book pp. 201–203 / PDF pp. 207–209) -/

/-- Negative commandments 1–50 (Book pp. 201–202): Dietary, Pesach, Shabbat, Idolatry, Oaths, Life, Property & Speech. -/
def negativeMitzvot1 : List Mitzvah271 :=
  [ -- Dietary, Pesach & Shabbat (1–7)
    { num := 1,   polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Gen 32:33",     title := "Do not eat the sinew of the thigh-vein" }
  , { num := 2,   polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 13:7",     title := "Do not see chametz (leaven) in the domain or possession of a Jew for the entire seven days of Pesach" }
  , { num := 3,   polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 12:19",    title := "Do not find chametz in a Jew's possession on Pesach" }
  , { num := 4,   polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 13:3",     title := "Do not eat chametz on Pesach" }
  , { num := 5,   polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 12:20",    title := "Do not eat chametz in a mixture" }
  , { num := 6,   polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 20:10",    title := "Do not do any work on Shabbat" }
  , { num := 7,   polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 16:29",    title := "Do not go out beyond the techum on Shabbat" }

    -- Idolatry, False Prophecy & Gentile Customs (8–28)
  , { num := 8,   polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 20:3",     title := "Do not contemplate that there is any other G-d" }
  , { num := 9,   polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 20:4",     title := "Do not make an idol to worship" }
  , { num := 10,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:4",      title := "Do not make an idol for gentiles to worship" }
  , { num := 11,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 20:5",     title := "Do not bow down to an idol" }
  , { num := 12,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 20:5",     title := "Do not imitate idol worship" }
  , { num := 13,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 23:13",    title := "Do not make an oath in the name of an idol" }
  , { num := 14,  polarity := .negative, sefer := .seferHaMada,    axis := .both,               torahVerse := "Exod 23:13",    title := "Do not lead a town in Israel astray to idol worship" }
  , { num := 15,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 34:15",    title := "Do not eat or drink from idolatrous offerings" }
  , { num := 16,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:4",      title := "Do not be attentive to idolatry or idolaters" }
  , { num := 17,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 7:25",     title := "Do not benefit from idol adornments" }
  , { num := 18,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 7:26",     title := "Do not benefit from idols and their attendants" }
  , { num := 19,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 7:3",      title := "Do not marry a non-Jew" }
  , { num := 20,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 7:2",      title := "Do not have mercy on idolaters" }
  , { num := 21,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 20:23",     title := "Do not emulate the fashion of gentiles" }
  , { num := 22,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 13:4",     title := "Do not listen to idolatrous prophets" }
  , { num := 23,  polarity := .negative, sefer := .seferHaMada,    axis := .both,               torahVerse := "Deut 13:12",    title := "Do not lure a Jew to idolatry" }
  , { num := 24,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 13:9",     title := "Do not bear affection for one who lures Jews to idolatry" }
  , { num := 25,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 13:9",     title := "Do not relinquish hatred for recruiters to idolatry" }
  , { num := 26,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 13:9",     title := "Do not rescue recruiters to idolatry" }
  , { num := 27,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:20",    title := "Do not prophesy in the name of idolatry" }
  , { num := 28,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 14:1",     title := "Do not gash or cut one's flesh in grief or idolatry" }

    -- Oaths, Life, Property, Speech & Civil Justice (29–85)
  , { num := 29,  polarity := .negative, sefer := .seferHaflaah,   axis := .beinAdamLaMakom,    torahVerse := "Exod 20:7",     title := "Do not swear in vain" }
  , { num := 30,  polarity := .negative, sefer := .seferHaflaah,   axis := .both,               torahVerse := "Lev 19:11",     title := "Do not swear falsely in monetary disputes" }
  , { num := 31,  polarity := .negative, sefer := .seferHaflaah,   axis := .beinAdamLaMakom,    torahVerse := "Lev 19:12",     title := "Do not swear a false oath of expression of intent" }
  , { num := 32,  polarity := .negative, sefer := .seferNezikin,   axis := .both,               torahVerse := "Exod 20:13",    title := "Do not kill a human being" }
  , { num := 33,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Exod 20:13",    title := "Do not kidnap another Jew" }
  , { num := 34,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:11",     title := "Do not steal any object or money" }
  , { num := 35,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:13",     title := "Do not rob a person forcefully" }
  , { num := 36,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:11",     title := "Do not falsely deny anything owed" }
  , { num := 37,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:13",     title := "Do not wrongfully retain another's possessions" }
  , { num := 38,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:13",     title := "Do not delay payment of wages" }
  , { num := 39,  polarity := .negative, sefer := .seferShofetim,  axis := .both,               torahVerse := "Exod 20:13",    title := "Do not give false testimony" }
  , { num := 40,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Exod 20:14",    title := "Do not covet what is not yours to acquire it" }
  , { num := 41,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 5:18",     title := "Do not desire what is not yours" }
  , { num := 42,  polarity := .negative, sefer := .seferNashim,    axis := .beinAdamLaChaveiro, torahVerse := "Exod 21:10",    title := "Do not withhold sh'er, k'sut, or onah from one's wife" }
  , { num := 43,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 25:3",     title := "Do not strike another Jew" }
  , { num := 44,  polarity := .negative, sefer := .seferShofetim,  axis := .both,               torahVerse := "Exod 21:15",    title := "Do not strike your mother or father" }
  , { num := 45,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:14",     title := "Do not curse another Jew" }
  , { num := 46,  polarity := .negative, sefer := .seferShofetim,  axis := .both,               torahVerse := "Exod 21:17",    title := "Do not curse your mother or father" }
  , { num := 47,  polarity := .negative, sefer := .seferKinyan,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 25:14",     title := "Do not cheat in buying and selling" }
  , { num := 48,  polarity := .negative, sefer := .seferKinyan,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 25:17",     title := "Do not verbally abuse (recalling another's sins)" }
  , { num := 49,  polarity := .negative, sefer := .seferKinyan,    axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:20",    title := "Do not verbally abuse a righteous convert" }
  , { num := 50,  polarity := .negative, sefer := .seferKinyan,    axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:20",    title := "Do not cheat a righteous convert" }
  ]

/-- Negative commandments 51–100 (Book p. 202): Charity, Loans, Courts, Testimony, Interpersonal Ethics & Kashrut. -/
def negativeMitzvot2 : List Mitzvah271 :=
  [ { num := 51,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:21",    title := "Do not cause suffering to the widow or orphan" }
  , { num := 52,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:24",    title := "Do not demand repayment if they cannot repay" }
  , { num := 53,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:24",    title := "Do not be a party to interest-bearing transactions" }
  , { num := 54,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Lev 25:37",     title := "Do not lend to a Jew with any type of interest" }
  , { num := 55,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 23:20",    title := "Do not borrow at interest from a Jew" }
  , { num := 56,  polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaChaveiro, torahVerse := "Deut 15:9",     title := "Do not refrain from lending money to a Jew" }
  , { num := 57,  polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaChaveiro, torahVerse := "Deut 15:2",     title := "Do not demand repayment of a loan after Shemittah" }
  , { num := 58,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:6",     title := "Do not take in pledge something needed for cooking" }
  , { num := 59,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:10",    title := "Do not take in pledge by force from a debtor" }
  , { num := 60,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:17",    title := "Do not take in pledge a garment from a widow" }
  , { num := 61,  polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:12",    title := "Do not withhold a pledge when the owner needs it" }
  , { num := 62,  polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaChaveiro, torahVerse := "Deut 15:7",     title := "Do not harden your heart or shut your hand to another Jew" }
  , { num := 63,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Exod 22:27",    title := "Do not curse a judge" }
  , { num := 64,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Deut 1:17",     title := "Do not appoint an unsuitable judge" }
  , { num := 65,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Exod 23:1",     title := "Do not accept nor relate slander or one-sided testimony" }
  , { num := 66,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Exod 23:3",     title := "Do not pity a poor man in trial" }
  , { num := 67,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Exod 23:6",     title := "Do not, as Judge, be influenced by the sinful acts of the accused" }
  , { num := 68,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:17",    title := "Do not, as Judge, subvert justice for a convert or orphan" }
  , { num := 69,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:15",     title := "Do not, as Judge, commit injustice in judgment" }
  , { num := 70,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:15",     title := "Do not, as Judge, favor the eminent in judgment" }
  , { num := 71,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Exod 23:8",     title := "Do not, as Judge, accept a bribe" }
  , { num := 72,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Deut 1:17",     title := "Do not, as Judge, fear the litigants" }
  , { num := 73,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Deut 19:15",    title := "Do not establish fact on the basis of one witness" }
  , { num := 74,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Deut 24:16",    title := "Do not accept a relative's testimony in court" }
  , { num := 75,  polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaChaveiro, torahVerse := "Exod 23:1",     title := "Do not accept a sinner's testimony in court" }
  , { num := 76,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:14",     title := "Do not cause another to stumble or err" }
  , { num := 77,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:16",     title := "Do not relate to another what his accusers say" }
  , { num := 78,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:17",     title := "Do not hate another Jew in your heart" }
  , { num := 79,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:17",     title := "Do not shame (embarrass) anyone" }
  , { num := 80,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:18",     title := "Do not take revenge" }
  , { num := 81,  polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:18",     title := "Do not bear a grudge" }
  , { num := 82,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:16",     title := "Do not keep from rescuing another from danger" }
  , { num := 83,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Lev 19:35",     title := "Do not cheat with measures or weights" }
  , { num := 84,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 25:13-14", title := "Do not own faulty weights or measures" }
  , { num := 85,  polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 19:14",    title := "Do not breach your neighbor's boundaries" }

    -- Kashrut, Agricultural Mixtures & Firstlings (86–109)
  , { num := 86,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 14:21",    title := "Do not eat neveilah (an animal not slaughtered by shechitah)" }
  , { num := 87,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Exod 22:30",    title := "Do not eat treifah" }
  , { num := 88,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 7:23",      title := "Do not eat forbidden fat" }
  , { num := 89,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 7:26",      title := "Do not eat any blood" }
  , { num := 90,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 12:23",    title := "Do not eat a limb from a living animal" }
  , { num := 91,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Exod 23:19",    title := "Do not cook meat in milk" }
  , { num := 92,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Exod 34:26",    title := "Do not eat meat that was cooked in milk" }
  , { num := 93,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:4",      title := "Do not eat meat or milk from non-kosher domestic or wild animals" }
  , { num := 94,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:13",     title := "Do not eat non-kosher fowl" }
  , { num := 95,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:11",     title := "Do not eat non-kosher fish" }
  , { num := 96,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 14:19",    title := "Do not eat winged insects" }
  , { num := 97,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:41",     title := "Do not eat crawling insects" }
  , { num := 98,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:42",     title := "Do not eat fruit or vegetable worms" }
  , { num := 99,  polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:43",     title := "Do not eat seafood and aquatic reptiles" }
  , { num := 100, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 11:44",     title := "Do not eat remasim, a crawling thing" }
  ]

/-- Negative commandments 101–150 (Book p. 202): Chadash, Orlah, Forbidden Relations, Marriage, Priestly Sanctity & Festivals. -/
def negativeMitzvot3 : List Mitzvah271 :=
  [ { num := 101, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 23:14",     title := "Do not eat bread from the new grain before the Omer" }
  , { num := 102, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 23:14",     title := "Do not eat roasted new grain before the Omer" }
  , { num := 103, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 23:14",     title := "Do not eat crushed new grain before the Omer" }
  , { num := 104, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 16:3",     title := "Do not eat chametz in the afternoon before Pesach" }
  , { num := 105, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 19:23",     title := "Do not eat orlah fruit" }
  , { num := 106, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Lev 19:26",     title := "Do not eat the kind of food eaten by a wayward and rebellious son" }
  , { num := 107, polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 22:9",     title := "Do not plant two types of seed together" }
  , { num := 108, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 22:28",     title := "Do not shecht an animal and its offspring on the same day" }
  , { num := 109, polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaMakom,    torahVerse := "Num 18:17",     title := "Do not redeem firstling of a kosher animal" }

    -- Forbidden Relations, Family Purity & Priestly Sanctity (110–143)
  , { num := 110, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:6",      title := "Do not approach intimacy with forbidden relations" }
  , { num := 111, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:7",      title := "Do not uncover your father's nakedness" }
  , { num := 112, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:7",      title := "Do not be intimate with your mother" }
  , { num := 113, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:8",      title := "Do not be intimate with your father's wife" }
  , { num := 114, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:14",     title := "Do not be intimate with your father's brother" }
  , { num := 115, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:15",     title := "Do not be intimate with your daughter-in-law" }
  , { num := 116, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 18:22",     title := "Do not be intimate with a man" }
  , { num := 117, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 18:23",     title := "Do not, as a man, be intimate with an animal" }
  , { num := 118, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 18:23",     title := "Do not, as a woman, be intimate with an animal" }
  , { num := 119, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:10",     title := "Do not be intimate with grandchildren" }
  , { num := 120, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:10",     title := "Do not be intimate with one's daughter" }
  , { num := 121, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:17",     title := "Do not be intimate with a woman and her daughter" }
  , { num := 122, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:17",     title := "Do not be intimate with a woman and her son's daughter" }
  , { num := 123, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:17",     title := "Do not be intimate with a woman and her daughter's daughter" }
  , { num := 124, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:20",     title := "Do not be intimate with a married woman" }
  , { num := 125, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:14",     title := "Do not be intimate with your father's sister-in-law" }
  , { num := 126, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:16",     title := "Do not ever be intimate with a sibling's spouse" }
  , { num := 127, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:9",      title := "Do not be intimate with a sibling or half-sibling" }
  , { num := 128, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:11",     title := "Do not be intimate with your step-mother's daughter" }
  , { num := 129, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:12",     title := "Do not be intimate with your father's sister" }
  , { num := 130, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:13",     title := "Do not be intimate with your mother's sister" }
  , { num := 131, polarity := .negative, sefer := .seferKedusha,   axis := .both,               torahVerse := "Lev 18:18",     title := "Do not be intimate with your wife's sister in your wife's lifetime" }
  , { num := 132, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 18:19",     title := "Do not be intimate with a niddah" }
  , { num := 133, polarity := .negative, sefer := .seferNashim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 23:18",    title := "Do not be intimate with a harlot without kiddushin" }
  , { num := 134, polarity := .negative, sefer := .seferNashim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 24:4",     title := "Do not remarry one's divorced wife if she remarried another man" }
  , { num := 135, polarity := .negative, sefer := .seferNashim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 25:5",     title := "Do not, as a childless widow, marry an outsider" }
  , { num := 136, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 23:2",     title := "Do not marry a man whose privates were severed or crushed" }
  , { num := 137, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 23:3",     title := "Do not marry a mamzer" }
  , { num := 138, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 21:7",      title := "Do not marry a Kohen to a zonah" }
  , { num := 139, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 21:7",      title := "Do not marry a Kohen to a profaned woman" }
  , { num := 140, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 21:7",      title := "Do not marry a Kohen to a divorced woman" }
  , { num := 141, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Lev 21:1",      title := "Do not, as a Kohen, become ritually impure through human remains" }
  , { num := 142, polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:19",     title := "Do not mate one species of animal with another" }
  , { num := 143, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Lev 22:24",     title := "Do not sterilize a man or male animal" }

    -- Sacred Art, Sanctuary Formulas, Festivals & Torah Integrity (144–160)
  , { num := 144, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Exod 20:20",    title := "Do not make an image of a human being, even for ornamentation" }
  , { num := 145, polarity := .negative, sefer := .seferAvoda,     axis := .beinAdamLaMakom,    torahVerse := "Exod 30:32",    title := "Do not replicate the Oil of Anointing" }
  , { num := 146, polarity := .negative, sefer := .seferAvoda,     axis := .beinAdamLaMakom,    torahVerse := "Exod 30:37",    title := "Do not replicate the Incense of the Sanctuary" }
  , { num := 147, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 12:16",    title := "Do not work on the first day of Pesach" }
  , { num := 148, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Exod 12:16",    title := "Do not work on the seventh day of Pesach" }
  , { num := 149, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 23:21",     title := "Do not work on the Festival of Shavuot" }
  , { num := 150, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 23:25",     title := "Do not work on Rosh Hashanah" }
  ]

/-- Negative commandments 151–194 (Book pp. 202–203): Yom Kippur, Festivals, Torah Integrity, Divination, Mixtures, Labor & Amalek. -/
def negativeMitzvot4 : List Mitzvah271 :=
  [ { num := 151, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 23:28",     title := "Do not work on Yom Kippur" }
  , { num := 152, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 23:29",     title := "Do not eat or drink on Yom Kippur" }
  , { num := 153, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 23:35",     title := "Do not work on the first day of Sukkot" }
  , { num := 154, polarity := .negative, sefer := .seferZmanim,    axis := .beinAdamLaMakom,    torahVerse := "Lev 23:36",     title := "Do not work on Shemini Atzeret" }
  , { num := 155, polarity := .negative, sefer := .seferHaMada,    axis := .both,               torahVerse := "Lev 22:32",     title := "Do not do anything leading to a desecration of Hashem's Name" }
  , { num := 156, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Num 15:39",     title := "Do not follow your heart to heresy or your eyes to immorality" }
  , { num := 157, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 12:4",     title := "Do not destroy the Holy or erase Hashem's Name" }
  , { num := 158, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Deut 17:11",    title := "Do not deviate from the rabbinical decrees" }
  , { num := 159, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Deut 13:1",     title := "Do not add to the mitzvot of the Torah" }
  , { num := 160, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Deut 13:1",     title := "Do not detract from the mitzvot of the Torah" }

    -- Pagan Rituals, Divination, Body & Dress Distinctions (161–181)
  , { num := 161, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 26:1",      title := "Do not make a paving stone for genuflection" }
  , { num := 162, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 16:22",    title := "Do not erect a pillar for worship" }
  , { num := 163, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:28",     title := "Do not tattoo your skin in any way" }
  , { num := 164, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 14:1",     title := "Do not tear out your hair over the dead" }
  , { num := 165, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:26",     title := "Do not practice augury or interpretation of omens" }
  , { num := 166, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:26",     title := "Do not practice or use fortune telling, conjuring, or soothsaying" }
  , { num := 167, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:10",    title := "Do not practice divination" }
  , { num := 168, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:10",    title := "Do not practice sorcery" }
  , { num := 169, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:11",    title := "Do not cast charms or spells" }
  , { num := 170, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:11",    title := "Do not act as a medium" }
  , { num := 171, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:11",    title := "Do not act as a wizard" }
  , { num := 172, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:31",     title := "Do not seek information from a medium" }
  , { num := 173, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:31",     title := "Do not seek information from a wizard" }
  , { num := 174, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:11",    title := "Do not seek information from the dead" }
  , { num := 175, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 18:20",    title := "Do not falsely prophesy in the name of Hashem" }
  , { num := 176, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:27",     title := "Do not shave the hair over the temples" }
  , { num := 177, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Lev 19:27",     title := "Do not shave your beard with a razor" }
  , { num := 178, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 22:5",     title := "Do not, as a woman, dress in men's clothing" }
  , { num := 179, polarity := .negative, sefer := .seferHaMada,    axis := .beinAdamLaMakom,    torahVerse := "Deut 22:5",     title := "Do not, as a man, dress in women's clothing" }
  , { num := 180, polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 22:10",    title := "Do not plow using an ox and donkey together" }
  , { num := 181, polarity := .negative, sefer := .seferZeraim,    axis := .beinAdamLaMakom,    torahVerse := "Deut 22:11",    title := "Do not wear a garment of linen and wool" }

    -- Property Care, Vows, Labor Ethics, Safety, Ecology & National Memory (182–194)
  , { num := 182, polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 22:3",     title := "Do not ignore a fellow Jew's lost object" }
  , { num := 183, polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 22:4",     title := "Do not neglect to unload an overburdened animal" }
  , { num := 184, polarity := .negative, sefer := .seferHaflaah,   axis := .both,               torahVerse := "Num 30:3",      title := "Do not fail to keep a promise" }
  , { num := 185, polarity := .negative, sefer := .seferAvoda,     axis := .both,               torahVerse := "Deut 23:22",    title := "Do not delay one's promised or voluntary gift" }
  , { num := 186, polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 23:26",    title := "Do not eat from fields you are working until day's end" }
  , { num := 187, polarity := .negative, sefer := .seferMishpatim, axis := .beinAdamLaChaveiro, torahVerse := "Deut 23:25",    title := "Do not take from fields any produce which you have worked beyond eating on site" }
  , { num := 188, polarity := .negative, sefer := .seferMishpatim, axis := .both,               torahVerse := "Deut 25:4",     title := "Do not muzzle or prevent an animal from eating while working" }
  , { num := 189, polarity := .negative, sefer := .seferKedusha,   axis := .beinAdamLaMakom,    torahVerse := "Deut 22:6",     title := "Do not take a mother bird and her young" }
  , { num := 190, polarity := .negative, sefer := .seferNezikin,   axis := .beinAdamLaChaveiro, torahVerse := "Deut 22:8",     title := "Do not leave any hazard in one's house" }
  , { num := 191, polarity := .negative, sefer := .seferShofetim,  axis := .both,               torahVerse := "Deut 20:19",    title := "Do not destroy fruit-bearing trees during a siege" }
  , { num := 192, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Deut 17:16",    title := "Do not settle in Egypt" }
  , { num := 193, polarity := .negative, sefer := .seferAvoda,     axis := .beinAdamLaMakom,    torahVerse := "Num 5:3",       title := "Do not enter the Temple Mount ritually impure" }
  , { num := 194, polarity := .negative, sefer := .seferShofetim,  axis := .beinAdamLaMakom,    torahVerse := "Deut 25:19",    title := "Do not forget Amalek's affliction of Israel" }
  ]

/--
All 194 Negative Commandments (*Mitzvot Lo Ta'aseh*) observable universally in exile,
following the Chofetz Chaim's *Sefer HaMitzvot HaKatzar* as listed in
*The Indisputable Truth*, pp. 201–203, cross-referenced to Rambam's *Mishneh Torah*
and Written Torah verses.
-/
def negativeMitzvot : List Mitzvah271 :=
  negativeMitzvot1 ++ negativeMitzvot2 ++ negativeMitzvot3 ++ negativeMitzvot4

/-- Combined list of all 271 applicable Biblical commandments (`77` positive + `194` negative). -/
def allApplicableMitzvot : List Mitzvah271 :=
  positiveMitzvot ++ negativeMitzvot


/-! ## 4. Cardinality, Numbering & Data-Integrity Theorems -/

/-- Decomposes any filtered count over all 271 mitzvot across the 5 bounded blocks. -/
private theorem filter_length_all (p : Mitzvah271 → Bool) :
    (allApplicableMitzvot.filter p).length =
      (positiveMitzvot.filter p).length +
      (negativeMitzvot1.filter p).length +
      (negativeMitzvot2.filter p).length +
      (negativeMitzvot3.filter p).length +
      (negativeMitzvot4.filter p).length := by
  simp only [allApplicableMitzvot, negativeMitzvot, List.filter_append, List.length_append]
  omega

/-- Decomposes any universal boolean check over all 271 mitzvot across the 5 bounded blocks. -/
private theorem all_applicable_split (p : Mitzvah271 → Bool) :
    allApplicableMitzvot.all p =
      (positiveMitzvot.all p &&
       negativeMitzvot1.all p &&
       negativeMitzvot2.all p &&
       negativeMitzvot3.all p &&
       negativeMitzvot4.all p) := by
  simp only [allApplicableMitzvot, negativeMitzvot, List.all_append, Bool.and_assoc]

/-- Exact count of positive commandments applicable today (`77`). -/
theorem positive_count_eq_77 : positiveMitzvot.length = 77 := by
  decide

/-- Exact count of negative commandments applicable today (`194`). -/
theorem negative_count_eq_194 : negativeMitzvot.length = 194 := by
  simp only [negativeMitzvot, List.length_append]
  decide

/-- Exact total count of applicable commandments (`77 + 194 = 271`). -/
theorem total_applicable_eq_271 : allApplicableMitzvot.length = 271 := by
  rw [allApplicableMitzvot, List.length_append, positive_count_eq_77, negative_count_eq_194]

/--
**Exile-Suspension Symmetry Theorem:**
Out of the 613 Biblical commandments (`248` positive + `365` negative), exile
without the Temple suspends **exactly 171 positive** and **exactly 171 negative**
commandments (`171 + 171 = 342`), leaving `77 + 194 = 271` universally observable.
-/
theorem exile_suspension_symmetry :
    248 - positiveMitzvot.length = 171 ∧
    365 - negativeMitzvot.length = 171 ∧
    613 - allApplicableMitzvot.length = 342 := by
  rw [positive_count_eq_77, negative_count_eq_194, total_applicable_eq_271]
  decide

/-- Positive commandments are numbered consecutively `1, 2, ..., 77`. -/
theorem positive_numbering_exact :
    positiveMitzvot.map (·.num) = List.range' 1 77 := by
  decide

/-- Negative commandments are numbered consecutively `1, 2, ..., 194`. -/
theorem negative_numbering_exact :
    negativeMitzvot.map (·.num) = List.range' 1 194 := by
  have h1 : negativeMitzvot1.map (·.num) = List.range' 1 50 := by decide
  have h2 : negativeMitzvot2.map (·.num) = List.range' 51 50 := by decide
  have h3 : negativeMitzvot3.map (·.num) = List.range' 101 50 := by decide
  have h4 : negativeMitzvot4.map (·.num) = List.range' 151 44 := by decide
  simp only [negativeMitzvot, List.map_append, h1, h2, h3, h4]
  have r12 : List.range' 1 50 ++ List.range' 51 50 = List.range' 1 100 := by
    simpa using (List.range'_append (s := 1) (m := 50) (n := 50) (step := 1))
  have r123 : List.range' 1 100 ++ List.range' 101 50 = List.range' 1 150 := by
    simpa using (List.range'_append (s := 1) (m := 100) (n := 50) (step := 1))
  have r1234 : List.range' 1 150 ++ List.range' 151 44 = List.range' 1 194 := by
    simpa using (List.range'_append (s := 1) (m := 150) (n := 44) (step := 1))
  rw [r12, r123, r1234]

/-- Every entry in `positiveMitzvot` is tagged with `.positive` polarity. -/
theorem all_positive_polarity_valid :
    positiveMitzvot.all (fun m => m.polarity == .positive) = true := by
  decide

/-- Every entry in `negativeMitzvot` is tagged with `.negative` polarity. -/
theorem all_negative_polarity_valid :
    negativeMitzvot.all (fun m => m.polarity == .negative) = true := by
  simp only [negativeMitzvot, List.all_append]
  decide

/-- Every single one of the 271 commandments carries a non-empty Written Torah verse anchor. -/
theorem all_have_torah_verse :
    allApplicableMitzvot.all (fun m => m.torahVerse != "") = true := by
  rw [all_applicable_split]
  decide

/-- Every single one of the 271 commandments carries a non-empty descriptive title. -/
theorem all_have_nonempty_title :
    allApplicableMitzvot.all (fun m => m.title != "") = true := by
  rw [all_applicable_split]
  decide


/-! ## 5. Mishneh Torah 14-Sefer Breakdown & Exile-Temple Structural Theorem -/

/-- All 14 books of Rambam's *Mishneh Torah* in canonical order. -/
def all14Sefarim : List MishnehTorahSefer :=
  [ .seferHaMada, .seferAhava, .seferZmanim, .seferNashim
  , .seferKedusha, .seferHaflaah, .seferZeraim, .seferAvoda
  , .seferKorbanot, .seferTaharah, .seferNezikin, .seferKinyan
  , .seferMishpatim, .seferShofetim
  ]

/-- Count of applicable exile mitzvot belonging to a given *Mishneh Torah* Sefer. -/
def seferCount (s : MishnehTorahSefer) : Nat :=
  (allApplicableMitzvot.filter (fun m => m.sefer == s)).length

/--
**Structural Theorem (`temple_purity_sefarim_have_zero_exile_mitzvot`):**
Both *Sefer Korbanot* (Sacrifices) and *Sefer Taharah* (Ritual Purity) have **0**
entries in the 271-mitzvah exile catalog — formally explaining why 613 drops to
271 in the absence of a standing Beit HaMikdash.
-/
theorem temple_purity_sefarim_have_zero_exile_mitzvot :
    seferCount .seferKorbanot = 0 ∧ seferCount .seferTaharah = 0 := by
  simp only [seferCount, filter_length_all]
  decide

/--
**Structural Theorem (`sefer_breakdown_sums_to_271`):**
Exact count of applicable exile commandments in every one of Rambam's 14 books
of *Mishneh Torah*, and proof that their sum equals `271`.
-/
theorem sefer_breakdown_sums_to_271 :
    seferCount .seferHaMada    = 62 ∧
    seferCount .seferAhava     = 10 ∧
    seferCount .seferZmanim    = 33 ∧
    seferCount .seferNashim    = 8  ∧
    seferCount .seferKedusha   = 55 ∧
    seferCount .seferHaflaah   = 7  ∧
    seferCount .seferZeraim    = 17 ∧
    seferCount .seferAvoda     = 6  ∧
    seferCount .seferKorbanot  = 0  ∧
    seferCount .seferTaharah   = 0  ∧
    seferCount .seferNezikin   = 22 ∧
    seferCount .seferKinyan    = 5  ∧
    seferCount .seferMishpatim = 16 ∧
    seferCount .seferShofetim  = 30 ∧
    (all14Sefarim.map seferCount).foldl (· + ·) 0 = 271 := by
  simp only [all14Sefarim, List.map, List.foldl, seferCount, filter_length_all]
  decide


/-! ## 6. Relational-Axis Distribution (*Bein Adam LaMakom* vs. *Bein Adam LaChaveiro*) -/

/-- Count of applicable mitzvot along a given relational axis. -/
def axisCount (a : RelationalAxis) : Nat :=
  (allApplicableMitzvot.filter (fun m => m.axis == a)).length

/--
**Structural Theorem (`both_axes_heavily_represented`):**
Both vertical duties (*Bein Adam LaMakom*) and interpersonal duties
(*Bein Adam LaChaveiro*) — together with dual-axis commandments bridging both —
form substantial pillars of the 271 applicable mitzvot and partition the full set.
-/
theorem both_axes_heavily_represented :
    axisCount .beinAdamLaMakom    = 149 ∧
    axisCount .beinAdamLaChaveiro = 72  ∧
    axisCount .both               = 50  ∧
    axisCount .beinAdamLaMakom + axisCount .beinAdamLaChaveiro + axisCount .both = 271 ∧
    axisCount .beinAdamLaMakom ≥ 100 ∧
    axisCount .beinAdamLaChaveiro ≥ 70 ∧
    axisCount .both ≥ 40 := by
  simp only [axisCount, filter_length_all]
  decide


/-! ## 7. Embedding of the Seven Laws of Noah (Sanhedrin 58b; Book pp. 203–205) -/

/-- The Seven Universal Laws of Noah (*Sheva Mitzvot Bnei Noach*, Sanhedrin 58b; Book pp. 204–205). -/
inductive NoahideLaw where
  | noIdolatry             -- 1. Do not profane G-d's Oneness / no idolatry
  | noBlasphemy            -- 2. Do not curse your Creator / desecrate Hashem's Name
  | noMurder               -- 3. Do not murder
  | noTheft                -- 4. Do not steal
  | noSexualImmorality     -- 5. Harness and channel the human libido (no incest/adultery)
  | courtsOfJustice        -- 6. Establish courts of law and ensure justice
  | noLimbFromLivingAnimal -- 7. Do not eat a limb of a living animal
  deriving DecidableEq, Repr

/-- Lookup a commandment in the 271 list by `(polarity, num)`. -/
def findMitzvah (p : Polarity) (n : Nat) : Option Mitzvah271 :=
  allApplicableMitzvot.find? (fun m => m.polarity == p && m.num == n)

/-- Decomposes `findMitzvah` across the 5 bounded blocks via `List.find?_append`. -/
private theorem findMitzvah_split (p : Polarity) (n : Nat) :
    findMitzvah p n =
      (positiveMitzvot.find? (fun m => m.polarity == p && m.num == n)).or
        ((negativeMitzvot1.find? (fun m => m.polarity == p && m.num == n)).or
          ((negativeMitzvot2.find? (fun m => m.polarity == p && m.num == n)).or
            ((negativeMitzvot3.find? (fun m => m.polarity == p && m.num == n)).or
              (negativeMitzvot4.find? (fun m => m.polarity == p && m.num == n))))) := by
  simp only [findMitzvah, allApplicableMitzvot, negativeMitzvot, List.find?_append, Option.or_assoc]

/-- Primary canonical anchor in the 271 applicable mitzvot for each of the 7 Noahide laws. -/
def noahideAnchor : NoahideLaw → Polarity × Nat
  | .noIdolatry             => (.negative, 8)   -- Exod 20:3: Do not contemplate that there is any other G-d
  | .noBlasphemy            => (.negative, 155) -- Lev 22:32: Do not do anything leading to desecration of Hashem's Name
  | .noMurder               => (.negative, 32)  -- Exod 20:13: Do not kill a human being
  | .noTheft                => (.negative, 34)  -- Lev 19:11: Do not steal any object or money
  | .noSexualImmorality     => (.negative, 110) -- Lev 18:6: Do not approach intimacy with forbidden relations
  | .courtsOfJustice        => (.negative, 69)  -- Lev 19:15: Do not, as Judge, commit injustice in judgment
  | .noLimbFromLivingAnimal => (.negative, 90)  -- Deut 12:23: Do not eat a limb from a living animal

/-- All 7 Noahide laws in canonical order. -/
def all7NoahideLaws : List NoahideLaw :=
  [ .noIdolatry, .noBlasphemy, .noMurder, .noTheft
  , .noSexualImmorality, .courtsOfJustice, .noLimbFromLivingAnimal
  ]

/--
**Theorem (`noahide_ethical_core_embedded`):**
Every single one of the Seven Laws of Noah embeds directly into a distinct,
verified commandment inside the 271 universally applicable exile commandments,
confirming that the universal Noahide ethical core is a strict subset of Israel's
applicable Torah obligations (Book pp. 203–205; Rambam, *Hilchot Melachim* 9:1).
-/
theorem noahide_ethical_core_embedded :
    all7NoahideLaws.length = 7 ∧
    (all7NoahideLaws.all (fun law =>
      let (p, n) := noahideAnchor law
      (findMitzvah p n).isSome)) = true ∧
    (all7NoahideLaws.map noahideAnchor).Nodup ∧
    (findMitzvah .negative 8).map (·.torahVerse)   = some "Exod 20:3" ∧
    (findMitzvah .negative 155).map (·.torahVerse) = some "Lev 22:32" ∧
    (findMitzvah .negative 32).map (·.torahVerse)  = some "Exod 20:13" ∧
    (findMitzvah .negative 34).map (·.torahVerse)  = some "Lev 19:11" ∧
    (findMitzvah .negative 110).map (·.torahVerse) = some "Lev 18:6" ∧
    (findMitzvah .negative 69).map (·.torahVerse)  = some "Lev 19:15" ∧
    (findMitzvah .negative 90).map (·.torahVerse)  = some "Deut 12:23" := by
  simp only [all7NoahideLaws, List.all, noahideAnchor, findMitzvah_split]
  decide


/-! ## 8. Module Catalog -/

/-- Cross-referenced catalog entries for `TorahAxioms.Primary.ApplicableMitzvot271`. -/
def catalog : List Entry :=
  [ { id        := "PRIM-271-01"
    , title     := "Complete 271 Applicable Exile Commandments (77 Positive + 194 Negative)"
    , bookPages := "pp. 201–203"
    , tier      := .halakhic
    , summary   := "Encodes all 77 positive and 194 negative Biblical commandments observable today without the Temple, verifies exact consecutive numbering, non-empty Written Torah verse citations, and the 171/171 exile-suspension symmetry out of 613."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 201–203 (PDF pp. 207–209)", note := "Complete compilation of 77 positive and 194 negative mitzvot observable today." }
      , { kind := .torah,      ref := "Exodus 20:2–14; Leviticus 18–19; Deuteronomy 6:4–9, 15, 22–25", note := "Written Torah verse anchors for all 271 applicable commandments." }
      , { kind := .talmud,     ref := "Talmud Bavli, Makkot 23b", note := "Canonical 613 Biblical commandments: 248 positive (*Aseh*) + 365 negative (*Lo Ta'aseh*)." }
      , { kind := .commentary, ref := "Chofetz Chaim, Sefer HaMitzvot HaKatzar; Rambam, Mishneh Torah (14 Sefarim)", note := "Authoritative exile enumeration (77 + 194 = 271) and 14-Sefer halakhic taxonomy." }
      ]
    }
  , { id        := "PRIM-271-02"
    , title     := "Mishneh Torah 14-Sefer Structural Taxonomy & Temple-Exile Delta"
    , bookPages := "pp. 201–203"
    , tier      := .deductive
    , summary   := "Proves the exact distribution of the 271 commandments across all 14 Sefarim of Rambam's Mishneh Torah, demonstrating zero exile entries in Sefer Korbanot and Sefer Taharah, and heavy representation across both Bein Adam LaMakom and Bein Adam LaChaveiro."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, p. 201", note := "Sefer-by-Sefer organization of applicable positive mitzvot following Rambam's Mishneh Torah." }
      , { kind := .talmud,     ref := "Mishnah Yoma 8:9", note := "Foundational division between Bein Adam LaMakom and Bein Adam LaChaveiro." }
      , { kind := .commentary, ref := "Rambam, Mishneh Torah, Introduction & Sefer HaMitzvot", note := "14-Sefer architecture explaining which laws require a standing Temple or Sanhedrin." }
      ]
    }
  , { id        := "PRIM-271-03"
    , title     := "Noahide Universal Ethical Core Embedded Inside the 271 Mitzvot"
    , bookPages := "pp. 203–205"
    , tier      := .halakhic
    , summary   := "Constructively maps all Seven Laws of Noah (no idolatry, no blasphemy/Chillul Hashem, no murder, no theft, no sexual immorality, courts of justice, no limb from a living animal) to distinct verified witnesses inside the 271 applicable commandments."
    , sources   :=
      [ { kind := .book,       ref := "The Indisputable Truth, pp. 203–205 (PDF pp. 209–211)", note := "'Being a Righteous Non-Jew' and the Seven Laws of Noah." }
      , { kind := .torah,      ref := "Genesis 9:4; Exodus 20:3,13; Leviticus 18:6, 19:11,15, 22:32; Deuteronomy 12:23", note := "Scriptural foundations for the seven Noahide principles." }
      , { kind := .talmud,     ref := "Talmud Bavli, Sanhedrin 56a–58b", note := "Derivation and enumeration of the Seven Laws of Noah." }
      , { kind := .commentary, ref := "Rambam, Mishneh Torah, Hilchot Melachim 8:11–9:1", note := "Six precepts given to Adam plus limb of a living animal added to Noah." }
      ]
    }
  ]

/-- Verification that the module catalog is non-empty and every entry is well-cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by
  decide

end TorahAxioms.Primary.ApplicableMitzvot271
