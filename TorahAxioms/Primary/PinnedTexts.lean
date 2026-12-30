import TorahAxioms.Kernel

/-!
# TorahAxioms.Primary.PinnedTexts

Live Sefaria primary-source corpus & charitable textual citation audit for
*The Indisputable Truth*, cross-referenced against verbatim Hebrew/Aramaic and
English passages from:
1. **Written Torah (Tanakh)** — 25 passages (Chumash, Prophets, Writings)
2. **Mishnah / Pirkei Avot** — 10 passages
3. **Babylonian Talmud (Bavli)** — 26 landmark folios (pinpointed by segment)
4. **Classical Midrash** — 2 passages (*Vayikra Rabbah*, *Bereishit Rabbah*)
5. **Rambam (*Mishneh Torah*)** — 6 foundational halakhic rulings

All 69 primary passages were fetched directly from the live Sefaria API v3
(`https://www.sefaria.org/api/v3/texts/<REF>?version=english&version=hebrew`),
cleaned of HTML markup, and pinned verbatim so every reader can inspect the
living sources behind the book and verify citations gently and transparently.

All theorems compile in pure Lean 4.34 (`Init` + `TorahAxioms.Kernel`),
with zero `sorry` and zero custom `axiom`.
-/

namespace TorahAxioms.Primary.PinnedTexts

open TorahAxioms

/-- Fine-grained primary Jewish textual stratum for pinned Sefaria passages. -/
inductive PrimaryCorpus where
  | writtenTorah
  | mishnah
  | babylonianTalmud
  | midrash
  | rambam
  deriving DecidableEq, Repr

/-- Map each primary textual stratum to `TorahAxioms.SourceKind`. -/
def PrimaryCorpus.toSourceKind : PrimaryCorpus → SourceKind
  | .writtenTorah     => .torah
  | .mishnah          => .talmud
  | .babylonianTalmud => .talmud
  | .midrash          => .midrash
  | .rambam           => .commentary

/-- A live-fetched, verbatim Sefaria primary-source passage in Hebrew/Aramaic and English. -/
structure PinnedPassage where
  id         : String
  corpus     : PrimaryCorpus
  ref        : String
  sefariaUrl : String
  bookPages  : String
  topic      : String
  hebrew     : String
  english    : String
  deriving DecidableEq, Repr

/-- Convert a pinned primary passage into a `TorahAxioms.Citation`. -/
def PinnedPassage.toCitation (p : PinnedPassage) : Citation :=
  { kind := p.corpus.toSourceKind, ref := p.ref, note := p.topic }

/-- Gentle, factual classification of how *The Indisputable Truth* cites a primary source. -/
inductive AuditStatus where
  | verbatimMatch
  | paraphraseAccurate
  | minorSlipNoted
  deriving DecidableEq, Repr

/-- A transparent, charitable textual cross-check between the book and pinned Sefaria texts. -/
structure AuditFinding where
  id                 : String
  bookPages          : String
  passageId          : String
  status             : AuditStatus
  bookClaim          : String
  primaryTextSummary : String
  charitableNote     : String
  deriving DecidableEq, Repr

/-- Decidable uniqueness check for string identifiers. -/
def allUnique : List String → Bool
  | []      => true
  | x :: xs => !(xs.contains x) && allUnique xs

/-!
## 1. Pinned Sefaria Primary Corpus (69 Verbatim Passages)
-/

def pinnedPassages : List PinnedPassage := [
  { id := "gen_1_1", corpus := .writtenTorah, ref := "Genesis 1:1",
    sefariaUrl := "https://www.sefaria.org/Genesis_1:1", bookPages := "pp. 12-16, 184",
    topic := "Creation ex nihilo; First Cause",
    hebrew := "בְּרֵאשִׁ֖ית בָּרָ֣א אֱלֹהִ֑ים אֵ֥ת הַשָּׁמַ֖יִם וְאֵ֥ת הָאָֽרֶץ׃",
    english := "When God began to create heaven and earth --" },
  { id := "gen_1_27", corpus := .writtenTorah, ref := "Genesis 1:27",
    sefariaUrl := "https://www.sefaria.org/Genesis_1:27", bookPages := "pp. 80, 157",
    topic := "Humanity created in the Divine image (Tzelem Elokim)",
    hebrew := "וַיִּבְרָ֨א אֱלֹהִ֤ים ׀ אֶת־הָֽאָדָם֙ בְּצַלְמ֔וֹ בְּצֶ֥לֶם אֱלֹהִ֖ים בָּרָ֣א אֹת֑וֹ זָכָ֥ר וּנְקֵבָ֖ה בָּרָ֥א אֹתָֽם׃",
    english := "And God created humankind in the divine image, creating it in the image of God -- creating them male and female." },
  { id := "gen_2_7", corpus := .writtenTorah, ref := "Genesis 2:7",
    sefariaUrl := "https://www.sefaria.org/Genesis_2:7", bookPages := "pp. 80-82",
    topic := "Soul breathed into human form (Nishmat Chayim)",
    hebrew := "וַיִּ֩יצֶר֩ יְהֹוָ֨ה אֱלֹהִ֜ים אֶת־הָֽאָדָ֗ם עָפָר֙ מִן־הָ֣אֲדָמָ֔ה וַיִּפַּ֥ח בְּאַפָּ֖יו נִשְׁמַ֣ת חַיִּ֑ים וַיְהִ֥י הָֽאָדָ֖ם לְנֶ֥פֶשׁ חַיָּֽה׃",
    english := "the ETERNAL God formed a Human from the soil's humus, blowing into his nostrils the breath of life: the Human became a living being." },
  { id := "gen_5_1", corpus := .writtenTorah, ref := "Genesis 5:1",
    sefariaUrl := "https://www.sefaria.org/Genesis_5:1", bookPages := "pp. 80, 157",
    topic := "Universal human dignity rooted in Adam's Divine likeness",
    hebrew := "זֶ֣ה סֵ֔פֶר תּוֹלְדֹ֖ת אָדָ֑ם בְּי֗וֹם בְּרֹ֤א אֱלֹהִים֙ אָדָ֔ם בִּדְמ֥וּת אֱלֹהִ֖ים עָשָׂ֥ה אֹתֽוֹ׃",
    english := "This is the record of Adam's line. -- When God created humankind, it was made in the likeness of God;" },
  { id := "gen_9_4_6", corpus := .writtenTorah, ref := "Genesis 9:4-6",
    sefariaUrl := "https://www.sefaria.org/Genesis_9:4-6", bookPages := "pp. 18, 203",
    topic := "Prohibition of blood/flesh from living animal and sanctity of human life",
    hebrew := "אַךְ־בָּשָׂ֕ר בְּנַפְשׁ֥וֹ דָמ֖וֹ לֹ֥א תֹאכֵֽלוּ׃ וְאַ֨ךְ אֶת־דִּמְכֶ֤ם לְנַפְשֹֽׁתֵיכֶם֙ אֶדְרֹ֔שׁ מִיַּ֥ד כׇּל־חַיָּ֖ה אֶדְרְשֶׁ֑נּוּ וּמִיַּ֣ד הָֽאָדָ֗ם מִיַּד֙ אִ֣ישׁ אָחִ֔יו אֶדְרֹ֖שׁ אֶת־נֶ֥פֶשׁ הָֽאָדָֽם׃ שֹׁפֵךְ֙ דַּ֣ם הָֽאָדָ֔ם בָּֽאָדָ֖ם דָּמ֣וֹ יִשָּׁפֵ֑ךְ כִּ֚י בְּצֶ֣לֶם אֱלֹהִ֔ים עָשָׂ֖ה אֶת־הָאָדָֽם׃",
    english := "You must not, however, eat flesh with its life-blood in it. But for your own life-blood I will require a reckoning: I will require it of every animal; of humankind, too, will I require a reckoning for human life, of everyone for each other! Whoever sheds human blood, By human [hands] shall their blood be shed; For in the image of God Was humankind made." },
  { id := "gen_17_12", corpus := .writtenTorah, ref := "Genesis 17:12",
    sefariaUrl := "https://www.sefaria.org/Genesis_17:12", bookPages := "pp. 43-44",
    topic := "Covenant of circumcision on the eighth day",
    hebrew := "וּבֶן־שְׁמֹנַ֣ת יָמִ֗ים יִמּ֥וֹל לָכֶ֛ם כׇּל־זָכָ֖ר לְדֹרֹתֵיכֶ֑ם יְלִ֣יד בָּ֔יִת וּמִקְנַת־כֶּ֙סֶף֙ מִכֹּ֣ל בֶּן־נֵכָ֔ר אֲשֶׁ֛ר לֹ֥א מִֽזַּרְעֲךָ֖ הֽוּא׃",
    english := "And throughout the generations, every male among you shall be circumcised at the age of eight days. As for the homeborn slave and the one bought from an outsider who is not of your offspring," },
  { id := "exod_19_18_19", corpus := .writtenTorah, ref := "Exodus 19:18-19",
    sefariaUrl := "https://www.sefaria.org/Exodus_19:18-19", bookPages := "pp. 30, 65-67",
    topic := "Public national revelation at Mount Sinai",
    hebrew := "וְהַ֤ר סִינַי֙ עָשַׁ֣ן כֻּלּ֔וֹ מִ֠פְּנֵ֠י אֲשֶׁ֨ר יָרַ֥ד עָלָ֛יו יְהֹוָ֖ה בָּאֵ֑שׁ וַיַּ֤עַל עֲשָׁנוֹ֙ כְּעֶ֣שֶׁן הַכִּבְשָׁ֔ן וַיֶּחֱרַ֥ד כׇּל־הָהָ֖ר מְאֹֽד׃ וַֽיְהִי֙ ק֣וֹל הַשֹּׁפָ֔ר הוֹלֵ֖ךְ וְחָזֵ֣ק מְאֹ֑ד מֹשֶׁ֣ה יְדַבֵּ֔ר וְהָאֱלֹהִ֖ים יַעֲנֶ֥נּוּ בְקֽוֹל׃",
    english := "Now Mount Sinai was all in smoke, for GOD had come down upon it in fire; the smoke rose like the smoke of a kiln, and the whole mountain trembled violently. The blare of the horn grew louder and louder. As Moses spoke, God answered him in thunder." },
  { id := "exod_23_2", corpus := .writtenTorah, ref := "Exodus 23:2",
    sefariaUrl := "https://www.sefaria.org/Exodus_23:2", bookPages := "pp. 32, 200",
    topic := "Follow the majority in halakhic adjudication (Acharei Rabbim Lehatot)",
    hebrew := "לֹֽא־תִהְיֶ֥ה אַחֲרֵֽי־רַבִּ֖ים לְרָעֹ֑ת וְלֹא־תַעֲנֶ֣ה עַל־רִ֗ב לִנְטֹ֛ת אַחֲרֵ֥י רַבִּ֖ים לְהַטֹּֽת׃",
    english := "You shall neither side with the mighty to do wrong -- you shall not give perverse testimony in a dispute so as to pervert it in favor of the mighty --" },
  { id := "exod_31_15", corpus := .writtenTorah, ref := "Exodus 31:15",
    sefariaUrl := "https://www.sefaria.org/Exodus_31:15", bookPages := "pp. 131-133",
    topic := "Shabbat as an eternal sign and day of sacred rest",
    hebrew := "שֵׁ֣שֶׁת יָמִים֮ יֵעָשֶׂ֣ה מְלָאכָה֒ וּבַיּ֣וֹם הַשְּׁבִיעִ֗י שַׁבַּ֧ת שַׁבָּת֛וֹן קֹ֖דֶשׁ לַיהֹוָ֑ה כׇּל־הָעֹשֶׂ֧ה מְלָאכָ֛ה בְּי֥וֹם הַשַּׁבָּ֖ת מ֥וֹת יוּמָֽת׃",
    english := "Six days may work be done, but on the seventh day there shall be a sabbath of complete rest, holy to GOD; whoever does work on the sabbath day shall be put to death." },
  { id := "lev_11_3_9", corpus := .writtenTorah, ref := "Leviticus 11:3-9",
    sefariaUrl := "https://www.sefaria.org/Leviticus_11:3-9", bookPages := "pp. 44-46",
    topic := "Kosher land animals (split hooves & cud; pig exception) and fish (fins & scales)",
    hebrew := "כֹּ֣ל ׀ מַפְרֶ֣סֶת פַּרְסָ֗ה וְשֹׁסַ֤עַת שֶׁ֙סַע֙ פְּרָסֹ֔ת מַעֲלַ֥ת גֵּרָ֖ה בַּבְּהֵמָ֑ה אֹתָ֖הּ תֹּאכֵֽלוּ׃ וְאֶת־הַ֠חֲזִ֠יר כִּֽי־מַפְרִ֨יס פַּרְסָ֜ה ה֗וּא וְשֹׁסַ֥ע שֶׁ֙סַע֙ פַּרְסָ֔ה וְה֖וּא גֵּרָ֣ה לֹֽא־יִגָּ֑ר טָמֵ֥א ה֖וּא לָכֶֽם׃ מִבְּשָׂרָם֙ לֹ֣א תֹאכֵ֔לוּ וּבְנִבְלָתָ֖ם לֹ֣א תִגָּ֑עוּ טְמֵאִ֥ים הֵ֖ם לָכֶֽם׃ אֶת־זֶה֙ תֹּֽאכְל֔וּ מִכֹּ֖ל אֲשֶׁ֣ר בַּמָּ֑יִם כֹּ֣ל אֲשֶׁר־לוֹ֩ סְנַפִּ֨יר וְקַשְׂקֶ֜שֶׂת בַּמַּ֗יִם בַּיַּמִּ֛ים וּבַנְּחָלִ֖ים אֹתָ֥ם תֹּאכֵֽלוּ׃",
    english := "any animal that has true hoofs, with clefts through the hoofs, and that chews the cud -- such you may eat. and the swine -- although it has true hoofs, with the hoofs cleft through, it does not chew the cud: it is impure for you. You shall not eat of their flesh or touch their carcasses; they are impure for you. These you may eat of all that live in water: anything in water, whether in the seas or in the streams, that has fins and scales -- these you may eat." },
  { id := "lev_19_18", corpus := .writtenTorah, ref := "Leviticus 19:18",
    sefariaUrl := "https://www.sefaria.org/Leviticus_19:18", bookPages := "pp. 18, 128",
    topic := "Love your neighbor as yourself (Ve'ahavta Lere'acha Kamocha)",
    hebrew := "לֹֽא־תִקֹּ֤ם וְלֹֽא־תִטֹּר֙ אֶת־בְּנֵ֣י עַמֶּ֔ךָ וְאָֽהַבְתָּ֥ לְרֵעֲךָ֖ כָּמ֑וֹךָ אֲנִ֖י יְהֹוָֽה׃",
    english := "You shall not take vengeance or bear a grudge against members of your people. Love your fellow as yourself: I am GOD." },
  { id := "num_11_16_17", corpus := .writtenTorah, ref := "Numbers 11:16-17",
    sefariaUrl := "https://www.sefaria.org/Numbers_11:16-17", bookPages := "pp. 32-33",
    topic := "Seventy elders and institutional Sanhedrin authority",
    hebrew := "וַיֹּ֨אמֶר יְהֹוָ֜ה אֶל־מֹשֶׁ֗ה אֶסְפָה־לִּ֞י שִׁבְעִ֣ים אִישׁ֮ מִזִּקְנֵ֣י יִשְׂרָאֵל֒ אֲשֶׁ֣ר יָדַ֔עְתָּ כִּי־הֵ֛ם זִקְנֵ֥י הָעָ֖ם וְשֹׁטְרָ֑יו וְלָקַחְתָּ֤ אֹתָם֙ אֶל־אֹ֣הֶל מוֹעֵ֔ד וְהִֽתְיַצְּב֥וּ שָׁ֖ם עִמָּֽךְ׃ וְיָרַדְתִּ֗י וְדִבַּרְתִּ֣י עִמְּךָ֮ שָׁם֒ וְאָצַלְתִּ֗י מִן־הָר֛וּחַ אֲשֶׁ֥ר עָלֶ֖יךָ וְשַׂמְתִּ֣י עֲלֵיהֶ֑ם וְנָשְׂא֤וּ אִתְּךָ֙ בְּמַשָּׂ֣א הָעָ֔ם וְלֹא־תִשָּׂ֥א אַתָּ֖ה לְבַדֶּֽךָ׃",
    english := "Then GOD said to Moses, \"Gather for Me seventy of Israel's elders of whom you have experience as elders and officers of the people, and bring them to the Tent of Meeting and let them take their place there with you. I will come down and speak with you there, and I will draw upon the spirit that is on you and put it upon them; they shall share the burden of the people with you, and you shall not bear it alone." },
  { id := "num_12_14_15", corpus := .writtenTorah, ref := "Numbers 12:14-15",
    sefariaUrl := "https://www.sefaria.org/Numbers_12:14-15", bookPages := "pp. 32-33",
    topic := "Miriam's seven-day quarantine: Biblical root of Dayo in Kal VaChomer",
    hebrew := "וַיֹּ֨אמֶר יְהֹוָ֜ה אֶל־מֹשֶׁ֗ה וְאָבִ֙יהָ֙ יָרֹ֤ק יָרַק֙ בְּפָנֶ֔יהָ הֲלֹ֥א תִכָּלֵ֖ם שִׁבְעַ֣ת יָמִ֑ים תִּסָּגֵ֞ר שִׁבְעַ֤ת יָמִים֙ מִח֣וּץ לַֽמַּחֲנֶ֔ה וְאַחַ֖ר תֵּאָסֵֽף׃ וַתִּסָּגֵ֥ר מִרְיָ֛ם מִח֥וּץ לַֽמַּחֲנֶ֖ה שִׁבְעַ֣ת יָמִ֑ים וְהָעָם֙ לֹ֣א נָסַ֔ע עַד־הֵאָסֵ֖ף מִרְיָֽם׃",
    english := "But GOD said to Moses, \"If her father spat in her face, would she not bear her shame for seven days? Let her be shut out of camp for seven days, and then let her be readmitted.\" So Miriam was shut out of camp seven days; and the people did not march on until Miriam was readmitted." },
  { id := "num_15_37_38", corpus := .writtenTorah, ref := "Numbers 15:37-38",
    sefariaUrl := "https://www.sefaria.org/Numbers_15:37-38", bookPages := "pp. 119, 200",
    topic := "Commandment of Tzitzit across all generations",
    hebrew := "וַיֹּ֥אמֶר יְהֹוָ֖ה אֶל־מֹשֶׁ֥ה לֵּאמֹֽר׃ דַּבֵּ֞ר אֶל־בְּנֵ֤י יִשְׂרָאֵל֙ וְאָמַרְתָּ֣ אֲלֵהֶ֔ם וְעָשׂ֨וּ לָהֶ֥ם צִיצִ֛ת עַל־כַּנְפֵ֥י בִגְדֵיהֶ֖ם לְדֹרֹתָ֑ם וְנָ֥תְנ֛וּ עַל־צִיצִ֥ת הַכָּנָ֖ף פְּתִ֥יל תְּכֵֽלֶת׃",
    english := "GOD said to Moses as follows: Speak to the Israelite people and instruct them to make for themselves fringes on the corners of their garments throughout the ages; let them attach a cord of blue to the fringe at each corner." },
  { id := "deut_4_32_39", corpus := .writtenTorah, ref := "Deuteronomy 4:32-39",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_4:32-39", bookPages := "pp. 65-68",
    topic := "Uniqueness of national Sinai revelation and strict monotheism",
    hebrew := "כִּ֣י שְׁאַל־נָא֩ לְיָמִ֨ים רִֽאשֹׁנִ֜ים אֲשֶׁר־הָי֣וּ לְפָנֶ֗יךָ לְמִן־הַיּוֹם֙ אֲשֶׁר֩ בָּרָ֨א אֱלֹהִ֤ים ׀ אָדָם֙ עַל־הָאָ֔רֶץ וּלְמִקְצֵ֥ה הַשָּׁמַ֖יִם וְעַד־קְצֵ֣ה הַשָּׁמָ֑יִם הֲנִֽהְיָ֗ה כַּדָּבָ֤ר הַגָּדוֹל֙ הַזֶּ֔ה א֖וֹ הֲנִשְׁמַ֥ע כָּמֹֽהוּ׃ הֲשָׁ֣מַֽע עָם֩ ק֨וֹל אֱלֹהִ֜ים מְדַבֵּ֧ר מִתּוֹךְ־הָאֵ֛שׁ כַּאֲשֶׁר־שָׁמַ֥עְתָּ אַתָּ֖ה וַיֶּֽחִי׃ אַתָּה֙ הׇרְאֵ֣תָ לָדַ֔עַת כִּ֥י יְהֹוָ֖ה ה֣וּא הָאֱלֹהִ֑ים אֵ֥ין ע֖וֹד מִלְּבַדּֽוֹ׃ וְיָדַעְתָּ֣ הַיּ֗וֹם וַהֲשֵׁבֹתָ֮ אֶל־לְבָבֶ֒ךָ֒ כִּ֤י יְהֹוָה֙ ה֣וּא הָֽאֱלֹהִ֔ים בַּשָּׁמַ֣יִם מִמַּ֔עַל וְעַל־הָאָ֖רֶץ מִתָּ֑חַת אֵ֖ין עֽוֹד׃",
    english := "You have but to inquire about bygone ages that came before you, ever since God created humankind on earth, from one end of heaven to the other: has anything as grand as this ever happened, or has its like ever been known? Has any people heard the voice of a god speaking out of a fire, as you have, and survived? It has been clearly demonstrated to you that the ETERNAL alone is God; there is none else. Know therefore this day and keep in mind that the ETERNAL alone is God in heaven above and on earth below; there is no other." },
  { id := "deut_6_4_8", corpus := .writtenTorah, ref := "Deuteronomy 6:4-8",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_6:4-8", bookPages := "pp. 119, 163, 200",
    topic := "Shema Yisrael: Divine unity, love of God, transmission, and Tefillin",
    hebrew := "שְׁמַ֖ע יִשְׂרָאֵ֑ל יְהֹוָ֥ה אֱלֹהֵ֖ינוּ יְהֹוָ֥ה ׀ אֶחָֽד׃ וְאָ֣הַבְתָּ֔ אֵ֖ת יְהֹוָ֣ה אֱלֹהֶ֑יךָ בְּכׇל־לְבָבְךָ֥ וּבְכׇל־נַפְשְׁךָ֖ וּבְכׇל־מְאֹדֶֽךָ׃ וְשִׁנַּנְתָּ֣ם לְבָנֶ֔יךָ וְדִבַּרְתָּ֖ בָּ֑ם בְּשִׁבְתְּךָ֤ בְּבֵיתֶ֙ךָ֙ וּבְלֶכְתְּךָ֣ בַדֶּ֔רֶךְ וּֽבְשׇׁכְבְּךָ֖ וּבְקוּמֶֽךָ׃ וּקְשַׁרְתָּ֥ם לְא֖וֹת עַל־יָדֶ֑ךָ וְהָי֥וּ לְטֹטָפֹ֖ת בֵּ֥ין עֵינֶֽיךָ׃",
    english := "Hear, O Israel! The ETERNAL is our God, the ETERNAL alone. You shall love the ETERNAL your God with all your heart and with all your soul and with all your might. Impress them upon your children. Recite them when you stay at home and when you are away, when you lie down and when you get up. Bind them as a sign on your hand and let them serve as a symbol on your forehead;" },
  { id := "deut_12_21", corpus := .writtenTorah, ref := "Deuteronomy 12:21",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_12:21", bookPages := "pp. 32, 47",
    topic := "Slaughter 'as I have commanded you': internal Written Torah pointer to Oral Law",
    hebrew := "כִּֽי־יִרְחַ֨ק מִמְּךָ֜ הַמָּק֗וֹם אֲשֶׁ֨ר יִבְחַ֜ר יְהֹוָ֣ה אֱלֹהֶ֘יךָ֮ לָשׂ֣וּם שְׁמ֣וֹ שָׁם֒ וְזָבַחְתָּ֞ מִבְּקָרְךָ֣ וּמִצֹּֽאנְךָ֗ אֲשֶׁ֨ר נָתַ֤ן יְהֹוָה֙ לְךָ֔ כַּאֲשֶׁ֖ר צִוִּיתִ֑ךָ וְאָֽכַלְתָּ֙ בִּשְׁעָרֶ֔יךָ בְּכֹ֖ל אַוַּ֥ת נַפְשֶֽׁךָ׃",
    english := "If the place where GOD has chosen to establish the divine name is too far from you, you may slaughter any of the cattle or sheep that GOD gives you, as I have instructed you; and you may eat to your heart's content in your settlements." },
  { id := "deut_13_1_5", corpus := .writtenTorah, ref := "Deuteronomy 13:1-5",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_13:1-5", bookPages := "pp. 26-29, 164",
    topic := "Immutability of Torah (Bal Tosif/Bal Tigra) and testing miracle-claiming prophets",
    hebrew := "אֵ֣ת כׇּל־הַדָּבָ֗ר אֲשֶׁ֤ר אָנֹכִי֙ מְצַוֶּ֣ה אֶתְכֶ֔ם אֹת֥וֹ תִשְׁמְר֖וּ לַעֲשׂ֑וֹת לֹא־תֹסֵ֣ף עָלָ֔יו וְלֹ֥א תִגְרַ֖ע מִמֶּֽנּוּ׃ {פ} כִּֽי־יָק֤וּם בְּקִרְבְּךָ֙ נָבִ֔יא א֖וֹ חֹלֵ֣ם חֲל֑וֹם וְנָתַ֥ן אֵלֶ֛יךָ א֖וֹת א֥וֹ מוֹפֵֽת׃ לֹ֣א תִשְׁמַ֗ע אֶל־דִּבְרֵי֙ הַנָּבִ֣יא הַה֔וּא א֛וֹ אֶל־חוֹלֵ֥ם הַחֲל֖וֹם הַה֑וּא כִּ֣י מְנַסֶּ֞ה יְהֹוָ֤ה אֱלֹֽהֵיכֶם֙ אֶתְכֶ֔ם לָדַ֗עַת הֲיִשְׁכֶ֤ם אֹֽהֲבִים֙ אֶת־יְהֹוָ֣ה אֱלֹהֵיכֶ֔ם בְּכׇל־לְבַבְכֶ֖ם וּבְכׇל־נַפְשְׁכֶֽם׃",
    english := "Be careful to observe only that which I enjoin upon you: neither add to it nor take away from it. If there appears among you a prophet or a dream-diviner, who gives you a sign or a portent, do not heed the words of that prophet or that dream-diviner. For the ETERNAL your God is testing you to see whether you really love the ETERNAL your God with all your heart and soul." },
  { id := "deut_16_19", corpus := .writtenTorah, ref := "Deuteronomy 16:19",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_16:19", bookPages := "pp. 4-6",
    topic := "Prohibition of bribery: bias blinds even the wise",
    hebrew := "לֹא־תַטֶּ֣ה מִשְׁפָּ֔ט לֹ֥א תַכִּ֖יר פָּנִ֑ים וְלֹא־תִקַּ֣ח שֹׁ֔חַד כִּ֣י הַשֹּׁ֗חַד יְעַוֵּר֙ עֵינֵ֣י חֲכָמִ֔ים וִֽיסַלֵּ֖ף דִּבְרֵ֥י צַדִּיקִֽם׃",
    english := "You shall not judge unfairly: you shall show no partiality; you shall not take bribes, for bribes blind the eyes of the discerning and upset the plea of the just." },
  { id := "deut_17_8_11", corpus := .writtenTorah, ref := "Deuteronomy 17:8-11",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_17:8-11", bookPages := "pp. 32-33, 200",
    topic := "Supreme court (Sanhedrin) interpretive authority in Oral Law",
    hebrew := "כִּ֣י יִפָּלֵא֩ מִמְּךָ֨ דָבָ֜ר לַמִּשְׁפָּ֗ט בֵּֽין־דָּ֨ם ׀ לְדָ֜ם בֵּֽין־דִּ֣ין לְדִ֗ין וּבֵ֥ין נֶ֙גַע֙ לָנֶ֔גַע דִּבְרֵ֥י רִיבֹ֖ת בִּשְׁעָרֶ֑יךָ וְקַמְתָּ֣ וְעָלִ֔יתָ אֶ֨ל־הַמָּק֔וֹם אֲשֶׁ֥ר יִבְחַ֛ר יְהֹוָ֥ה אֱלֹהֶ֖יךָ בּֽוֹ׃ וְעָשִׂ֗יתָ עַל־פִּ֤י הַדָּבָר֙ אֲשֶׁ֣ר יַגִּ֣ידֽוּ לְךָ֔ מִן־הַמָּק֣וֹם הַה֔וּא אֲשֶׁ֖ר יִבְחַ֣ר יְהֹוָ֑ה וְשָׁמַרְתָּ֣ לַעֲשׂ֔וֹת כְּכֹ֖ל אֲשֶׁ֥ר יוֹרֽוּךָ׃ עַל־פִּ֨י הַתּוֹרָ֜ה אֲשֶׁ֣ר יוֹר֗וּךָ וְעַל־הַמִּשְׁפָּ֛ט אֲשֶׁר־יֹאמְר֥וּ לְךָ֖ תַּעֲשֶׂ֑ה לֹ֣א תָס֗וּר מִן־הַדָּבָ֛ר אֲשֶׁר־יַגִּ֥ידֽוּ לְךָ֖ יָמִ֥ין וּשְׂמֹֽאל׃",
    english := "If a case is too baffling for you to decide, be it a controversy over homicide, civil law, or assault -- matters of dispute in your courts -- you shall promptly repair to the place that the ETERNAL your God will have chosen, you shall carry out the verdict that is announced to you from that place that GOD chose, observing scrupulously all their instructions to you. You shall act in accordance with the instructions given you and the ruling handed down to you; you must not deviate from the verdict that they announce to you either to the right or to the left." },
  { id := "deut_18_21_22", corpus := .writtenTorah, ref := "Deuteronomy 18:21-22",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_18:21-22", bookPages := "pp. 26-29",
    topic := "Falsifiability criterion for a true prophet",
    hebrew := "וְכִ֥י תֹאמַ֖ר בִּלְבָבֶ֑ךָ אֵיכָה֙ נֵדַ֣ע אֶת־הַדָּבָ֔ר אֲשֶׁ֥ר לֹא־דִבְּר֖וֹ יְהֹוָֽה׃ אֲשֶׁר֩ יְדַבֵּ֨ר הַנָּבִ֜יא בְּשֵׁ֣ם יְהֹוָ֗ה וְלֹֽא־יִהְיֶ֤ה הַדָּבָר֙ וְלֹ֣א יָבֹ֔א ה֣וּא הַדָּבָ֔ר אֲשֶׁ֥ר לֹא־דִבְּר֖וֹ יְהֹוָ֑ה בְּזָדוֹן֙ דִּבְּר֣וֹ הַנָּבִ֔יא לֹ֥א תָג֖וּר מִמֶּֽנּוּ׃ {ס}",
    english := "And should you ask yourselves, \"How can we know that the oracle was not spoken by GOD?\" -- if the prophet speaks in GOD's name and the oracle does not come true, that oracle was not spoken by GOD; the prophet has uttered it presumptuously: do not stand in dread of them." },
  { id := "deut_30_12_19", corpus := .writtenTorah, ref := "Deuteronomy 30:12-19",
    sefariaUrl := "https://www.sefaria.org/Deuteronomy_30:12-19", bookPages := "pp. 32, 92, 194",
    topic := "'It is not in heaven' and human free will ('Choose life')",
    hebrew := "לֹ֥א בַשָּׁמַ֖יִם הִ֑וא לֵאמֹ֗ר מִ֣י יַעֲלֶה־לָּ֤נוּ הַשָּׁמַ֙יְמָה֙ וְיִקָּחֶ֣הָ לָּ֔נוּ וְיַשְׁמִעֵ֥נוּ אֹתָ֖הּ וְנַעֲשֶֽׂנָּה׃ כִּֽי־קָר֥וֹב אֵלֶ֛יךָ הַדָּבָ֖ר מְאֹ֑ד בְּפִ֥יךָ וּבִֽלְבָבְךָ֖ לַעֲשֹׂתֽוֹ׃ {ס} הַעִדֹ֨תִי בָכֶ֣ם הַיּוֹם֮ אֶת־הַשָּׁמַ֣יִם וְאֶת־הָאָ֒רֶץ֒ הַחַיִּ֤ים וְהַמָּ֙וֶת֙ נָתַ֣תִּי לְפָנֶ֔יךָ הַבְּרָכָ֖ה וְהַקְּלָלָ֑ה וּבָֽחַרְתָּ֙ בַּחַיִּ֔ים לְמַ֥עַן תִּֽחְיֶ֖ה אַתָּ֥ה וְזַרְעֶֽךָ׃",
    english := "It is not in the heavens, that you should say, \"Who among us can go up to the heavens and get it for us and impart it to us, that we may observe it?\" No, the thing is very close to you, in your mouth and in your heart, to observe it. I call heaven and earth to witness against you this day: I have put before you life and death, blessing and curse. Choose life -- if you and your offspring would live --" },
  { id := "isa_45_18", corpus := .writtenTorah, ref := "Isaiah 45:18",
    sefariaUrl := "https://www.sefaria.org/Isaiah_45:18", bookPages := "pp. 12-15, 76",
    topic := "Purposeful creation: God formed the earth to be inhabited",
    hebrew := "כִּ֣י כֹ֣ה אָֽמַר־יְ֠הֹוָ֠ה בּוֹרֵ֨א הַשָּׁמַ֜יִם ה֣וּא הָאֱלֹהִ֗ים יֹצֵ֨ר הָאָ֤רֶץ וְעֹשָׂהּ֙ ה֣וּא כֽוֹנְנָ֔הּ לֹא־תֹ֥הוּ בְרָאָ֖הּ לָשֶׁ֣בֶת יְצָרָ֑הּ אֲנִ֥י יְהֹוָ֖ה וְאֵ֥ין עֽוֹד׃",
    english := "For thus said GOD, The Creator of heaven who alone is God, Who formed the earth and made it, Who alone established it -- Who did not create it a waste, But formed it for habitation: I am GOD, and there is none else." },
  { id := "eccl_5_9", corpus := .writtenTorah, ref := "Ecclesiastes 5:9",
    sefariaUrl := "https://www.sefaria.org/Ecclesiastes_5:9", bookPages := "pp. 76-78, 86",
    topic := "Hedonic treadmill: lover of silver is never satisfied with silver",
    hebrew := "אֹהֵ֥ב כֶּ֙סֶף֙ לֹא־יִשְׂבַּ֣ע כֶּ֔סֶף וּמִֽי־אֹהֵ֥ב בֶּהָמ֖וֹן לֹ֣א תְבוּאָ֑ה גַּם־זֶ֖ה הָֽבֶל׃",
    english := "A lover of money is never satisfied with money, nor a lover of wealth, with income. That too is futile." },
  { id := "eccl_8_11", corpus := .writtenTorah, ref := "Ecclesiastes 8:11",
    sefariaUrl := "https://www.sefaria.org/Ecclesiastes_8:11", bookPages := "pp. 92, 148",
    topic := "Delayed consequence preserves moral free will",
    hebrew := "אֲשֶׁר֙ אֵין־נַעֲשָׂ֣ה פִתְגָ֔ם מַעֲשֵׂ֥ה הָרָעָ֖ה מְהֵרָ֑ה עַל־כֵּ֡ן מָלֵ֞א לֵ֧ב בְּֽנֵי־הָאָדָ֛ם בָּהֶ֖ם לַעֲשׂ֥וֹת רָֽע׃",
    english := "the fact that the sentence imposed for evil deeds is not executed swiftly, which is why people are emboldened to do evil --" },
  { id := "avot_1_1", corpus := .mishnah, ref := "Pirkei Avot 1:1",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_1:1", bookPages := "pp. 31-33, 200",
    topic := "Unbroken chain of Oral Torah transmission from Sinai",
    hebrew := "משֶׁה קִבֵּל תּוֹרָה מִסִּינַי, וּמְסָרָהּ לִיהוֹשֻׁעַ, וִיהוֹשֻׁעַ לִזְקֵנִים, וּזְקֵנִים לִנְבִיאִים, וּנְבִיאִים מְסָרוּהָ לְאַנְשֵׁי כְנֶסֶת הַגְּדוֹלָה. הֵם אָמְרוּ שְׁלשָׁה דְבָרִים, הֱווּ מְתוּנִים בַּדִּין, וְהַעֲמִידוּ תַלְמִידִים הַרְבֵּה, וַעֲשׂוּ סְיָג לַתּוֹרָה:",
    english := "Moses received the Torah at Sinai and transmitted it to Joshua, Joshua to the elders, and the elders to the prophets, and the prophets to the Men of the Great Assembly. They said three things: Be patient in [the administration of] justice, raise many disciples and make a fence round the Torah." },
  { id := "avot_1_6", corpus := .mishnah, ref := "Pirkei Avot 1:6",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_1:6", bookPages := "pp. 5-6, 175",
    topic := "Acquire a teacher, acquire a study partner, judge favorably",
    hebrew := "יְהוֹשֻׁעַ בֶּן פְּרַחְיָה וְנִתַּאי הָאַרְבֵּלִי קִבְּלוּ מֵהֶם. יְהוֹשֻׁעַ בֶּן פְּרַחְיָה אוֹמֵר, עֲשֵׂה לְךָ רַב, וּקְנֵה לְךָ חָבֵר, וֶהֱוֵי דָן אֶת כָּל הָאָדָם לְכַף זְכוּת:",
    english := "Joshua ben Perahiah and Nittai the Arbelite received [the oral tradition] from them. Joshua ben Perahiah used to say: appoint for thyself a teacher, and acquire for thyself a companion and judge all men with the scale weighted in his favor." },
  { id := "avot_1_14", corpus := .mishnah, ref := "Pirkei Avot 1:14",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_1:14", bookPages := "pp. 88, 128",
    topic := "Personal responsibility, solidarity, and urgency ('If not now, when?')",
    hebrew := "הוּא הָיָה אוֹמֵר, אִם אֵין אֲנִי לִי, מִי לִי. וּכְשֶׁאֲנִי לְעַצְמִי, מָה אֲנִי. וְאִם לֹא עַכְשָׁיו, אֵימָתָי:",
    english := "He [also] used to say: If I am not for myself, who is for me? But if I am for my own self [only], what am I? And if not now, when?" },
  { id := "avot_2_1", corpus := .mishnah, ref := "Pirkei Avot 2:1",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_2:1", bookPages := "pp. 106, 122",
    topic := "Weighing loss of a mitzvah against its reward; every mitzvah matters",
    hebrew := "רַבִּי אוֹמֵר, אֵיזוֹהִי דֶרֶךְ יְשָׁרָה שֶׁיָּבֹר לוֹ הָאָדָם, כֹּל שֶׁהִיא תִפְאֶרֶת לְעוֹשֶׂיהָ וְתִפְאֶרֶת לוֹ מִן הָאָדָם. וֶהֱוֵי זָהִיר בְּמִצְוָה קַלָּה כְבַחֲמוּרָה, שֶׁאֵין אַתָּה יוֹדֵעַ מַתַּן שְׂכָרָן שֶׁל מִצְוֹת. וֶהֱוֵי מְחַשֵּׁב הֶפְסֵד מִצְוָה כְּנֶגֶד שְׂכָרָהּ, וּשְׂכַר עֲבֵרָה כְנֶגֶד הֶפְסֵדָהּ. וְהִסְתַּכֵּל בִּשְׁלשָׁה דְבָרִים וְאִי אַתָּה בָא לִידֵי עֲבֵרָה, דַּע מַה לְּמַעְלָה מִמְּךָ, עַיִן רוֹאָה וְאֹזֶן שׁוֹמַעַת, וְכָל מַעֲשֶׂיךָ בַסֵּפֶר נִכְתָּבִין:",
    english := "Rabbi said: which is the straight path that a man should choose for himself? One which is an honor to the person adopting it, and [on account of which] honor [accrues] to him from others. And be careful with a light commandment as with a grave one, for you did know not the reward for the fulfillment of the commandments. Also, reckon the loss [that may be sustained through the fulfillment] of a commandment against the reward [accruing] thereby, and the gain [that may be obtained through the committing] of a transgression against the loss [entailed] thereby. Apply your mind to three things and you will not come into the clutches of sin: Know what there is above you: an eye that sees, an ear that hears, and all your deeds are written in a book." },
  { id := "avot_2_15", corpus := .mishnah, ref := "Pirkei Avot 2:15",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_2:15", bookPages := "pp. 88, 108",
    topic := "The day is short and the work is great; faithful reward for effort",
    hebrew := "רַבִּי טַרְפוֹן אוֹמֵר, הַיּוֹם קָצָר וְהַמְּלָאכָה מְרֻבָּה, וְהַפּוֹעֲלִים עֲצֵלִים, וְהַשָּׂכָר הַרְבֵּה, וּבַעַל הַבַּיִת דּוֹחֵק:",
    english := "Rabbi Tarfon said: the day is short, and the work is plentiful, and the laborers are indolent, and the reward is great, and the master of the house is insistent." },
  { id := "avot_3_14", corpus := .mishnah, ref := "Pirkei Avot 3:14",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_3:14", bookPages := "pp. 80, 104",
    topic := "Beloved is humanity, created in the Divine image",
    hebrew := "הוּא הָיָה אוֹמֵר, חָבִיב אָדָם שֶׁנִּבְרָא בְצֶלֶם. חִבָּה יְתֵרָה נוֹדַעַת לוֹ שֶׁנִּבְרָא בְצֶלֶם, שֶׁנֶּאֱמַר (בראשית ט) כִּי בְּצֶלֶם אֱלֹהִים עָשָׂה אֶת הָאָדָם. חֲבִיבִין יִשְׂרָאֵל שֶׁנִּקְרְאוּ בָנִים לַמָּקוֹם. חִבָּה יְתֵרָה נוֹדַעַת לָהֶם שֶׁנִּקְרְאוּ בָנִים לַמָּקוֹם, שֶׁנֶּאֱמַר (דברים יד) בָּנִים אַתֶּם לַה' אֱלֹהֵיכֶם. חֲבִיבִין יִשְׂרָאֵל שֶׁנִּתַּן לָהֶם כְּלִי חֶמְדָּה. חִבָּה יְתֵרָה נוֹדַעַת לָהֶם שֶׁנִּתַּן לָהֶם כְּלִי חֶמְדָּה שֶׁבּוֹ נִבְרָא הָעוֹלָם, שֶׁנֶּאֱמַר (משלי ד) כִּי לֶקַח טוֹב נָתַתִּי לָכֶם, תּוֹרָתִי אַל תַּעֲזֹבוּ:",
    english := "He used to say: Beloved is man for he was created in the image [of God]. Especially beloved is he for it was made known to him that he had been created in the image [of God], as it is said: \"for in the image of God He made man\" (Genesis 9:6). Beloved are Israel in that they were called children to the All-Present. Especially beloved are they for it was made known to them that they are called children of the All-Present, as it is said: \"you are children to the Lord your God\" (Deuteronomy 14:1). Beloved are Israel in that a precious vessel was given to them. Especially beloved are they for it was made known to them that the desirable instrument, with which the world had been created, was given to them, as it is said: \"for I give you good instruction; forsake not my teaching\" (Proverbs 4:2)." },
  { id := "avot_3_15", corpus := .mishnah, ref := "Pirkei Avot 3:15",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_3:15", bookPages := "pp. 92, 194",
    topic := "Divine foreknowledge and human free will ('Everything is foreseen, yet freedom is granted')",
    hebrew := "הַכֹּל צָפוּי, וְהָרְשׁוּת נְתוּנָה, וּבְטוֹב הָעוֹלָם נִדּוֹן. וְהַכֹּל לְפִי רֹב הַמַּעֲשֶׂה:",
    english := "Everything is foreseen yet freedom of choice is granted, And the world is judged with goodness; And everything is in accordance with the preponderance of works." },
  { id := "avot_4_1", corpus := .mishnah, ref := "Pirkei Avot 4:1",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_4:1", bookPages := "pp. 78, 86, 100",
    topic := "True wisdom, strength, wealth (contentment), and honor",
    hebrew := "בֶּן זוֹמָא אוֹמֵר, אֵיזֶהוּ חָכָם, הַלּוֹמֵד מִכָּל אָדָם, שֶׁנֶּאֱמַר (תהלים קיט) מִכָּל מְלַמְּדַי הִשְׂכַּלְתִּי כִּי עֵדְוֹתֶיךָ שִׂיחָה לִּי. אֵיזֶהוּ גִבּוֹר, הַכּוֹבֵשׁ אֶת יִצְרוֹ, שֶׁנֶּאֱמַר (משלי טז) טוֹב אֶרֶךְ אַפַּיִם מִגִּבּוֹר וּמשֵׁל בְּרוּחוֹ מִלֹּכֵד עִיר. אֵיזֶהוּ עָשִׁיר, הַשָּׂמֵחַ בְּחֶלְקוֹ, שֶׁנֶּאֱמַר (תהלים קכח) יְגִיעַ כַּפֶּיךָ כִּי תֹאכֵל אַשְׁרֶיךָ וְטוֹב לָךְ. אַשְׁרֶיךָ, בָּעוֹלָם הַזֶּה. וְטוֹב לָךְ, לָעוֹלָם הַבָּא. אֵיזֶהוּ מְכֻבָּד, הַמְכַבֵּד אֶת הַבְּרִיּוֹת, שֶׁנֶּאֱמַר (שמואל א ב) כִּי מְכַבְּדַי אֲכַבֵּד וּבֹזַי יֵקָלּוּ:",
    english := "Ben Zoma said: Who is wise? He who learns from every man, as it is said: \"From all who taught me have I gained understanding\" (Psalms 119:99). Who is mighty? He who subdues his [evil] inclination, as it is said: \"He that is slow to anger is better than the mighty; and he that rules his spirit than he that takes a city\" (Proverbs 16:32). Who is rich? He who rejoices in his lot, as it is said: \"You shall enjoy the fruit of your labors, you shall be happy and you shall prosper\" (Psalms 128:2) \"You shall be happy\" in this world, \"and you shall prosper\" in the world to come. Who is he that is honored? He who honors his fellow human beings as it is said: \"For I honor those that honor Me, but those who spurn Me shall be dishonored\" (I Samuel 2:30)." },
  { id := "avot_4_16", corpus := .mishnah, ref := "Pirkei Avot 4:16",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_4:16", bookPages := "pp. 84, 106, 146",
    topic := "This world as corridor (prozdor) to the World-to-Come (traklin)",
    hebrew := "רַבִּי יַעֲקֹב אוֹמֵר, הָעוֹלָם הַזֶּה דּוֹמֶה לִפְרוֹזְדוֹר בִּפְנֵי הָעוֹלָם הַבָּא. הַתְקֵן עַצְמְךָ בַפְּרוֹזְדוֹר, כְּדֵי שֶׁתִּכָּנֵס לַטְּרַקְלִין:",
    english := "Rabbi Jacob said: this world is like a vestibule before the world to come; prepare yourself in the vestibule, so that you may enter the banqueting-hall." },
  { id := "avot_5_23", corpus := .mishnah, ref := "Pirkei Avot 5:23",
    sefariaUrl := "https://www.sefaria.org/Pirkei_Avot_5:23", bookPages := "pp. 90, 108, 146",
    topic := "Reward is proportionate to effort (Lefum Tza'ara Agra)",
    hebrew := "בֶּן הֵא הֵא אוֹמֵר, לְפוּם צַעֲרָא אַגְרָא:",
    english := "Ben He He said: According to the labor is the reward." },
  { id := "berakhot_5a", corpus := .babylonianTalmud, ref := "Berakhot 5a:3",
    sefariaUrl := "https://www.sefaria.org/Berakhot_5a:3", bookPages := "pp. 31-32",
    topic := "Written Torah, Mishnah, and Gemara all rooted in Sinai revelation",
    hebrew := "וְאָמַר רַבִּי לֵוִי בַּר חָמָא, אָמַר רַבִּי שִׁמְעוֹן בֶּן לָקִישׁ, מַאי דִּכְתִיב ״וְאֶתְּנָה לְךָ אֶת לֻחֹת הָאֶבֶן וְהַתּוֹרָה וְהַמִּצְוָה אֲשֶׁר כָּתַבְתִּי לְהוֹרֹתָם״. ״לֻחֹת״ -- אֵלּוּ עֲשֶׂרֶת הַדִּבְּרוֹת, ״תּוֹרָה״ -- זֶה מִקְרָא, ״וְהַמִּצְוָה״ -- זוֹ מִשְׁנָה, ״אֲשֶׁר כָּתַבְתִּי״ -- אֵלּוּ נְבִיאִים וּכְתוּבִים, ״לְהוֹרוֹתָם״ -- זֶה תַּלְמוּד, מְלַמֵּד שֶׁכּוּלָּם נִתְּנוּ לְמֹשֶׁה מִסִּינַי.",
    english := "And Rabbi Levi bar Ḥama said that Rabbi Shimon ben Lakish said: God said to Moses, \"Ascend to Me on the mountain and be there, and I will give you the stone tablets and the Torah and the mitzva that I have written that you may teach them\" (Exodus 24:12), meaning that God revealed to Moses not only the Written Torah, but all of Torah, as it would be transmitted through the generations. The \"tablets\" are the ten commandments that were written on the tablets of the Covenant, the \"Torah\" is the five books of Moses. The \"mitzva\" is the Mishna, which includes explanations for the mitzvot and how they are to be performed. \"That I have written\" refers to the Prophets and Writings, written with divine inspiration. \"That you may teach them\" refers to the Talmud, which explains the Mishna. These explanations are the foundation for the rulings of practical halakha. This verse teaches that all aspects of Torah were given to Moses from Sinai." },
  { id := "berakhot_7a", corpus := .babylonianTalmud, ref := "Berakhot 7a:25",
    sefariaUrl := "https://www.sefaria.org/Berakhot_7a:25", bookPages := "pp. 144-149",
    topic := "Moses' theodicy inquiry: why the righteous suffer and the wicked prosper",
    hebrew := "בִּקֵּשׁ לְהוֹדִיעוֹ דְּרָכָיו שֶׁל הַקָּדוֹשׁ בָּרוּךְ הוּא, וְנָתַן לוֹ, שֶׁנֶּאֱמַר: ״הוֹדִיעֵנִי נָא אֶת דְּרָכֶיךָ״, אָמַר לְפָנָיו: רִבּוֹנוֹ שֶׁל עוֹלָם! מִפְּנֵי מָה יֵשׁ צַדִּיק וְטוֹב לוֹ, וְיֵשׁ צַדִּיק וְרַע לוֹ, יֵשׁ רָשָׁע וְטוֹב לוֹ, וְיֵשׁ רָשָׁע וְרַע לוֹ? אָמַר לוֹ: מֹשֶׁה, צַדִּיק וְטוֹב לוֹ -- צַדִּיק בֶּן צַדִּיק. צַדִּיק וְרַע לוֹ -- צַדִּיק בֶּן רָשָׁע. רָשָׁע וְטוֹב לוֹ -- רָשָׁע בֶּן צַדִּיק. רָשָׁע וְרַע לוֹ -- רָשָׁע בֶּן רָשָׁע.",
    english := "Lastly, Moses requested that the ways in which God conducts the world be revealed to him, and He granted it to him, as it is stated: \"Show me Your ways and I will know You\" (Exodus 33:13). Moses said before God: Master of the Universe. Why is it that the righteous prosper, the righteous suffer, the wicked prosper, the wicked suffer? God said to him: Moses, the righteous person who prospers is a righteous person, the son of a righteous person, who is rewarded for the actions of his ancestors. The righteous person who suffers is a righteous person, the son of a wicked person, who is punished for the transgressions of his ancestors. The wicked person who prospers is a wicked person, the son of a righteous person, who is rewarded for the actions of his ancestors. The wicked person who suffers is a wicked person, the son of a wicked person, who is punished for the transgressions of his ancestors." },
  { id := "berakhot_32b", corpus := .babylonianTalmud, ref := "Berakhot 32b:16",
    sefariaUrl := "https://www.sefaria.org/Berakhot_32b:16", bookPages := "p. 37",
    topic := "Cosmic hierarchy of stars (~10^18) created for Israel's sake",
    hebrew := "אָמַר לָהּ הַקָּדוֹשׁ בָּרוּךְ הוּא: בִּתִּי, שְׁנֵים עָשָׂר מַזָּלוֹת בָּרָאתִי בָּרָקִיעַ, וְעַל כׇּל מַזָּל וּמַזָּל בָּרָאתִי לוֹ שְׁלֹשִׁים חַיִל, וְעַל כׇּל חַיִל וְחַיִל בָּרָאתִי לוֹ שְׁלֹשִׁים לִגְיוֹן, וְעַל כׇּל לִגְיוֹן וְלִגְיוֹן בָּרָאתִי לוֹ שְׁלֹשִׁים רַהֲטוֹן, וְעַל כׇּל רַהֲטוֹן וְרַהֲטוֹן בָּרָאתִי לוֹ שְׁלֹשִׁים קְרָטוֹן, וְעַל כׇּל קְרָטוֹן וּקְרָטוֹן בָּרָאתִי לוֹ שְׁלֹשִׁים גַּסְטְרָא, וְעַל כׇּל גַּסְטְרָא וְגַסְטְרָא תָּלִיתִי בּוֹ שְׁלֹשׁ מֵאוֹת וְשִׁשִּׁים וַחֲמִשָּׁה אַלְפֵי רִבּוֹא כּוֹכָבִים כְּנֶגֶד יְמוֹת הַחַמָּה. וְכוּלָּן לֹא בָּרָאתִי אֶלָּא בִּשְׁבִילֵךְ, וְאַתְּ אָמַרְתְּ ״עֲזַבְתַּנִי״ וּ״שְׁכַחְתַּנִי״?!",
    english := "The Holy One, Blessed be He, said to Israel: My daughter, I created twelve constellations in the firmament, and for each and every constellation I have created thirty armies, and for each and every army I have created thirty legions [ligyon], and for each and every legion I have created thirty infantry division leaders [rahaton], and for each and every infantry division leader I have created thirty military camp leaders [karton], and for each and every military camp leader I have created thirty leaders of forts [gastera], and on each and every leader of a fort I have hung three hundred and sixty-five thousand stars corresponding to the days of the solar year. And all of them I have created only for your sake; and you said the Lord has forsaken me and the Lord has forgotten me?" },
  { id := "berakhot_57b", corpus := .babylonianTalmud, ref := "Berakhot 57b:13",
    sefariaUrl := "https://www.sefaria.org/Berakhot_57b:13", bookPages := "pp. 131-133",
    topic := "Shabbat as one-sixtieth of the World-to-Come",
    hebrew := "חֲמִשָּׁה וְשִׁשָּׁה וַעֲשָׂרָה סִימָן: חֲמִשָּׁה אֶחָד מִשִּׁשִּׁים, אֵלּוּ הֵן: אֵשׁ, דְּבַשׁ, וְשַׁבָּת, וְשֵׁינָה, וַחֲלוֹם. אֵשׁ -- אֶחָד מִשִּׁשִּׁים לְגֵיהִנָּם. דְּבַשׁ -- אֶחָד מִשִּׁשִּׁים לַמָּן. שַׁבָּת -- אֶחָד מִשִּׁשִּׁים לָעוֹלָם הַבָּא. שֵׁינָה -- אֶחָד מִשִּׁשִּׁים לַמִּיתָה. חֲלוֹם -- אֶחָד מִשִּׁשִּׁים לַנְּבוּאָה.",
    english := "The numbers five, six, and ten are mnemonics for the categories to follow. The Gemara says: There are five matters in our world which are one-sixtieth of their most extreme manifestations. They are: Fire, honey, Shabbat, sleep, and a dream. The Gemara elaborates: Our fire is one-sixtieth of the fire of Gehenna; honey is one-sixtieth of manna; Shabbat is one-sixtieth of the World-to-Come; sleep is one-sixtieth of death; and a dream is one-sixtieth of prophecy." },
  { id := "berakhot_60b", corpus := .babylonianTalmud, ref := "Berakhot 60b:12",
    sefariaUrl := "https://www.sefaria.org/Berakhot_60b:12", bookPages := "pp. 148-150",
    topic := "All that the Merciful One does is for the good (Kol De'avid Rachmana Letav Avid)",
    hebrew := "אָמַר רַב הוּנָא אָמַר רַב מִשּׁוּם רַבִּי מֵאִיר, וְכֵן תָּנָא מִשְּׁמֵיהּ דְּרַבִּי עֲקִיבָא: לְעוֹלָם יְהֵא אָדָם רָגִיל לוֹמַר: ״כׇּל דְּעָבֵיד רַחֲמָנָא לְטָב עָבֵיד״.",
    english := "Rav Huna said that Rav said that Rabbi Meir said; and so it was taught in a baraita in the name of Rabbi Akiva: One must always accustom oneself to say: Everything that God does, He does for the best." },
  { id := "shabbat_31a", corpus := .babylonianTalmud, ref := "Shabbat 31a:6",
    sefariaUrl := "https://www.sefaria.org/Shabbat_31a:6", bookPages := "pp. 18, 128",
    topic := "Hillel's Golden Rule on one foot; the rest is commentary — go and study",
    hebrew := "שׁוּב מַעֲשֶׂה בְּגוֹי אֶחָד שֶׁבָּא לִפְנֵי שַׁמַּאי. אָמַר לוֹ: גַּיְּירֵנִי עַל מְנָת שֶׁתְּלַמְּדֵנִי כׇּל הַתּוֹרָה כּוּלָּהּ כְּשֶׁאֲנִי עוֹמֵד עַל רֶגֶל אַחַת! דְּחָפוֹ בְּאַמַּת הַבִּנְיָן שֶׁבְּיָדוֹ. בָּא לִפְנֵי הִלֵּל, גַּיְירֵיהּ. אָמַר לוֹ: דַּעֲלָךְ סְנֵי לְחַבְרָךְ לָא תַּעֲבֵיד -- זוֹ הִיא כׇּל הַתּוֹרָה כּוּלָּהּ, וְאִידַּךְ פֵּירוּשָׁהּ הוּא, זִיל גְּמוֹר.",
    english := "There was another incident involving one gentile who came before Shammai and said to Shammai: Convert me on condition that you teach me the entire Torah while I am standing on one foot. Shammai pushed him away with the builder's cubit in his hand. This was a common measuring stick and Shammai was a builder by trade. The same gentile came before Hillel. He converted him and said to him: That which is hateful to you do not do to another; that is the entire Torah, and the rest is its interpretation. Go study." },
  { id := "pesachim_50b", corpus := .babylonianTalmud, ref := "Pesachim 50b:5",
    sefariaUrl := "https://www.sefaria.org/Pesachim_50b:5", bookPages := "pp. 122, 165",
    topic := "From acting not purely for its own sake (Shelo Lishmah) one comes to Lishmah",
    hebrew := "רָבָא רָמֵי: כְּתִיב ״כִּי גָדֹל עַד שָׁמַיִם חַסְדֶּךָ״, וּכְתִיב ״כִּי גָדֹל מֵעַל שָׁמַיִם חַסְדֶּךָ״. הָא כֵּיצַד? כָּאן בְּעוֹשִׂין לִשְׁמָהּ, וְכָאן בְּעוֹשִׂין שֶׁלֹּא לִשְׁמָהּ. וְכִדְרַב יְהוּדָה. דְּאָמַר רַב יְהוּדָה אָמַר רַב: לְעוֹלָם יַעֲסוֹק אָדָם בְּתוֹרָה וּמִצְוֹת אַף עַל פִּי שֶׁלֹּא לִשְׁמָהּ, שֶׁמִּתּוֹךְ שֶׁלֹּא לִשְׁמָהּ בָּא לִשְׁמָהּ.",
    english := "On the topic of reward for a mitzva fulfilled without intent, Rava raised a contradiction: It is written: \"For Your mercy is great unto the heavens, and Your truth reaches the skies\" (Psalms 57:11); and it is written elsewhere: \"For Your mercy is great above the heavens, and Your truth reaches the skies\" (Psalms 108:5). How so? How can these verses be reconciled? The Gemara explains: Here, where the verse says that God's mercy is above the heavens, it is referring to a case where one performs a mitzva for its own sake; and here, where the verse says that God's mercy reaches the heavens, it is referring to a case where one performs a mitzva not for its own sake. Even a mitzva performed with ulterior motives garners reward, as Rav Yehuda said that Rav said: A person should always engage in Torah study and performance of mitzvot, even if he does so not for their own sake, as through the performance of mitzvot not for their own sake, one gains understanding and comes to perform them for their own sake." },
  { id := "rosh_hashanah_25a", corpus := .babylonianTalmud, ref := "Rosh Hashanah 25a:10",
    sefariaUrl := "https://www.sefaria.org/Rosh_Hashanah_25a:10", bookPages := "pp. 35-36",
    topic := "Rabban Gamliel's lunar synodic calculation: 29.5 days, 2/3 hour, 73 chalakim",
    hebrew := "תָּנוּ רַבָּנַן: פַּעַם אַחַת נִתְקַשְּׁרוּ שָׁמַיִם בְּעָבִים, וְנִרְאֵית דְּמוּת לְבָנָה בְּעֶשְׂרִים וְתִשְׁעָה לַחֹדֶשׁ. כִּסְבוּרִים הָעָם לוֹמַר רֹאשׁ חֹדֶשׁ, וּבִקְּשׁוּ בֵּית דִּין לְקַדְּשׁוֹ. אָמַר לָהֶם רַבָּן גַּמְלִיאֵל: כָּךְ מְקוּבְּלַנִי מִבֵּית אֲבִי אַבָּא -- אֵין חִדּוּשָׁהּ שֶׁל לְבָנָה פְּחוּתָה מֵעֶשְׂרִים וְתִשְׁעָה יוֹם וּמֶחֱצָה וּשְׁנֵי שְׁלִישֵׁי שָׁעָה וְשִׁבְעִים וּשְׁלֹשָׁה חֲלָקִים.",
    english := "The Sages taught in a baraita: Once the sky was covered with clouds, and the form of the moon was visible on the twenty-ninth of the month. The people thought to say that the day was the New Moon, and the court sought to sanctify it. However, Rabban Gamliel said to them: This is the tradition that I received from the house of my father's father: The monthly cycle of the renewal of the moon takes no less than twenty-nine and a half days, plus two-thirds of an hour, plus seventy-three of the 1,080 subsections of an hour." },
  { id := "yoma_85b", corpus := .babylonianTalmud, ref := "Yoma 85b:3",
    sefariaUrl := "https://www.sefaria.org/Yoma_85b:3", bookPages := "pp. 132-133",
    topic := "Pikuach Nefesh: desecrate one Shabbat so he may observe many Shabbatot",
    hebrew := "רַבִּי שִׁמְעוֹן בֶּן מְנַסְיָא אוֹמֵר: ״וְשָׁמְרוּ בְנֵי יִשְׂרָאֵל אֶת הַשַּׁבָּת״, אָמְרָה תּוֹרָה: חַלֵּל עָלָיו שַׁבָּת אַחַת כְּדֵי שֶׁיִּשְׁמוֹר שַׁבָּתוֹת הַרְבֵּה. אָמַר רַב יְהוּדָה אָמַר שְׁמוּאֵל: אִי הֲוַאי הָתָם, הֲוָה אָמֵינָא דִּידִי עֲדִיפָא מִדִּידְהוּ: ״וְחַי בָּהֶם״ -- וְלֹא שֶׁיָּמוּת בָּהֶם.",
    english := "Rabbi Shimon ben Menasya said: It is stated: \"And the children of Israel shall keep Shabbat, to observe Shabbat\" (Exodus 31:16). The Torah said: Desecrate one Shabbat on his behalf so he will observe many Shabbatot. Rav Yehuda said that Shmuel said: If I would have been there among those Sages who debated this question, I would have said that my proof is preferable to theirs, as it states: \"You shall keep My statutes and My ordinances, which a person shall do and live by them\" (Leviticus 18:5), and not that he should die by them. In all circumstances, one must take care not to die as a result of fulfilling the mitzvot." },
  { id := "yoma_86b", corpus := .babylonianTalmud, ref := "Yoma 86b:3",
    sefariaUrl := "https://www.sefaria.org/Yoma_86b:3", bookPages := "pp. 152-154",
    topic := "Great is repentance (Teshuvah): intentional sins become unwitting or merits",
    hebrew := "אָמַר רֵישׁ לָקִישׁ: גְּדוֹלָה תְּשׁוּבָה שֶׁזְּדוֹנוֹת נַעֲשׂוֹת לוֹ כִּשְׁגָגוֹת, שֶׁנֶּאֱמַר: ״שׁוּבָה יִשְׂרָאֵל עַד ה׳ אֱלֹהֶיךָ כִּי כָשַׁלְתָּ בַּעֲוֹנֶךָ״, הָא ״עָוֹן״ -- מֵזִיד הוּא, וְקָא קָרֵי לֵיהּ מִכְשׁוֹל. אִינִי?! וְהָאָמַר רֵישׁ לָקִישׁ: גְּדוֹלָה תְּשׁוּבָה שֶׁזְּדוֹנוֹת נַעֲשׂוֹת לוֹ כִּזְכִיּוֹת, שֶׁנֶּאֱמַר: ״וּבְשׁוּב רָשָׁע מֵרִשְׁעָתוֹ וְעָשָׂה מִשְׁפָּט וּצְדָקָה עֲלֵיהֶם (חָיֹה) יִחְיֶה״! לָא קַשְׁיָא: כָּאן מֵאַהֲבָה, כָּאן מִיִּרְאָה.",
    english := "Reish Lakish said: Great is repentance, as the penitent's intentional sins are counted for him as unwitting transgressions, as it is stated: \"Return, Israel, to the Lord your God, for you have stumbled in your iniquity\" (Hosea 14:2). The Gemara analyzes this: Doesn't \"iniquity\" mean an intentional sin? Yet the prophet calls it stumbling, implying that one who repents is considered as though he only stumbled accidentally in his transgression. The Gemara asks: Is that so? Didn't Reish Lakish himself say: Great is repentance, as one's intentional sins are counted for him as merits, as it is stated: \"And when the wicked turns from his wickedness, and does that which is lawful and right, he shall live thereby\" (Ezekiel 33:19), and all his deeds, even his transgressions, will become praiseworthy? The Gemara reconciles: This is not difficult: Here, when one repents out of love, his sins become like merits; there, when one repents out of fear, his sins are counted as unwitting transgressions." },
  { id := "ketubot_15a", corpus := .babylonianTalmud, ref := "Ketubot 15a:9",
    sefariaUrl := "https://www.sefaria.org/Ketubot_15a:9", bookPages := "pp. 7-9",
    topic := "Halakhic probability: fixed uncertainty (Kavua) is treated as 50/50",
    hebrew := "גּוּפָא, אָמַר רַבִּי זֵירָא: כׇּל קָבוּעַ -- כְּמֶחֱצָה עַל מֶחֱצָה דָּמֵי, בֵּין לְקוּלָּא בֵּין לְחוּמְרָא.",
    english := "§ In terms of the matter itself, Rabbi Zeira said: The legal status of uncertainty with regard to any item fixed in its place is that of an uncertainty that is equally balanced, both when it leads to leniency, e.g., in a case where, were one to follow the majority, the ruling would be stringent, and when it leads to stringency, e.g., in a case where, were one to follow the majority, the ruling would be lenient." },
  { id := "ketubot_105b", corpus := .babylonianTalmud, ref := "Ketubot 105b:5",
    sefariaUrl := "https://www.sefaria.org/Ketubot_105b:5", bookPages := "pp. 4-6",
    topic := "Psychology of bias: a bribe (Shochad) makes judge 'one' with the giver",
    hebrew := "אָמַר רָבָא: מַאי טַעְמָא דְּשׁוּחְדָּא? כֵּיוָן דְּקַבֵּיל לֵיהּ שׁוּחְדָּא מִינֵּיהּ, אִיקָּרְבָא לֵיהּ דַּעְתֵּיהּ לְגַבֵּיהּ וְהָוֵי כְּגוּפֵיהּ, וְאֵין אָדָם רוֹאֶה חוֹבָה לְעַצְמוֹ. מַאי ״שׁוֹחַד״ -- שֶׁהוּא חַד. אָמַר רַב פָּפָּא: לָא לֵידוּן אִינִישׁ דִּינָא לְמַאן דְּרָחֵים לֵיהּ, וְלָא לְמַאן דְּסָנֵי לֵיהּ. דְּרָחֵים לֵיהּ -- לָא חָזֵי לֵיהּ חוֹבָה, דְּסָנֵי לֵיהּ -- לָא חָזֵי לֵיהּ זְכוּתָא.",
    english := "Rava said: What is the reason for the prohibition against taking a bribe? Once a judge accepts a bribe from one party, his thoughts draw closer to him and he becomes like his own self, and a person does not find fault in himself. The Gemara notes that the term itself alludes to this idea: What is the meaning of shoḥad, bribe? It can be read as: Shehu ḥad, as he is one, i.e., at one mind with the litigant. Rav Pappa said: A person should not judge a case involving one whom he loves, nor involving one whom he hates. He should not judge one whom he loves, as he will not find any fault in him, while with regard to one whom he hates, he will not find any merit in him." },
  { id := "kiddushin_39b", corpus := .babylonianTalmud, ref := "Kiddushin 39b:7",
    sefariaUrl := "https://www.sefaria.org/Kiddushin_39b:7", bookPages := "pp. 146-148",
    topic := "Reward for mitzvot is not paid out in this world (Sekhar Mitzvah Behai Alma Leika)",
    hebrew := "דְּתַנְיָא, רַבִּי יַעֲקֹב אוֹמֵר: אֵין לָךְ כׇּל מִצְוָה וּמִצְוָה שֶׁכְּתוּבָה בַּתּוֹרָה שֶׁמַּתַּן שְׂכָרָהּ בְּצִדָּהּ שֶׁאֵין תְּחִיַּית הַמֵּתִים תְּלוּיָה בָּהּ. בְּכִיבּוּד אָב וָאֵם כְּתִיב: ״לְמַעַן יַאֲרִיכֻן יָמֶיךָ וּלְמַעַן יִיטַב לָךְ״, בְּשִׁילּוּחַ הַקֵּן כְּתִיב: ״לְמַעַן יִיטַב לָךְ וְהַאֲרַכְתָּ יָמִים״.",
    english := "As it is taught in a baraita that Rabbi Ya'akov says: There is not a single mitzva written in the Torah whose reward is stated alongside it, which is not dependent on the resurrection of the dead, i.e., the reward is actually bestowed in the World-to-Come, after the resurrection of the dead. How so? With regard to honoring one's father and mother it is written: \"That your days may be long, and that it may go well with you\" (Deuteronomy 5:16). With regard to the dispatch of the mother bird from the nest it is written: \"That it may be well with you, and that you may prolong your days\" (Deuteronomy 22:7)." },
  { id := "kiddushin_40b", corpus := .babylonianTalmud, ref := "Kiddushin 40b:1",
    sefariaUrl := "https://www.sefaria.org/Kiddushin_40b:1", bookPages := "pp. 106, 155",
    topic := "View oneself and the world as evenly balanced: one mitzvah tips the scale",
    hebrew := "יִרְאֶה אָדָם עַצְמוֹ כְּאִילּוּ חֶצְיוֹ חַיָּיב וְחֶצְיוֹ זַכַּאי. עָשָׂה מִצְוָה אַחַת - אַשְׁרָיו, שֶׁהִכְרִיעַ עַצְמוֹ לְכַף זְכוּת, עָבַר עֲבֵירָה אַחַת - אוֹי לוֹ, שֶׁהִכְרִיעַ אֶת עַצְמוֹ לְכַף חוֹבָה, שֶׁנֶּאֱמַר: ״וְחוֹטֶא אֶחָד יְאַבֵּד טוֹבָה הַרְבֵּה״ - בִּשְׁבִיל חֵטְא יְחִידִי שֶׁחָטָא אוֹבֵד מִמֶּנּוּ טוֹבוֹת הַרְבֵּה.",
    english := "a person should view himself as though he were exactly half-liable and half-meritorious. In other words he should act as though the plates of his scale are balanced, so that if he performs one mitzva he is fortunate, as he tilts his balance to the scale of merit. If he transgresses one prohibition, woe to him, as he tilts his balance to the scale of liability, as it is stated: \"But one sin destroys much good\" (Ecclesiastes 9:18), which means that due to one sin that a person transgresses he squanders much good." },
  { id := "bava_kamma_25a", corpus := .babylonianTalmud, ref := "Bava Kamma 25a:2",
    sefariaUrl := "https://www.sefaria.org/Bava_Kamma_25a:2", bookPages := "pp. 32-33",
    topic := "Dayo principle bounding a fortiori (Kal VaChomer) inference",
    hebrew := "אָמְרוּ לוֹ: דַּיּוֹ לַבָּא מִן הַדִּין - לִהְיוֹת כַּנִּדּוֹן. מָה בִּרְשׁוּת הָרַבִּים - חֲצִי נֶזֶק, אַף בִּרְשׁוּת הַנִּיזָּק - חֲצִי נֶזֶק.",
    english := "The Rabbis said to him: Here as well, it is sufficient for the conclusion that emerges from an a fortiori inference to be like its source, and therefore, just as one is liable to pay half the cost of the damage classified as Goring in the public domain, so too, for damage classified as Goring on the property of the injured party he will be liable to pay only half the cost of the damage, as ultimately your inference still depends on the fact that for Goring in the public domain one pays half the cost of the damage." },
  { id := "bava_metzia_59b", corpus := .babylonianTalmud, ref := "Bava Metzia 59b:5",
    sefariaUrl := "https://www.sefaria.org/Bava_Metzia_59b:5", bookPages := "pp. 32-33",
    topic := "Oven of Akhnai: 'It is not in heaven' — Torah authority rests with Sages' majority",
    hebrew := "עָמַד רַבִּי יְהוֹשֻׁעַ עַל רַגְלָיו וְאָמַר: ״לֹא בַשָּׁמַיִם הִיא!״ מַאי ״לֹא בַּשָּׁמַיִם הִיא״? אָמַר רַבִּי יִרְמְיָה: שֶׁכְּבָר נִתְּנָה תּוֹרָה מֵהַר סִינַי, אֵין אָנוּ מַשְׁגִּיחִין בְּבַת קוֹל, שֶׁכְּבָר כָּתַבְתָּ בְּהַר סִינַי בַּתּוֹרָה ״אַחֲרֵי רַבִּים לְהַטֹּת״. אַשְׁכְּחֵיהּ רַבִּי נָתָן לְאֵלִיָּהוּ, אֲמַר לֵיהּ: מַאי עָבֵיד קוּדְשָׁא בְּרִיךְ הוּא בְּהַהִיא שַׁעְתָּא? אֲמַר לֵיהּ: קָא חָיֵיךְ וְאָמַר, ״נִצְּחוּנִי בָּנַי! נִצְּחוּנִי בָּנַי!״",
    english := "Rabbi Yehoshua stood on his feet and said: It is written: \"It is not in heaven\" (Deuteronomy 30:12). The Gemara asks: What is the relevance of the phrase \"It is not in heaven\" in this context? Rabbi Yirmeya says: Since the Torah was already given at Mount Sinai, we do not regard a Divine Voice, as You already wrote at Mount Sinai, in the Torah: \"After a majority to incline\" (Exodus 23:2). Since the majority of Rabbis disagreed with Rabbi Eliezer's opinion, the halakha is not ruled in accordance with his opinion. The Gemara relates: Years after, Rabbi Natan encountered Elijah the prophet and said to him: What did the Holy One, Blessed be He, do at that time, when Rabbi Yehoshua issued his declaration? Elijah said to him: The Holy One, Blessed be He, smiled and said: My children have triumphed over Me; My children have triumphed over Me." },
  { id := "sanhedrin_37a", corpus := .babylonianTalmud, ref := "Sanhedrin 37a:13",
    sefariaUrl := "https://www.sefaria.org/Sanhedrin_37a:13", bookPages := "pp. 18, 80, 157",
    topic := "Saving one life is equivalent to saving an entire world",
    hebrew := "לְפִיכָךְ נִבְרָא אָדָם יְחִידִי, לְלַמֶּדְךָ שֶׁכׇּל הַמְאַבֵּד נֶפֶשׁ אַחַת מִיִּשְׂרָאֵל, מַעֲלֶה עָלָיו הַכָּתוּב כְּאִילּוּ אִיבֵּד עוֹלָם מָלֵא. וְכׇל הַמְקַיֵּים נֶפֶשׁ אַחַת מִיִּשְׂרָאֵל, מַעֲלֶה עָלָיו הַכָּתוּב כְּאִילּוּ קִיֵּים עוֹלָם מָלֵא.",
    english := "The court tells the witnesses: Therefore, Adam the first man was created alone, to teach you that with regard to anyone who destroys one soul from the Jewish people, i.e., kills one Jew, the verse ascribes him blame as if he destroyed an entire world, as Adam was one person, from whom the population of an entire world came forth. And conversely, anyone who sustains one soul from the Jewish people, the verse ascribes him credit as if he sustained an entire world." },
  { id := "sanhedrin_56a", corpus := .babylonianTalmud, ref := "Sanhedrin 56a:24",
    sefariaUrl := "https://www.sefaria.org/Sanhedrin_56a:24", bookPages := "pp. 18, 203-204",
    topic := "Seven Noahide Laws: universal moral code for all humanity",
    hebrew := "תָּנוּ רַבָּנַן: שֶׁבַע מִצְוֹת נִצְטַוּוּ בְּנֵי נֹחַ - דִּינִין, וּבִרְכַּת הַשֵּׁם, עֲבוֹדָה זָרָה, גִּילּוּי עֲרָיוֹת, וּשְׁפִיכוּת דָּמִים, וְגָזֵל, וְאֵבֶר מִן הַחַי.",
    english := "§ Since the halakhot of the descendants of Noah have been mentioned, a full discussion of the Noahide mitzvot is presented. The Sages taught in a baraita: The descendants of Noah, i.e., all of humanity, were commanded to observe seven mitzvot: The mitzva of establishing courts of judgment; and the prohibition against blessing, i.e., cursing, the name of God; and the prohibition of idol worship; and the prohibition against forbidden sexual relations; and the prohibition of bloodshed; and the prohibition of robbery; and the prohibition against eating a limb from a living animal." },
  { id := "sanhedrin_89a", corpus := .babylonianTalmud, ref := "Sanhedrin 89a:7",
    sefariaUrl := "https://www.sefaria.org/Sanhedrin_89a:7", bookPages := "pp. 26-29",
    topic := "Criteria and accountability for false prophecy",
    hebrew := "מַתְנִי׳ נְבִיא הַשֶּׁקֶר הַמִּתְנַבֵּא מַה שֶּׁלֹּא שָׁמַע, וּמַה שֶּׁלֹּא נֶאֱמַר לוֹ - מִיתָתוֹ בִּידֵי אָדָם.",
    english := "MISHNA: The false prophet mentioned in the Torah includes one who prophesies that which he did not hear from God and one who prophesies that which was not said to him, even if it was said to another prophet. In those cases, his execution is at the hand of man, through strangulation imposed by the court." },
  { id := "sanhedrin_105a", corpus := .babylonianTalmud, ref := "Sanhedrin 105a:11",
    sefariaUrl := "https://www.sefaria.org/Sanhedrin_105a:11", bookPages := "pp. 157, 203-204",
    topic := "Righteous of all nations have a share in the World-to-Come",
    hebrew := "רַבִּי יְהוֹשֻׁעַ הִיא, דְּתַנְיָא: רַבִּי אֱלִיעֶזֶר אוֹמֵר, ״יָשׁוּבוּ רְשָׁעִים לִשְׁאוֹלָה כׇּל גּוֹיִם שְׁכֵחֵי אֱלֹהִים״. ״יָשׁוּבוּ רְשָׁעִים לִשְׁאוֹלָה״ - אֵלּוּ פּוֹשְׁעֵי יִשְׂרָאֵל, ״כׇּל גּוֹיִם שְׁכֵחֵי אֱלֹהִים״ - אֵלּוּ פּוֹשְׁעֵי גּוֹיִים, דִּבְרֵי רַבִּי אֱלִיעֶזֶר. אָמַר לוֹ רַבִּי יְהוֹשֻׁעַ: וְכִי נֶאֱמַר ״בְּכׇל גּוֹיִם״? וַהֲלֹא לֹא נֶאֱמַר אֶלָּא ״כׇּל גּוֹיִם שְׁכֵחֵי אֱלֹהִים״! אֶלָּא ״יָשׁוּבוּ רְשָׁעִים לִשְׁאוֹלָה״ - מַאן נִינְהוּ? ״כׇּל גּוֹיִם שְׁכֵחֵי אֱלֹהִים״.",
    english := "It is in accordance with the opinion of Rabbi Yehoshua, as it is taught in a baraita that Rabbi Eliezer says: It is written: \"The wicked shall be turned back to the netherworld, all the nations that forget God\" (Psalms 9:18). \"The wicked shall be turned back to the netherworld\"; these are the sinners of the Jewish people, as only the sinners are sentenced to the netherworld. \"All the gentiles that forget God\"; these are the sinners of the gentiles. From the fact that it is written: \"All the gentiles,\" it is apparent that none of the gentiles have a share in the World-to-Come. This is the statement of Rabbi Eliezer. Rabbi Yehoshua said to him: But is it stated in the verse that the sinners of the Jewish people will be like all of the gentiles? It is stated only: \"All the gentiles that forget God.\" Rather, the wicked shall be turned back to the netherworld, and who are they? They are all the gentiles that forget God. Gentiles who fear God do have a share in the World-to-Come." },
  { id := "makkot_23b", corpus := .babylonianTalmud, ref := "Makkot 23b:18",
    sefariaUrl := "https://www.sefaria.org/Makkot_23b:18", bookPages := "pp. 31, 118, 201",
    topic := "613 mitzvot: 365 prohibitions and 248 positive commandments",
    hebrew := "דָּרַשׁ רַבִּי שִׂמְלַאי: שֵׁשׁ מֵאוֹת וּשְׁלֹשׁ עֶשְׂרֵה מִצְוֹת נֶאֶמְרוּ לוֹ לְמֹשֶׁה, שְׁלֹשׁ מֵאוֹת וְשִׁשִּׁים וְחָמֵשׁ לָאוִין כְּמִנְיַן יְמוֹת הַחַמָּה, וּמָאתַיִם וְאַרְבָּעִים וּשְׁמוֹנָה עֲשֵׂה כְּנֶגֶד אֵיבָרָיו שֶׁל אָדָם. אָמַר רַב הַמְנוּנָא: מַאי קְרָא - ״תּוֹרָה צִוָּה לָנוּ מֹשֶׁה מוֹרָשָׁה״, ״תּוֹרָה״ בְּגִימַטְרִיָּא",
    english := "§ Rabbi Simlai taught: There were 613 mitzvot stated to Moses in the Torah, consisting of 365 prohibitions corresponding to the number of days in the solar year, and 248 positive mitzvot corresponding to the number of a person's limbs. Rav Hamnuna said: What is the verse that alludes to this? It is written: \"Moses commanded to us the Torah, an inheritance of the congregation of Jacob\" (Deuteronomy 33:4). The word Torah, in terms of its numerical value [gimatriyya]," },
  { id := "shevuot_39a", corpus := .babylonianTalmud, ref := "Shevuot 39a:22",
    sefariaUrl := "https://www.sefaria.org/Shevuot_39a:22", bookPages := "pp. 137, 155",
    topic := "Mutual Jewish covenantal responsibility (Kol Yisrael Arevim Zeh Bazeh)",
    hebrew := "וְכׇל עֲבֵירוֹת שֶׁבַּתּוֹרָה - מִכׇּל הָעוֹלָם לָא?! וְהָכְתִיב: ״וְכָשְׁלוּ אִישׁ בְּאָחִיו״ - אִישׁ בַּעֲוֹן אָחִיו; מְלַמֵּד שֶׁכׇּל יִשְׂרָאֵל עֲרֵבִים זֶה בָּזֶה!",
    english := "The Gemara asks: And with regard to all of the other transgressions in the Torah, is punishment not exacted from the entire world? But isn't it written: \"And they shall stumble one upon another\" (Leviticus 26:37)? This verse is homiletically interpreted to mean that they shall stumble spiritually, one due to the iniquity of another, which teaches that the entire Jewish people are considered guarantors for one another. Apparently, any transgression makes the entire world liable to be punished." },
  { id := "chullin_11a", corpus := .babylonianTalmud, ref := "Chullin 11a:2",
    sefariaUrl := "https://www.sefaria.org/Chullin_11a:2", bookPages := "pp. 7-9",
    topic := "Halakhic majority rule (Rov): quantifiable vs. natural majorities",
    hebrew := "מְנַָא הָא מִילְּתָא דַאֲמוּר רַבָּנַן: זִיל בָּתַר רוּבָּא? מְנָלַן?! דִּכְתִיב: ״אַחֲרֵי רַבִּים לְהַטֹּת״. רוּבָּא דְּאִיתָא קַמַּן, כְּגוֹן תֵּשַׁע חֲנוּיוֹת, וְסַנְהֶדְרִין - לָא קָא מִיבַּעְיָא לַן.",
    english := "§ After discussing the role of presumptive status in determining halakha, the Gemara discusses the role of the majority. From where is this matter that the Sages stated: Follow the majority, derived? The Gemara is surprised at the question: From where do we derive it? Obviously, it is derived from a verse, as it is written explicitly: \"After the majority to incline\" (Exodus 23:2). The Gemara explains: With regard to a majority that is quantifiable before us, for example, in the case of a piece of meat that was found on the street before ten shops, nine shops selling kosher meat and one shop selling non-kosher meat, one follows the majority and deems that piece kosher. Or when the Sanhedrin adjudicates a case, one follows a majority of the judges in determining the ruling. In these cases, we do not raise the dilemma." },
  { id := "chullin_59a", corpus := .babylonianTalmud, ref := "Chullin 59a:13",
    sefariaUrl := "https://www.sefaria.org/Chullin_59a:13", bookPages := "pp. 44-45",
    topic := "Rav Chisda's hoof check: uniqueness of the pig among cloven-hoofed non-ruminants",
    hebrew := "וְאָמַר רַב חִסְדָּא: הָיָה מְהַלֵּךְ בַּדֶּרֶךְ וּמָצָא בְּהֵמָה שֶׁפִּיהָ גָּמוּם, בּוֹדֵק בְּפַרְסוֹתֶיהָ: אִם פַּרְסוֹתֶיהָ סְדוּקוֹת - בְּיָדוּעַ שֶׁהִיא טְהוֹרָה, אִם לָאו - בְּיָדוּעַ שֶׁהִיא טְמֵאָה, וּבִלְבַד שֶׁיַּכִּיר חֲזִיר.",
    english := "And Rav Ḥisda says: If one was walking on the road, and he found an animal whose mouth was mutilated, he may inspect its hooves. If its hooves are cloven, it is certainly kosher. If not, it is certainly non-kosher. This applies provided that he recognizes that it is not a pig, which is non-kosher even though it has cloven hooves." },
  { id := "chullin_98a", corpus := .babylonianTalmud, ref := "Chullin 98a:17",
    sefariaUrl := "https://www.sefaria.org/Chullin_98a:17", bookPages := "pp. 118-120",
    topic := "Nullification in sixty (Bitul BeShishim) in kosher mixtures",
    hebrew := "אָמַר רַבִּי חִיָּיא בַּר אַבָּא, אָמַר רַבִּי יְהוֹשֻׁעַ בֶּן לֵוִי מִשּׁוּם בַּר קַפָּרָא: כָּל אִיסּוּרִין שֶׁבַּתּוֹרָה בְּשִׁשִּׁים. אָמַר לְפָנָיו רַבִּי שְׁמוּאֵל בַּר רַב יִצְחָק: רַבִּי, אַתָּה אוֹמֵר כֵּן? הָכִי אָמַר רַב אַסִּי אָמַר רַבִּי יְהוֹשֻׁעַ בֶּן לֵוִי מִשּׁוּם בַּר קַפָּרָא: כָּל אִיסּוּרִין שֶׁבַּתּוֹרָה בְּמֵאָה!",
    english := "§ Rabbi Ḥiyya bar Abba says that Rabbi Yehoshua ben Levi says in the name of bar Kappara: All the forbidden foods in the Torah are nullified when they are mixed with kosher food that is sixty times their volume. Rabbi Shmuel bar Rav Yitzḥak said before Rabbi Ḥiyya bar Abba: My teacher, you say this citing Rabbi Yehoshua ben Levi, who said that bar Kappara said it. But this is what Rav Asi says that Rabbi Yehoshua ben Levi says in the name of bar Kappara: All the forbidden foods in the Torah are nullified when they are mixed with kosher food that is one hundred times their volume." },
  { id := "niddah_51b", corpus := .babylonianTalmud, ref := "Niddah 51b:13",
    sefariaUrl := "https://www.sefaria.org/Niddah_51b:13", bookPages := "p. 46",
    topic := "Mishnah Niddah 6:9: every fish with scales has fins, but not vice versa",
    hebrew := "מַתְנִי' כֹּל שֶׁיֵּשׁ לוֹ קַשְׂקֶשֶׂת -- יֵשׁ לוֹ סְנַפִּיר, וְיֵשׁ שֶׁיֵּשׁ לוֹ סְנַפִּיר וְאֵין לוֹ קַשְׂקֶשֶׂת. כֹּל שֶׁיֵּשׁ לוֹ קַרְנַיִם -- יֵשׁ לוֹ טְלָפַיִם, וְיֵשׁ שֶׁיֵּשׁ לוֹ טְלָפַיִם וְאֵין לוֹ קַרְנַיִם.",
    english := "MISHNA: It is written: \"Whatever has fins and scales in the waters, in the seas, and in the rivers, you may eat them\" (Leviticus 11:9). There is a principle with regard to the signs indicating that fish are kosher: Any fish that has scales has fins; and there are fish that have fins but do not have scales. Similarly, with regard to kosher animals it is written: \"Whatever parts the hoof, and is wholly cloven-footed, and chews the cud, among the beasts, that you may eat\" (Leviticus 11:3). Any animal that has horns has hooves; and there are animals that have hooves but do not have horns." },
  { id := "vayikra_rabbah_29_1", corpus := .midrash, ref := "Vayikra Rabbah 29:1",
    sefariaUrl := "https://www.sefaria.org/Vayikra_Rabbah_29:1", bookPages := "p. 186",
    topic := "Rosh Hashanah marks the creation of humanity (Adam) on Day 6",
    hebrew := "בַּחֹדֶשׁ הַשְּׁבִיעִי בְּאֶחָד לַחֹדֶשׁ (ויקרא כג, כד), הֲדָא הוּא דִכְתִיב (תהלים קיט, פט): לְעוֹלָם ה' דְּבָרְךָ נִצָּב בַּשָּׁמָיִם, תָּנֵי בְּשֵׁם רַבִּי אֱלִיעֶזֶר בְּעֶשְׂרִים וַחֲמִשָּׁה בֶּאֱלוּל נִבְרָא הָעוֹלָם וְאַתְיָא דְרַב כְּהַהִיא דְּתָנֵי רַבִּי אֱלִיעֶזֶר, דְּתָנִינָן בִּתְקִיעָתָא דְרַב זֶה הַיּוֹם תְּחִלַּת מַעֲשֶׂיךָ זִכָּרוֹן לְיוֹם רִאשׁוֹן (תהלים פא, ה): כִּי חֹק לְיִשְׂרָאֵל הוּא וגו', וְעַל הַמְדִינוֹת בּוֹ יֵאָמֵר אֵיזוֹ לַחֶרֶב אֵיזוֹ לְשָׁלוֹם אֵיזוֹ לָרָעָב וְאֵיזוֹ לַשּׂוֹבַע וּבְרִיּוֹת בּוֹ יִפָּקֵדוּ לְהַזְכִּירָם לַחַיִּים וְלַמָּוֶת. נִמְצֵאתָ אַתָּה אוֹמֵר בְּיוֹם רֹאשׁ הַשָּׁנָה בְּשָׁעָה רִאשׁוֹנָה עָלָה בַּמַּחֲשָׁבָה, בַּשְּׁנִיָּה נִתְיָעֵץ עִם מַלְאֲכֵי הַשָּׁרֵת, בַּשְּׁלִישִׁית כִּנֵּס עֲפָרוֹ, בָּרְבִיעִית גִּבְּלוֹ, בַּחֲמִישִׁית רִקְּמוֹ, בַּשִּׁשִּׁית עֲשָׂאוֹ גֹּלֶם, בַּשְּׁבִיעִית נָפַח בּוֹ נְשָׁמָה, בַּשְּׁמִינִית הִכְנִיסוֹ לַגָּן, בַּתְּשִׁיעִית נִצְטַוָּה, בָּעֲשִׂירִית עָבַר, בְּאַחַת עֶשְׂרֵה נִדּוֹן, בִּשְׁתֵּים עֶשְׂרֵה יָצָא בְּדִימוּס. אָמַר הַקָּדוֹשׁ בָּרוּךְ הוּא לְאָדָם, זֶה סִימָן לְבָנֶיךָ כְּשֵׁם שֶׁעָמַדְתָּ לְפָנַי בַּדִּין הַיּוֹם הַזֶּה וְיָצָאתָ בְּדִימוּס, כָּךְ עֲתִידִין בָּנֶיךָ לַעֲמֹד לְפָנַי בַּדִּין בְּיוֹם זֶה וְיוֹצְאִין לְפָנַי בְּדִימוּס, אֵימָתַי בַּחֹדֶשׁ הַשְּׁבִיעִי בְּאֶחָד לַחֹדֶשׁ.",
    english := "\"Speak to the children of Israel, saying: In the seventh month, on the first of the month, shall be a rest for you, a remembrance by means of a blast, a holy convocation\" (Leviticus 23:24). \"In the seventh month, on the first of the month\" - that is what is written: \"Forever, Lord, Your word stands in the heavens\" (Psalms 119:89). It is taught in the name of Rabbi Eliezer: On the twenty-fifth of Elul, the world was created. Rav's statement is in accordance with what Rabbi Eliezer taught, as we learned in the tekiata of Rav: This day is the beginning of Your works, a commemoration of the first day. \"For it is a statute for Israel, [a law of the God of Jacob]\" (Psalms 81:5). Regarding the countries, it will be said: Which is for the sword and which is for peace, which is for famine and which is for plenty. The people will be remembered on it, to be ascribed for life or for death. In conclusion, you say: On the day of Rosh HaShana, in the first hour it entered His thoughts, in the second [hour] He consulted with the ministering angels, in the third He gathered his dust, in the fourth He kneaded it, in the fifth He shaped it, in the sixth He made it into a lifeless body, in the seventh He breathed a soul into him, in the eighth He brought him into the Garden, in the ninth he was commanded, in the tenth he transgressed, in the eleventh he was sentenced, in the twelfth he emerged with a pardon. The Holy One blessed be He said to Adam: 'This is a portent for your descendants. Just as you stood trial before Me this day and emerged with a pardon, so your descendants are destined to stand trial before Me on this day and emerge before Me with a pardon.' When? It is \"in the seventh month, on the first of the month.\"" },
  { id := "bereishit_rabbah_24_7", corpus := .midrash, ref := "Bereishit Rabbah 24:7",
    sefariaUrl := "https://www.sefaria.org/Bereishit_Rabbah_24:7", bookPages := "pp. 18, 80, 128",
    topic := "Ben Azzai vs. R. Akiva: universal principle of Tzelem Elokim vs. Love your neighbor",
    hebrew := "רַבִּי תַּנְחוּמָא בְּשֵׁם רַבִּי אֶלְעָזָר וְרַבִּי מְנַחֵם בְּשֵׁם רַב אָמַר כָּל הָאֻמָנִיּוֹת אָדָם הָרִאשׁוֹן לְמָדָם, מַאי טַעְמֵיהּ (ישעיה מד, יא): וְחָרָשִׁים הֵמָּה מֵאָדָם, מֵאָדָם הָרִאשׁוֹן. רַבָּנָן אָמְרִין אֲפִלּוּ סִרְגּוּלוֹ שֶׁל סֵפֶר, אָדָם הָרִאשׁוֹן לְמָדוֹ, שֶׁנֶּאֱמַר (בראשית ה, א): זֶה סֵפֶר, הוּא וְסִרְגּוּלוֹ. (בראשית ה, א): בְּיוֹם בְּרֹא אֱלֹהִים אָדָם, הָדָא מְסַיְּעָא לְהַהִיא דְּאָמַר רַבִּי אֶלְעָזָר בֶּן עֲזַרְיָה שָׁלשׁ פְּלָאִים נַעֲשׂוּ בְּאוֹתוֹ הַיּוֹם, בּוֹ בַּיּוֹם נִבְרְאוּ, בּוֹ בַּיּוֹם שִׁמְשׁוּ, בּוֹ בַּיּוֹם הוֹצִיאוּ תּוֹלָדוֹת. בֶּן עֲזַאי אוֹמֵר (בראשית ה, א): זֶה סֵפֶר תּוֹלְדֹת אָדָם, זֶה כְּלַל גָּדוֹל בַּתּוֹרָה, רַבִּי עֲקִיבָא אוֹמֵר (ויקרא יט, יח): וְאָהַבְתָּ לְרֵעֲךָ כָּמוֹךָ, זֶה כְּלַל גָּדוֹל בַּתּוֹרָה, שֶׁלֹא תֹאמַר הוֹאִיל וְנִתְבַּזֵּיתִי יִתְבַּזֶה חֲבֵרִי עִמִּי, הוֹאִיל וְנִתְקַלַּלְתִּי יִתְקַלֵּל חֲבֵרִי עִמִּי. אָמַר רַבִּי תַּנְחוּמָא אִם עָשִׂיתָ כֵּן דַּע לְמִי אַתָּה מְבַזֶּה בִּדְמוּת אֱלֹהִים עָשָׂה אוֹתוֹ.",
    english := "Rabbi Tanḥuma in the name of Rabbi Elazar, and Rabbi Menaḥem in the name of Rav said: Adam the first man learned all the crafts [in the world]. What is the source? \"And craftsmen, they are me'adam\" (Isaiah 44:11) - from Adam the first man. He learned even how to score a parchment, as it is stated: \"This is the book\" - it and its scoring. \"[This is the book of the descendants of Adam,] on the day that God created man\" - this supports what Rabbi Elazar ben Azarya said: Three miracles occurred on that day: On that day they [Adam and Eve] were created, on that day they cohabited, and on that day they produced offspring. Ben Azzai says: \"This is the book of the descendants of Adam\" - this verse represents the central tenet of the Torah. Rabbi Akiva says: \"You shall love your neighbor as yourself\" (Leviticus 19:18) - that verse represents the central tenet of the Torah, [as it teaches] that you should not say: Since I have been disparaged, let someone else be disparaged along with me; since I was cursed, let someone else be cursed along with me. Rabbi Tanḥuma said: If you do act like that, know who it is that you are disgracing: \"in the likeness of God He made him\" (Genesis 5:1)." },
  { id := "rambam_yesodei_1_1", corpus := .rambam, ref := "Mishneh Torah, Yesodei HaTorah 1:1",
    sefariaUrl := "https://www.sefaria.org/Mishneh_Torah,_Yesodei_HaTorah_1:1", bookPages := "pp. 12-16, 163",
    topic := "Foundation of all foundations: knowing there is a Primary Being",
    hebrew := "יְסוֹד הַיְסוֹדוֹת וְעַמּוּד הַחָכְמוֹת לֵידַע שֶׁיֵּשׁ שָׁם מָצוּי רִאשׁוֹן. וְהוּא מַמְצִיא כָּל נִמְצָא. וְכָל הַנִּמְצָאִים מִשָּׁמַיִם וָאָרֶץ וּמַה שֶּׁבֵּינֵיהֶם לֹא נִמְצְאוּ אֶלָּא מֵאֲמִתַּת הִמָּצְאוֹ:",
    english := "The foundation of all foundations and the pillar of wisdom is to know that there is a Primary Being who brought into being all existence. All the beings of the heavens, the earth, and what is between them came into existence only from the truth of His being." },
  { id := "rambam_yesodei_8_1", corpus := .rambam, ref := "Mishneh Torah, Yesodei HaTorah 8:1",
    sefariaUrl := "https://www.sefaria.org/Mishneh_Torah,_Yesodei_HaTorah_8:1", bookPages := "pp. 30, 65-68",
    topic := "Israel believed Moses not because of miracles alone, but from Sinai's public witness",
    hebrew := "משֶׁה רַבֵּנוּ לֹא הֶאֱמִינוּ בּוֹ יִשְׂרָאֵל מִפְּנֵי הָאוֹתוֹת שֶׁעָשָׂה. שֶׁהַמַּאֲמִין עַל פִּי הָאוֹתוֹת יֵשׁ בְּלִבּוֹ דֹּפִי שֶׁאֶפְשָׁר שֶׁיַּעֲשֶׂה הָאוֹת בְּלָט וְכִשּׁוּף. אֶלָּא כָּל הָאוֹתוֹת שֶׁעָשָׂה משֶׁה בַּמִּדְבָּר לְפִי הַצֹּרֶךְ עֲשָׂאָם. לֹא לְהָבִיא רְאָיָה עַל הַנְּבוּאָה. הָיָה צָרִיךְ לְהַשְׁקִיעַ אֶת הַמִּצְרִיִּים קָרַע אֶת הַיָּם וְהִצְלִילָן בְּתוֹכוֹ. צָרַכְנוּ לְמָזוֹן הוֹרִיד לָנוּ אֶת הַמָּן. צָמְאוּ בָּקַע לָהֶן אֶת הָאֶבֶן. כָּפְרוּ בּוֹ עֲדַת קֹרַח בָּלְעָה אוֹתָן הָאָרֶץ. וְכֵן שְׁאָר כָּל הָאוֹתוֹת. וּבַמֶּה הֶאֱמִינוּ בּוֹ. בְּמַעֲמַד הַר סִינַי שֶׁעֵינֵינוּ רָאוּ וְלֹא זָר וְאָזְנֵינוּ שָׁמְעוּ וְלֹא אַחֵר הָאֵשׁ וְהַקּוֹלוֹת וְהַלַּפִּידִים וְהוּא נִגַּשׁ אֶל הָעֲרָפֶל וְהַקּוֹל מִדַּבֵּר אֵלָיו וְאָנוּ שׁוֹמְעִים משֶׁה משֶׁה לֵךְ אֱמֹר לָהֶן כָּךְ וְכָךְ. וְכֵן הוּא אוֹמֵר (דברים ה ד) \"פָּנִים בְּפָנִים דִּבֶּר ה' עִמָּכֶם\". וְנֶאֱמַר (דברים ה ג) \"לֹא אֶת אֲבֹתֵינוּ כָּרַת ה' אֶת הַבְּרִית הַזֹּאת\". וּמִנַּיִן שֶׁמַּעֲמַד הַר סִינַי לְבַדּוֹ הִיא הָרְאָיָה לִנְבוּאָתוֹ שֶׁהִיא אֱמֶת שֶׁאֵין בּוֹ דֹּפִי שֶׁנֶּאֱמַר (שמות יט ט) \"הִנֵּה אָנֹכִי בָּא אֵלֶיךָ בְּעַב הֶעָנָן בַּעֲבוּר יִשְׁמַע הָעָם בְּדַבְּרִי עִמָּךְ וְגַם בְּךָ יַאֲמִינוּ לְעוֹלָם\". מִכְלַל שֶׁקֹּדֶם דָּבָר זֶה לֹא הֶאֱמִינוּ בּוֹ נֶאֱמָנוּת שֶׁהִיא עוֹמֶדֶת לְעוֹלָם אֶלָּא נֶאֱמָנוּת שֶׁיֵּשׁ אַחֲרֶיהָ הִרְהוּר וּמַחֲשָׁבָה:",
    english := "The Jews did not believe in Moses, our teacher, because of the wonders that he performed. Whenever anyone's belief is based on wonders, [the commitment of] his heart has shortcomings, because it is possible to perform a wonder through magic or sorcery. All the wonders performed by Moses in the desert were not intended to serve as proof [of the legitimacy] of his prophecy, but rather were performed for a purpose. It was necessary to drown the Egyptians, so he split the sea and sank them in it. We needed food, so he provided us with manna. We were thirsty, so he split the rock [providing us with water]. Korach's band mutinied against him, so the earth swallowed them up. The same applies to the other wonders. What is the source of our belief in him? The [revelation] at Mount Sinai. Our eyes saw, and not a stranger's. Our ears heard, and not another's. There was fire, thunder, and lightning. He entered the thick clouds; the Voice spoke to him and we heard, \"Moses, Moses, go tell them the following:....\" Thus, [Deuteronomy 5:4] relates: \"Face to face, God spoke to you,\" and [Deuteronomy 5:3] states: \"God did not make this covenant with our fathers, [but with us, who are all here alive today].\" How is it known that the [revelation] at Mount Sinai alone is proof of the truth of Moses' prophecy that leaves no shortcoming? [Exodus 19:9] states: \"Behold, I will come to you in a thick cloud, so that the people will hear Me speaking to you, [so that] they will believe in you forever.\" It appears that before this happened, they did not believe in him with a faith that would last forever, but rather with a faith that allowed for suspicions and doubts." },
  { id := "rambam_yesodei_9_1", corpus := .rambam, ref := "Mishneh Torah, Yesodei HaTorah 9:1",
    sefariaUrl := "https://www.sefaria.org/Mishneh_Torah,_Yesodei_HaTorah_9:1", bookPages := "pp. 26-29, 164",
    topic := "Eternity and immutability of Torah law",
    hebrew := "דָּבָר בָּרוּר וּמְפֹרָשׁ בַּתּוֹרָה שֶׁהִיא מִצְוָה עוֹמֶדֶת לְעוֹלָם וּלְעוֹלְמֵי עוֹלָמִים אֵין לָהּ לֹא שִׁנּוּי וְלֹא גֵּרָעוֹן וְלֹא תּוֹסֶפֶת שֶׁנֶּאֱמַר (דברים יג א) \"אֵת כָּל הַדָּבָר אֲשֶׁר אָנֹכִי מְצַוֶּה אֶתְכֶם אֹתוֹ תִשְׁמְרוּן לַעֲשׂוֹת לֹא תֹסֵף עָלָיו וְלֹא תִגְרַע מִמֶּנּוּ\". וְנֶאֱמַר (דברים כט כח) \"וְהַנִּגְלֹת לָנוּ וּלְבָנֵינוּ עַד עוֹלָם לַעֲשׂוֹת אֶת כָּל דִּבְרֵי הַתּוֹרָה הַזֹּאת\". הָא לָמַדְתָּ שֶׁכָּל דִּבְרֵי תּוֹרָה מְצֻוִּין אָנוּ לַעֲשׂוֹתָן עַד עוֹלָם. וְכֵן הוּא אוֹמֵר חֻקַּת עוֹלָם לְדֹרֹתֵיכֶם. וְנֶאֱמַר (דברים ל יב) \"לֹא בַשָּׁמַיִם הִיא\". הָא לָמַדְתָּ שֶׁאֵין נָבִיא רַשַּׁאי לְחַדֵּשׁ דָּבָר מֵעַתָּה. לְפִיכָךְ אִם יַעֲמֹד אִישׁ בֵּין מִן הָאֻמּוֹת בֵּין מִיִּשְׂרָאֵל וְיַעֲשֶׂה אוֹת וּמוֹפֵת וְיֹאמַר שֶׁה' שְׁלָחוֹ לְהוֹסִיף מִצְוָה אוֹ לִגְרֹעַ מִצְוָה אוֹ לְפָרֵשׁ בְּמִצְוָה מִן הַמִּצְוֹת פֵּרוּשׁ שֶׁלֹּא שָׁמַעְנוּ מִמּשֶׁה. אוֹ שֶׁאָמַר שֶׁאוֹתָן הַמִּצְוֹת שֶׁנִּצְטַוּוּ בָּהֶן יִשְׂרָאֵל אֵינָן לְעוֹלָם וּלְדוֹרֵי דּוֹרוֹת אֶלָּא מִצְוֹת לְפִי זְמַן הָיוּ. הֲרֵי זֶה נְבִיא שֶׁקֶר שֶׁהֲרֵי בָּא לְהַכְחִישׁ נְבוּאָתוֹ שֶׁל משֶׁה. וּמִיתָתוֹ בְּחֶנֶק עַל שֶׁהֵזִיד לְדַבֵּר בְּשֵׁם ה' אֲשֶׁר לֹא צִוָּהוּ. שֶׁהוּא בָּרוּךְ שְׁמוֹ צִוָּה לְמשֶׁה שֶׁהַמִּצְוָה הַזֹּאת לָנוּ וּלְבָנֵינוּ עַד עוֹלָם (במדבר כג יט) וְ\"לֹא אִישׁ אֵל וִיכַזֵּב\":",
    english := "It is clear and explicit in the Torah that it is [God's] commandment, remaining forever without change, addition, or diminishment, as [Deuteronomy 13:1] states: \"All these matters which I command to you, you shall be careful to perform. You may not add to it or diminish from it,\" and [Deuteronomy 29:28] states: \"What is revealed is for us and our children forever, to carry out all the words of this Torah.\" This teaches that we are commanded to fulfill all the Torah's directives forever. It is also said: \"It is an everlasting statute for all your generations,\" and [Deuteronomy 30:12] states: \"It is not in the heavens.\" This teaches that a prophet can no longer add a new precept [to the Torah]. Therefore, if a person will arise, whether Jew or gentile, and perform a sign or wonder and say that God sent him to: a) add a mitzvah, b) withdraw a mitzvah c) explain a mitzvah in a manner which differs from the tradition received from Moses, or d) if he says that the mitzvot commanded to the Jews are not forever, but rather were given for a limited time, he is a false prophet. He comes to deny the prophecy of Moses and should be executed by strangulation, because he dared to make statements in God's name which God never made. God, blessed be His name, commanded Moses that this commandment is for us and our children forever, and, God is not man that He speak falsely." },
  { id := "rambam_teshuvah_2_2", corpus := .rambam, ref := "Mishneh Torah, Teshuvah 2:2",
    sefariaUrl := "https://www.sefaria.org/Mishneh_Torah,_Teshuvah_2:2", bookPages := "pp. 152-154",
    topic := "Definition of complete repentance: abandonment, regret, confession, resolve",
    hebrew := "וּמַה הִיא הַתְּשׁוּבָה. הוּא שֶׁיַּעֲזֹב הַחוֹטֵא חֶטְאוֹ וִיסִירוֹ מִמַּחֲשַׁבְתּוֹ וְיִגְמֹר בְּלִבּוֹ שֶׁלֹּא יַעֲשֵׂהוּ עוֹד שֶׁנֶּאֱמַר (ישעיה נה ז) \"יַעֲזֹב רָשָׁע דַּרְכּוֹ\" וְגוֹ'. וְכֵן יִתְנַחֵם עַל שֶׁעָבַר שֶׁנֶּאֱמַר (ירמיה לא יט) \"כִּי אַחֲרֵי שׁוּבִי נִחַמְתִּי\". וְיָעִיד עָלָיו יוֹדֵעַ תַּעֲלוּמוֹת שֶׁלֹּא יָשׁוּב לְזֶה הַחֵטְא לְעוֹלָם שֶׁנֶּאֱמַר (הושע יד ד) \"וְלֹא נֹאמַר עוֹד אֱלֹהֵינוּ לְמַעֲשֵׂה יָדֵינוּ\" וְגוֹ'. וְצָרִיךְ לְהִתְוַדּוֹת בִּשְׂפָתָיו וְלוֹמַר עִנְיָנוֹת אֵלּוּ שֶׁגָּמַר בְּלִבּוֹ:",
    english := "What constitutes Teshuvah? That a sinner should abandon his sins and remove them from his thoughts, resolving in his heart, never to commit them again as [Isaiah 55:7] states \"May the wicked abandon his ways....\" Similarly, he must regret the past as [Jeremiah 31:19] states: \"After I returned, I regretted.\" [He must reach the level where] He who knows the hidden will testify concerning him that he will never return to this sin again as [Hoshea 14:4] states: \"We will no longer say to the work of our hands: `You are our gods.'\" He must verbally confess and state these matters which he resolved in his heart." },
  { id := "rambam_teshuvah_5_5", corpus := .rambam, ref := "Mishneh Torah, Teshuvah 5:5",
    sefariaUrl := "https://www.sefaria.org/Mishneh_Torah,_Teshuvah_5:5", bookPages := "pp. 92, 194",
    topic := "Compatibility of Divine omniscience and human free will: God and His knowledge are One",
    hebrew := "שֶׁמָּא תֹּאמַר וַהֲלֹא הַקָּדוֹשׁ בָּרוּךְ הוּא יוֹדֵעַ כָּל מַה שֶּׁיִּהְיֶה וְקֹדֶם שֶׁיִּהְיֶה יֵדַע שֶׁזֶּה יִהְיֶה צַדִּיק אוֹ רָשָׁע אוֹ לֹא יֵדַע. אִם יֵדַע שֶׁהוּא יִהְיֶה צַדִּיק אִי אֶפְשָׁר שֶׁלֹּא יִהְיֶה צַדִּיק וְאִם תֹּאמַר שֶׁיֵּדַע שֶׁיִּהְיֶה צַדִּיק וְאֶפְשָׁר שֶׁיִּהְיֶה רָשָׁע הֲרֵי לֹא יֵדַע הַדָּבָר עַל בֻּרְיוֹ. דַּע שֶׁתְּשׁוּבַת שְׁאֵלָה זוֹ אֲרֻכָּה מֵאֶרֶץ מִדָּה וּרְחָבָה מִנִּי יָם וְכַמָּה עִקָּרִים גְּדוֹלִים וַהֲרָרִים רָמִים תְּלוּיִים בָּהּ אֲבָל צָרִיךְ אַתָּה לֵידַע וּלְהָבִין בְּדָבָר זֶה שֶׁאֲנִי אוֹמֵר. כְּבָר בֵּאַרְנוּ בְּפֶרֶק שֵׁנִי מֵהִלְכוֹת יְסוֹדֵי הַתּוֹרָה שֶׁהַקָּדוֹשׁ בָּרוּךְ הוּא אֵינוֹ יוֹדֵעַ מִדֵּעָה שֶׁהִיא חוּץ מִמֶּנּוּ כִּבְנֵי אָדָם שֶׁהֵם וְדַעְתָּם שְׁנַיִם. אֶלָּא הוּא יִתְעַלֶּה שְׁמוֹ וְדַעְתּוֹ אֶחָד וְאֵין דַּעְתּוֹ שֶׁל אָדָם יְכוֹלָה לְהַשִּׂיג דָּבָר זֶה עַל בֻּרְיוֹ. וּכְשֵׁם שֶׁאֵין כֹּחַ בָּאָדָם לְהַשִּׂיג וְלִמְצֹא אֲמִתַּת הַבּוֹרֵא שֶׁנֶּאֱמַר (שמות לג כ) \"כִּי לֹא יִרְאַנִי הָאָדָם וָחָי\" כָּךְ אֵין כֹּחַ בָּאָדָם לְהַשִּׂיג וְלִמְצֹא דַּעְתּוֹ שֶׁל הַבּוֹרֵא. הוּא שֶׁהַנָּבִיא אָמַר (ישעיה נה ח) \"כִּי לֹא מַחְשְׁבוֹתַי מַחְשְׁבוֹתֵיכֶם וְלֹא דַרְכֵיכֶם דְרָכָי\". וְכֵיוָן שֶׁכֵּן הוּא אֵין בָּנוּ כֹּחַ לֵידַע הֵיאַךְ יֵדַע הַקָּדוֹשׁ בָּרוּךְ הוּא כָּל הַבְּרוּאִים וְהַמַּעֲשִׂים אֲבָל נֵדַע בְּלֹא סָפֵק שֶׁמַּעֲשֵׂה הָאָדָם בְּיַד הָאָדָם וְאֵין הַקָּדוֹשׁ בָּרוּךְ הוּא מוֹשְׁכוֹ וְלֹא גּוֹזֵר עָלָיו לַעֲשׂוֹת כָּךְ. וְלֹא מִפְּנֵי קַבָּלַת הַדָּת בִּלְבַד נוֹדַע דָּבָר זֶה אֶלָּא בִּרְאָיוֹת בְּרוּרוֹת מִדִּבְרֵי הַחָכְמָה. וּמִפְּנֵי זֶה נֶאֱמַר בַּנְּבוּאָה שֶׁדָּנִין אֶת הָאָדָם עַל מַעֲשָׂיו כְּפִי מַעֲשָׂיו אִם טוֹב וְאִם רַע וְזֶה הוּא הָעִקָּר שֶׁכָּל דִּבְרֵי הַנְּבוּאָה תְּלוּיִין בּוֹ:",
    english := "One might ask: Since The Holy One, blessed be He, knows everything that will occur before it comes to pass, does He or does He not know whether a person will be righteous or wicked? If He knows that he will be righteous, [it appears] impossible for him not to be righteous. However, if one would say that despite His knowledge that he would be righteous, it is possible for him to be wicked, then His knowledge would be incomplete. Know that the resolution to this question [can be described as]: \"Its measure is longer than the earth and broader than the sea.\" Many great and fundamental principles and lofty concepts are dependent upon it. However, the statements that I will make must be known and understood [as a basis for the comprehension of this matter]. As explained in the second chapter of Hilchot Yesodei HaTorah, The Holy One, blessed be He, does not know with a knowledge that is external from Him as do men, whose knowledge and selves are two [different entities]. Rather, He, may His name be praised, and His knowledge are one. Human knowledge cannot comprehend this concept in its entirety for just as it is beyond the potential of man to comprehend and conceive the essential nature of the Creator, as [Exodus 33:20] states: \"No man will perceive, Me and live,\" so, too, it is beyond man's potential to comprehend and conceive the Creator's knowledge. This was the intent of the prophet's [Isaiah 55:8] statements: \"For My thoughts are not your thoughts, nor your ways, My ways.\" Accordingly, we do not have the potential to conceive how The Holy One, blessed be He, knows all the creations and their deeds. However, this is known without any doubt: That man's actions are in his [own] hands and The Holy One, blessed be He, does not lead him [in a particular direction] or decree that he do anything. This matter is known, not only as a tradition of faith, but also, through clear proofs from the words of wisdom. Consequently, the prophets taught that a person is judged for his deeds, according to his deeds - whether good or bad. This is a fundamental principle on which is dependent all the words of prophecy." },
  { id := "rambam_melakhim_8_11", corpus := .rambam, ref := "Mishneh Torah, Melakhim 8:11",
    sefariaUrl := "https://www.sefaria.org/Mishneh_Torah,_Melakhim_8:11", bookPages := "pp. 157, 203-204",
    topic := "Righteous of the Nations who observe the Seven Noahide Laws earn Olam Haba",
    hebrew := "כָּל הַמְקַבֵּל שֶׁבַע מִצְוֹת וְנִזְהָר לַעֲשׂוֹתָן הֲרֵי זֶה מֵחֲסִידֵי אֻמּוֹת הָעוֹלָם. וְיֵשׁ לוֹ חֵלֶק לָעוֹלָם הַבָּא. וְהוּא שֶׁיְּקַבֵּל אוֹתָן וְיַעֲשֶׂה אוֹתָן מִפְּנֵי שֶׁצִּוָּה בָּהֶן הַקָּדוֹשׁ בָּרוּךְ הוּא בַּתּוֹרָה וְהוֹדִיעָנוּ עַל יְדֵי משֶׁה רַבֵּנוּ שֶׁבְּנֵי נֹחַ מִקֹּדֶם נִצְטַוּוּ בָּהֶן. אֲבָל אִם עֲשָׂאָן מִפְּנֵי הֶכְרֵעַ הַדַּעַת אֵין זֶה גֵּר תּוֹשָׁב וְאֵינוֹ מֵחֲסִידֵי אֻמּוֹת הָעוֹלָם וְלֹא מֵחַכְמֵיהֶם:",
    english := "Anyone who accepts upon himself the fulfillment of these seven mitzvot and is precise in their observance is considered one of 'the pious among the gentiles' and will merit a share in the world to come. This applies only when he accepts them and fulfills them because the Holy One, blessed be He, commanded them in the Torah and informed us through Moses, our teacher, that Noah's descendants had been commanded to fulfill them previously. However, if he fulfills them out of intellectual conviction, he is not a resident alien, nor of 'the pious among the gentiles,' nor of their wise men." }
]

/-!
## 2. Charitable Book Citation Audit (`AuditFinding`)

Cross-checks 7 landmark textual claims from *The Indisputable Truth* against the
verbatim Sefaria texts pinned above. Every note aims to illuminate the primary
source respectfully and accurately.
-/

def auditFindings : List AuditFinding := [
  { id := "audit_rosh_hashanah_25a",
    bookPages := "Book pp. 35-36 (PDF pp. 41-42)",
    passageId := "rosh_hashanah_25a",
    status := .paraphraseAccurate,
    bookClaim := "Quotes Rabban Gamliel's lunar renewal bound of 29.5 days, 2/3 hour, and 73 chalakim (29.53059 days) and compares it to NASA's synodic month.",
    primaryTextSummary := "Rosh Hashanah 25a:10 quotes Rabban Gamliel: 'This is the tradition I received from the house of my father's father: the renewal of the moon takes no less than 29.5 days, 2/3 hour, and 73 chalakim.'",
    charitableNote := "The numerical value (765,433/25,920 = 29.530594... days) is rendered accurately. Gently noted: the folio explicitly attributes the tradition to 'the house of my father's father' (the Nasi dynasty) rather than stating Sinai verbatim, and 29.53059 days is the mean synodic month (individual lunations range from ~29.27 to ~29.83 days)." },
  { id := "audit_berakhot_32b",
    bookPages := "Book p. 37 (PDF p. 43)",
    passageId := "berakhot_32b",
    status := .verbatimMatch,
    bookClaim := "Quotes the 7-tier celestial hierarchy (12 constellations x 30^5 subdivisions x 365,000 myriads of stars = 1,064,340,000,000,000,000, approx. 10^18).",
    primaryTextSummary := "Berakhot 32b:16 Hebrew reads 'shlosh me'ot ve-shishim va-chamishah alfei ribo kokhavim' (365,000 myriads of stars per gastera).",
    charitableNote := "Notably, the book preserves the Hebrew 'alfei ribo' (365,000 myriads) more faithfully than Sefaria's Davidson English translation, which omits 'myriads'. In context, the passage is an aggadic consolation of Israel's worth; modern observable-universe estimates reach ~10^22-10^24 stars, while the Talmud's ~10^18 already dwarfed ancient naked-eye counts (~6,000)." },
  { id := "audit_lev_11_chullin_59a",
    bookPages := "Book pp. 44-45 (PDF pp. 50-51)",
    passageId := "chullin_59a",
    status := .paraphraseAccurate,
    bookClaim := "Cites Leviticus 11:1-8 and Chullin 59a: finding an animal with a mutilated mouth on the road, checking for cloven hooves suffices if one recognizes it is not a pig.",
    primaryTextSummary := "Chullin 59a:13 records Rav Chisda's exact practical rule: inspect the hooves of a mouth-mutilated animal on the road; cloven hooves indicate kosher status provided one knows it is not a pig.",
    charitableNote := "Accurate paraphrase of Rav Chisda's halakhic heuristic in Chullin 59a:13 and Leviticus 11:3-8. For readers examining global zoology, modern discussions also consider New World peccaries and babirusas, which traditional halakhic authorities classify within the suid/chazir category." },
  { id := "audit_niddah_51b_scales_fins",
    bookPages := "Book p. 46 (PDF p. 52)",
    passageId := "niddah_51b",
    status := .verbatimMatch,
    bookClaim := "Quotes Mishnah Niddah 6:9: 'Whatever has scales has fins, but there are fish that have fins and no scales,' and notes the Chullin 66b Isaiah 42:21 derivation.",
    primaryTextSummary := "Niddah 51b:13 (Mishnah Niddah 6:9) states verbatim: 'Kol she-yesh lo kaskeset yesh lo snapir, ve-yesh she-yesh lo snapir ve-ein lo kaskeset.'",
    charitableNote := "Exact verbatim match to the Mishnah text, appropriately paired with the halakhic qualification (footnote 83-84) that kosher scales (kaskeset) must be detachable without tearing the skin." },
  { id := "audit_deut_4_32_35_sinai",
    bookPages := "Book p. 68 (PDF p. 74)",
    passageId := "deut_4_32_39",
    status := .verbatimMatch,
    bookClaim := "Quotes Deuteronomy 4:32-33 on inquiring from one end of heaven to the other whether any nation ever heard God's voice from fire and survived.",
    primaryTextSummary := "Deuteronomy 4:32-33 asks rhetorically whether any comparable national revelation has ever occurred since humanity was created.",
    charitableNote := "Faithful translation of the Masoretic text (with only a minor PDF typography drop of the hyphen in '4:3233'). Clarifying nuance: the literal tense in vv. 32-33 queries bygone history ('yamei rishonim'), while classical thinkers (Kuzari, Ramban, and the book) extend the observation to the continuing uniqueness of mass-revelation claims." },
  { id := "audit_rambam_13_principles",
    bookPages := "Book pp. 163-165 (PDF pp. 169-171)",
    passageId := "rambam_yesodei_1_1",
    status := .paraphraseAccurate,
    bookClaim := "Presents Rambam's Thirteen Principles of Faith with footnotes drawn from Commentary on Mishnah Sanhedrin 10:1 (Perek Chelek) and Mishneh Torah.",
    primaryTextSummary := "Mishneh Torah Yesodei HaTorah 1:1, 8:1, and 9:1 anchor the First Cause, Sinai validation of Moses, and Torah immutability.",
    charitableNote := "Faithful presentation of the liturgical 'Ani Ma'amin' summary alongside substantive Rambam footnotes. Helpful scholarly context: Principle 4's 'Ex Nihilo' reflects Rambam's own later marginal revision to Perek Chelek, and Principle 8's list of later Oral Law compilations expands slightly beyond Rambam's original focus on the Chumash and its received Mosaic explanation (perush mekubal)." },
  { id := "audit_sefer_torah_304805",
    bookPages := "Book p. 200 (PDF p. 206)",
    passageId := "avot_1_1",
    status := .minorSlipNoted,
    bookClaim := "States that 'all 304,805 words were identical within each of their copies of the Sefer Torah (Written Torah scroll)' across dispersed Jewish communities.",
    primaryTextSummary := "Pirkei Avot 1:1 anchors the unbroken chain of transmission; traditional Masoretic scribes counted 304,805 letters (otiyot) and approximately 79,976 words in a Sefer Torah.",
    charitableNote := "Gentle factual slip: 304,805 is the celebrated traditional count of LETTERS (otiyot) in a Sefer Torah, not words (~79,976 words). Moreover, Yemenite and Ashkenazi/Sephardi scrolls share >99.997% letter-for-letter agreement with ~9 minor plene/defective (malei/chaser) spelling variants that alter neither meaning nor halakha -- a remarkable preservation record even when stated with full precision." }
]

/-!
## 3. Machine-Checked Corpus & Arithmetic Invariants
-/

/-- Exact count of live-pinned Sefaria primary passages. -/
theorem pinned_count_exact : pinnedPassages.length = 69 := by decide

/-- Corpus exceeds the 40-passage landmark threshold. -/
theorem pinned_count_ge_40 : pinnedPassages.length ≥ 40 := by decide

/-- Every single pinned passage carries non-empty verbatim Hebrew/Aramaic AND English text. -/
theorem all_passages_have_hebrew_and_english :
    pinnedPassages.all (fun p => !p.hebrew.isEmpty && !p.english.isEmpty) = true := by
  simp [pinnedPassages]

/-- Every pinned passage has a distinct identifier. -/
theorem all_passage_ids_unique :
    allUnique (pinnedPassages.map (·.id)) = true := by
  decide

/-- All five primary textual strata (Written Torah, Mishnah, Talmud, Midrash, Rambam) are represented. -/
theorem all_five_corpora_represented :
    (pinnedPassages.any (fun p => p.corpus == .writtenTorah)) &&
    (pinnedPassages.any (fun p => p.corpus == .mishnah)) &&
    (pinnedPassages.any (fun p => p.corpus == .babylonianTalmud)) &&
    (pinnedPassages.any (fun p => p.corpus == .midrash)) &&
    (pinnedPassages.any (fun p => p.corpus == .rambam)) = true := by
  decide

/-- Exact breakdown across the five primary strata: 25 + 10 + 26 + 2 + 6 = 69. -/
theorem corpus_breakdown :
    (pinnedPassages.filter (fun p => p.corpus == .writtenTorah)).length = 25 ∧
    (pinnedPassages.filter (fun p => p.corpus == .mishnah)).length = 10 ∧
    (pinnedPassages.filter (fun p => p.corpus == .babylonianTalmud)).length = 26 ∧
    (pinnedPassages.filter (fun p => p.corpus == .midrash)).length = 2 ∧
    (pinnedPassages.filter (fun p => p.corpus == .rambam)).length = 6 := by
  decide

/-- All audit findings are documented, have unique IDs, non-empty notes, and point to pinned passages. -/
theorem audit_findings_documented :
    auditFindings.length = 7 ∧
    allUnique (auditFindings.map (·.id)) = true ∧
    auditFindings.all (fun a =>
      !a.bookClaim.isEmpty &&
      !a.primaryTextSummary.isEmpty &&
      !a.charitableNote.isEmpty &&
      pinnedPassages.any (fun p => p.id == a.passageId)) = true := by
  simp [auditFindings, pinnedPassages, allUnique]

/-- Arithmetic verification of Berakhot 32b:16 (`12 * 30^5 * 365,000 * 10,000`). -/
theorem berakhot_32b_star_count :
    12 * 30 * 30 * 30 * 30 * 30 * 365000 * 10000 = 1064340000000000000 := by
  decide

/-- Arithmetic verification of Rosh Hashanah 25a:10 lunar synodic constant in chalakim (`1/1080` hr). -/
theorem rosh_hashanah_25a_chalakim_per_month :
    29 * 24 * 1080 + 12 * 1080 + 720 + 73 = 765433 := by
  decide

/-- Arithmetic verification of Makkot 23b:18 (`365` prohibitions + `248` positive mitzvot = `613`). -/
theorem makkot_23b_mitzvot_sum : 365 + 248 = 613 := by decide

/-!
## 4. Module Catalog
-/

/-- Catalog entries summarizing the pinned Sefaria corpus and textual citation audit. -/
def catalog : List Entry := [
  { id := "PRIMARY-TANAKH",
    title := "Pinned Written Torah (Tanakh) Corpus (25 Passages)",
    bookPages := "pp. 4-203",
    tier := .empirical,
    summary := "25 verbatim Masoretic Hebrew + JPS English passages from Genesis, Exodus, Leviticus, Numbers, Deuteronomy, Isaiah, and Ecclesiastes fetched live from Sefaria.",
    sources := [
      { kind := .torah, ref := "Genesis 1:1 - Ecclesiastes 8:11", note := "25 verbatim Tanakh passages pinned from Sefaria v3 API" },
      { kind := .book, ref := "The Indisputable Truth, Parts 1-2 & Appendix", note := "Primary biblical foundation cited throughout" }
    ] },
  { id := "PRIMARY-AVOT",
    title := "Pinned Mishnah / Pirkei Avot Corpus (10 Passages)",
    bookPages := "pp. 5-200",
    tier := .ethical,
    summary := "10 verbatim Hebrew + English Pirkei Avot teachings covering Sinai transmission, human dignity, free will, contentment, effort, and this world as corridor to Olam Haba.",
    sources := [
      { kind := .talmud, ref := "Pirkei Avot 1:1 - 5:23", note := "10 verbatim Mishnah passages pinned from Sefaria v3 API" },
      { kind := .book, ref := "The Indisputable Truth, Parts 1-2", note := "Ethical and transmission foundations" }
    ] },
  { id := "PRIMARY-BAVLI",
    title := "Pinned Babylonian Talmud (Bavli) Corpus (26 Landmark Folios)",
    bookPages := "pp. 4-204",
    tier := .halakhic,
    summary := "26 pinpoint-segmented Hebrew/Aramaic + Davidson English Talmud passages across Berakhot, Shabbat, Pesachim, Rosh Hashanah, Yoma, Ketubot, Kiddushin, Bava Kamma, Bava Metzia, Sanhedrin, Makkot, Shevuot, Chullin, and Niddah.",
    sources := [
      { kind := .talmud, ref := "Berakhot 5a - Niddah 51b", note := "26 exact Talmudic segments pinned from Sefaria v3 API" },
      { kind := .book, ref := "The Indisputable Truth, Parts 1-2 & Appendix", note := "Oral Law, astronomy, kashrut, halakhic probability, ethics, and theodicy" }
    ] },
  { id := "PRIMARY-MIDRASH-RAMBAM",
    title := "Pinned Midrash & Rambam (Mishneh Torah) Corpus (8 Passages)",
    bookPages := "pp. 12-204",
    tier := .interpretive,
    summary := "Verbatim Hebrew + English texts from Vayikra Rabbah 29:1, Bereishit Rabbah 24:7, and six landmark Mishneh Torah rulings (Yesodei HaTorah 1:1, 8:1, 9:1; Teshuvah 2:2, 5:5; Melakhim 8:11).",
    sources := [
      { kind := .midrash, ref := "Vayikra Rabbah 29:1; Bereishit Rabbah 24:7", note := "Creation of Adam on Rosh Hashanah and universal human dignity" },
      { kind := .commentary, ref := "Mishneh Torah (Yesodei HaTorah, Teshuvah, Melakhim)", note := "Rambam's philosophical and halakhic codification" }
    ] },
  { id := "PRIMARY-AUDIT",
    title := "Charitable Book Citation Audit (7 Cross-Checked Claims)",
    bookPages := "pp. 35-37, 44-46, 68, 163-165, 200",
    tier := .empirical,
    summary := "Transparent, respectful comparison of 7 key textual claims in The Indisputable Truth against live Sefaria texts (3 verbatim matches, 3 accurate paraphrases with scholarly context, 1 gentle factual slip noted: 304,805 letters vs. words).",
    sources := [
      { kind := .book, ref := "The Indisputable Truth pp. 35-37, 44-46, 68, 163-165, 200", note := "Exact book excerpts verified against PDF page extraction" },
      { kind := .talmud, ref := "Rosh Hashanah 25a; Berakhot 32b; Chullin 59a; Niddah 51b", note := "Verbatim Talmudic audit references" },
      { kind := .torah, ref := "Deuteronomy 4:32-39; Leviticus 11:3-9", note := "Verbatim Masoretic audit references" },
      { kind := .commentary, ref := "Rambam, Commentary on Mishnah Sanhedrin 10:1 & Mishneh Torah", note := "Thirteen Principles audit reference" }
    ] }
]

/-- Every catalog entry is non-empty and properly cited. -/
theorem catalog_ok : catalogWellCited catalog = true := by decide

end TorahAxioms.Primary.PinnedTexts
