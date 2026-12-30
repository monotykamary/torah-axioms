import TorahAxioms

open TorahAxioms

def countTier (t : EpistemicTier) : Nat :=
  (allCatalogEntries.filter (fun e => e.tier == t)).length

def totalCitations : Nat :=
  allCatalogEntries.foldl (fun acc e => acc + e.sources.length) 0

def main : IO Unit := do
  IO.println "=================================================================="
  IO.println "TorahAxioms — Deep Lean 4.37.1 Formalization"
  IO.println "  *The Indisputable Truth* (Book pp. 1-218)"
  IO.println "  Cross-referenced with Live Sefaria Torah, Talmud, Midrash & Rambam"
  IO.println "=================================================================="
  IO.println s!"Catalog entries verified   : {allCatalogEntries.length}"
  IO.println s!"Total source citations     : {totalCitations}"
  IO.println s!"  - deductive              : {countTier .deductive}"
  IO.println s!"  - halakhic               : {countTier .halakhic}"
  IO.println s!"  - ethical                : {countTier .ethical}"
  IO.println s!"  - interpretive           : {countTier .interpretive}"
  IO.println s!"  - empirical              : {countTier .empirical}"
  IO.println "------------------------------------------------------------------"
  IO.println s!"Pinned Sefaria passages    : {Primary.PinnedTexts.pinnedPassages.length} (Hebrew/Aramaic + English)"
  IO.println s!"Book citation audit items  : {Primary.PinnedTexts.auditFindings.length}"
  IO.println s!"Applicable mitzvot encoded : {Primary.ApplicableMitzvot271.positiveMitzvot.length} pos + {Primary.ApplicableMitzvot271.negativeMitzvot.length} neg = {Primary.ApplicableMitzvot271.allApplicableMitzvot.length}"
  IO.println s!"Exile-suspension symmetry  : 248 - 77 = {248 - Primary.ApplicableMitzvot271.positiveMitzvot.length}, 365 - 194 = {365 - Primary.ApplicableMitzvot271.negativeMitzvot.length}"
  IO.println s!"Rambam Guide II Props      : {Philosophy.Rambam26Propositions.allProps26.length} (25 demonstrated + 1 provisional)"
  IO.println s!"Rambam 13 Principles       : {Part2.TheodicyAndPractice.allPrinciples.length}"
  IO.println s!"Noahide Laws (Sanh. 56a)   : {Appendix.ScienceAndTradition.allNoahideLaws.length}"
  IO.println "------------------------------------------------------------------"
  IO.println s!"Bava Kamma 25a (R. Tarfon) : {repr (Sugyot.BavaKamma25a.evaluateKVC Sugyot.BavaKamma25a.tarfonMetaRule Sugyot.BavaKamma25a.kerenPrivateCase)}"
  IO.println s!"Bava Kamma 25a (Sages)     : {repr (Sugyot.BavaKamma25a.evaluateKVC Sugyot.BavaKamma25a.sagesMetaRule Sugyot.BavaKamma25a.kerenPrivateCase)}"
  IO.println s!"Bava Metzia 59b (Akhnai)   : majority={repr (Sugyot.BavaMetzia59b.courtVerdict Sugyot.BavaMetzia59b.yavneAkhnaiVotes Sugyot.BavaMetzia59b.allMiraclesForEliezer)} (oracle-independent)"
  IO.println s!"Rosh Hashanah 25a Molad    : {Part1.EvidenceAndSinai.moladChalakim} / {Part1.EvidenceAndSinai.chalakimPerDay} days"
  IO.println s!"Berakhot 32b stars         : {Part1.EvidenceAndSinai.berakhotStarCount}"
  IO.println "=================================================================="
