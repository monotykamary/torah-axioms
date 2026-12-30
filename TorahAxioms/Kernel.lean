/-!
# TorahAxioms.Kernel

Shared metadata, citation, and epistemic-classification kernel inspired by
`Solarity-AI/torah-in-lean` (`Reading` / `Tension`).

Design ethos:
- **Charitable & illuminating:** Formalize the genuine truths, ethical structures,
  halakhic invariants, and logical architectures within *The Indisputable Truth*,
  cross-referenced with the Written Torah, Mishnah/Talmud, and classical commentaries.
- **Honest about epistemic status:** Tag whether each claim is a pure deductive
  theorem, a halakhic/legal invariant, an ethical/decision-theoretic model, an
  interpretive synthesis, or rests on empirical/historical premises.
- **Hold multiple traditional readings respectfully side by side** (*machloket*)
  rather than forcing a polemical verdict.
-/

namespace TorahAxioms

/-- Origin corpus for a cross-reference citation. -/
inductive SourceKind where
  | book       -- *The Indisputable Truth* (Emet Press, Jan 2024 PDF)
  | torah      -- Written Torah / Tanakh
  | talmud     -- Mishnah / Babylonian or Jerusalem Talmud
  | midrash    -- Classical Midrash (Rabbah, Tanchuma, etc.)
  | commentary -- Classical Jewish philosophy / halakha (Rambam, Ramban, Rashi, Kuzari, Ramchal)
  deriving DecidableEq, Repr

/-- Epistemic category of a formalized truth or argument. -/
inductive EpistemicTier where
  | deductive    -- Holds strictly by logic/math from stated axioms
  | halakhic     -- Legal/normative structure from Torah & Talmud
  | ethical      -- Teleological, character (*mussar*), or decision-theoretic truth
  | interpretive -- Hermeneutic / harmonizing reading (*PaRDeS*, *Okimta*, Two Clocks)
  | empirical    -- Depends on external historical, scientific, or textual-transmission premises
  deriving DecidableEq, Repr

/-- A pinned reference linking the book, Torah, Talmud, and classical commentaries. -/
structure Citation where
  kind : SourceKind
  ref  : String
  note : String
  deriving DecidableEq, Repr

/-- A catalog entry documenting a formalized claim alongside its cross-references. -/
structure Entry where
  id        : String
  title     : String
  bookPages : String
  tier      : EpistemicTier
  summary   : String
  sources   : List Citation
  deriving Repr

/-- A classical *machloket* (principled disagreement) holding two valid readings side by side. -/
structure Machloket (α : Type) where
  topic      : String
  authorityA : String
  readingA   : α
  authorityB : String
  readingB   : α
  source     : Citation
  deriving Repr

/-- Every catalog entry must cite at least one source. -/
def Entry.wellCited (e : Entry) : Bool :=
  !e.sources.isEmpty

/-- Verify an entire module's catalog is non-empty and every entry is cited. -/
def catalogWellCited (entries : List Entry) : Bool :=
  !entries.isEmpty && entries.all Entry.wellCited

end TorahAxioms
