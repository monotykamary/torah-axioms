/-!
# Part 2: The Talmudic Inference Engine

Formalizes four core formal reasoning mechanisms that persist across
the Mishnah and Talmud—demonstrating why Talmudic legal dialectic is
genuinely rich for Lean verification:

1. **Kal va-Chomer (*A Fortiori*) + the *Dayo* Principle** (Bava Kamma 25a)
2. **Okimta (Domain-Narrowing Consistency Proofs)** (standard *sugya* engine)
3. **Rov (Majority) vs. Chazakah (Default) vs. Kavu'a (Fixed 50/50) & Sfek Sfeika**
   (Ketubot 15a; Chullin 11a)
4. **Bitul b'Shishim (Nullification in 60 Parts) + *Ein Mevatlin* Guard**
   (Chullin 98a)
-/

namespace TorahAxioms.Talmud

/-! ## 1. Kal va-Chomer (*A Fortiori*) + *Dayo* (Bava Kamma 25a) -/

/-- Liability tiers in Talmudic tort law (Mishnah Bava Kamma 2:5). -/
inductive Liability where
  | exempt  -- 0 (Patur)
  | half    -- 1 (Chatzi Nezek)
  | full    -- 2 (Nezek Shalem)
  deriving DecidableEq, Repr

def Liability.rank : Liability → Nat
  | .exempt => 0
  | .half   => 1
  | .full   => 2

/-- Two tort categories and two domains from Bava Kamma 25a. -/
inductive Tort where | shenRegel | keren deriving DecidableEq, Repr
inductive Domain where | publicDom | privateDom deriving DecidableEq, Repr

/-- Known scriptural baseline liabilities before deriving `(keren, privateDom)`. -/
def baseLiability : Tort → Domain → Option Liability
  | .shenRegel, .publicDom  => some .exempt -- Tooth/Foot exempt in public domain
  | .shenRegel, .privateDom => some .full   -- Tooth/Foot pays full in private domain
  | .keren,     .publicDom  => some .half   -- Horn pays half in public domain
  | .keren,     .privateDom => none         -- Target case to derive!

/--
**Kal va-Chomer (Unbounded — Rabbi Tarfon's reading):**
In public domain, `Keren` (`half = 1`) is stricter than `ShenRegel` (`exempt = 0`).
Since `ShenRegel` pays `full` in private domain, R. Tarfon concludes `Keren`
pays at least `full` in private domain.
-/
def tarfonDerive (sourceInTargetDomain : Liability) : Liability :=
  sourceInTargetDomain

/--
**Kal va-Chomer with *Dayo* ("It is sufficient" — Sages' reading, BK 25a):**
The derived liability for the target case CANNOT exceed the source premise's
liability (`keren` in public domain = `half`), capping the conclusion at `min`.
-/
def dayoCap (targetFromLight : Liability) (heavyInLightDomain : Liability) : Liability :=
  if targetFromLight.rank ≤ heavyInLightDomain.rank then targetFromLight else heavyInLightDomain

/--
**Theorem (`dayo_prevents_escalation`):**
Under the Sages' *Dayo* principle, a *Kal va-Chomer* derivation never yields a
liability strictly greater than the premise from which the stringency was imported.
-/
theorem dayo_prevents_escalation (targetFromLight heavyInLightDomain : Liability) :
    (dayoCap targetFromLight heavyInLightDomain).rank ≤ heavyInLightDomain.rank := by
  unfold dayoCap
  split
  · assumption
  · exact Nat.le_refl _

/--
**Theorem (`tarfon_vs_sages_split`):**
Pinpoints the exact formal divergence in Bava Kamma 25a:
R. Tarfon derives `full` damages for Horn in private domain, whereas the Sages'
*Dayo* rule strictly caps it at `half` damages.
-/
theorem tarfon_vs_sages_split :
    tarfonDerive .full = .full ∧
    dayoCap .full .half = .half ∧
    tarfonDerive .full ≠ dayoCap .full .half := by
  decide


/-! ## 2. *Okimta* (Domain-Narrowing Consistency Proofs) -/

/--
**Theorem (`naive_contradiction`):**
If two authoritative sources assign incompatible verdicts `v₁ ≠ v₂` across
the *entire* non-empty domain `D`, the system is inconsistent (`False`).
-/
theorem naive_contradiction {D Verdict : Type} [Nonempty D]
    {v₁ v₂ : Verdict} (hne : v₁ ≠ v₂)
    (H : D → Verdict)
    (hSourceA : ∀ x : D, H x = v₁)
    (hSourceB : ∀ x : D, H x = v₂) : False := by
  let ⟨x₀⟩ := ‹Nonempty D›
  have h1 := hSourceA x₀
  have h2 := hSourceB x₀
  exact hne (h1.symm.trans h2)

/--
**Theorem (`okimta_restores_consistency`):**
Given any decidable domain-split predicate `P : D → Prop` (an *Okimta*),
there exists a single unified halakhic rule `H : D → Verdict` that satisfies
Source A on `{x | P x}` and Source B on `{x | ¬ P x}` simultaneously.
-/
theorem okimta_restores_consistency {D Verdict : Type}
    (P : D → Prop) [DecidablePred P] (v₁ v₂ : Verdict) :
    ∃ H : D → Verdict,
      (∀ x, P x → H x = v₁) ∧
      (∀ x, ¬ P x → H x = v₂) := by
  refine ⟨fun x => if P x then v₁ else v₂, ?_, ?_⟩
  · intro x hx; simp [hx]
  · intro x hx; simp [hx]


/-! ## 3. *Rov*, *Chazakah*, *Kavu'a*, and *Sfek Sfeika* (Ketubot 15a; Chullin 11a) -/

inductive Status where | permitted | forbidden deriving DecidableEq, Repr
inductive Origin where
  | parush  -- Found separated from its source (follows majority / Rov)
  | kavua   -- Encountered in its fixed place (treated as 50/50)
  deriving DecidableEq, Repr

/-- Law tier determines how a 50/50 doubt is resolved. -/
inductive LawTier where
  | deOraita   -- Biblical: doubt resolves strictly (`forbidden`)
  | deRabanan  -- Rabbinic: doubt resolves leniently (`permitted`)
  deriving DecidableEq, Repr

/-- Resolve a pure 50/50 doubt by law tier. -/
def resolveDoubt : LawTier → Status
  | .deOraita  => .forbidden
  | .deRabanan => .permitted

/--
Talmudic decision procedure for the classic *Nine Kosher Shops* problem
(Ketubot 15a; Chullin 11a):
- If `origin = .kavua` (fixed in place), majority is neutralized → 50/50 doubt!
- If `origin = .parush` (separated) and strict majority exists (`k ≠ t`),
  **Rov overrides Chazakah** (prior status quo)!
- If counts are tied (`k = t`), fall back to **Chazakah** (if known), else doubt.
-/
def adjudicate (kosherShops nonKosherShops : Nat) (origin : Origin)
    (chazakah : Option Status) (tier : LawTier) : Status :=
  match origin with
  | .kavua => resolveDoubt tier
  | .parush =>
    if kosherShops > nonKosherShops then .permitted
    else if nonKosherShops > kosherShops then .forbidden
    else match chazakah with
      | some s => s
      | none   => resolveDoubt tier

/--
**Theorem (`rov_overrides_chazakah` — Chullin 11a):**
When separated (`parush`), a majority of kosher shops permits the meat
*even if* prior default status (`chazakah`) was `forbidden`.
-/
theorem rov_overrides_chazakah (k t : Nat) (h : k > t) (tier : LawTier) :
    adjudicate k t .parush (some .forbidden) tier = .permitted := by
  simp [adjudicate, h]

/--
**Theorem (`kavua_neutralizes_rov` — Ketubot 15a):**
"Kol kavu'a k'mechtzah al mechtzah dami": even with `999` kosher shops and `1`
non-kosher shop, buying in-place (`kavua`) under Biblical law rules `forbidden`!
-/
theorem kavua_neutralizes_rov (k t : Nat) (ch : Option Status) :
    adjudicate k t .kavua ch .deOraita = .forbidden := by
  rfl

/-- Concrete sanity check on the classic 9-vs-1 butcher shops case. -/
theorem nine_shops_contrast :
    adjudicate 9 1 .parush none .deOraita = .permitted ∧
    adjudicate 9 1 .kavua  none .deOraita = .forbidden := by
  decide

/--
**Sfek Sfeika (Compound Doubt):**
If an item is forbidden ONLY when *both* independent binary conditions `c1` and `c2`
fail (`c1 = false ∧ c2 = false`), then out of the 4 equally-weighted doubt states,
3 are permitted and only 1 is forbidden (`3 > 1` → permitted even for Biblical law).
-/
def sfekSfeikaPermitted (c1 c2 : Bool) : Bool :=
  c1 || c2

theorem sfek_sfeika_three_of_four_permitted :
    let outcomes := [(true, true), (true, false), (false, true), (false, false)]
    let permittedCount := (outcomes.filter (fun p => sfekSfeikaPermitted p.1 p.2)).length
    let forbiddenCount := (outcomes.filter (fun p => !sfekSfeikaPermitted p.1 p.2)).length
    permittedCount = 3 ∧ forbiddenCount = 1 ∧ permittedCount > forbiddenCount := by
  decide


/-! ## 4. *Bitul b'Shishim* (Nullification in 60 Parts — Chullin 98a) -/

/--
A non-kosher volume `f` mixed into kosher volume `k` is legally nullified iff:
1. It was NOT done intentionally (*ein mevatlin issur l'chatchilah*), AND
2. There is at least 60× as much kosher volume as forbidden volume (`k ≥ 60 * f`).
-/
def isNullified (kosherVol forbiddenVol : Nat) (intentional : Bool) : Prop :=
  intentional = false ∧ kosherVol ≥ 60 * forbiddenVol

/-- Adding extra kosher food accidentally preserves nullification. -/
theorem bitul_monotonic (k f extra : Nat)
    (h : isNullified k f false) :
    isNullified (k + extra) f false := by
  rcases h with ⟨_, hge⟩
  exact ⟨rfl, by omega⟩

/-- Nullification implies forbidden substance is at most 1/61 of total volume. -/
theorem bitul_total_volume_bound (k f : Nat) (h : isNullified k f false) :
    61 * f ≤ k + f := by
  rcases h with ⟨_, hge⟩
  omega

/--
**Guard Theorem (*Ein Mevatlin Issur L'Chatchilah*):**
Intentional dilution is NEVER nullified, even if you pour in 1,000,000× kosher food.
-/
theorem intentional_dilution_never_nullified (k f : Nat) :
    ¬ isNullified k f true := by
  intro ⟨hfalse, _⟩
  exact Bool.noConfusion hfalse

end TorahAxioms.Talmud
