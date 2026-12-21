# lean/ — Die Argumente der Kritik der Urtheilskraft in Lean 4

*lean/ — The arguments of the Critique of Judgment in Lean 4*

## 1. Inhalt

| Datei | Inhalt |
|---|---|
| [Urteilskraft.lean](Urteilskraft.lean) | Bestimmende Urtheilskraft als Function mit gegebener Regel; geschlossene Nachschlagetafel `LookupTable`; reflectirende Urtheilskraft `Reflective`; Brücke `ReducedToTable`; Sätze `reduced_answer_is_preset` und `not_reduced_of_more_answers` |
| [Aesthetik.lean](Aesthetik.lean) | Die vier Momente `Disinterested`, `SubjectiveUniversal`, `PurposivenessWithoutPurpose`, `ExemplaryNecessity`; `JudgmentOfTaste`; `ConceptProof`; `taste_not_concept_proof`; Bewerthungszahl `RewardScore` mit Brücke `ScoreIsDeterminateRubric`; `score_not_taste`; Mathematisch-Erhabenes `AestheticBound`, `no_bound_exhausts` |
| [Teleologie.lean](Teleologie.lean) | `Naturzweck` und `Artifact`, `Wechselseitig`; Modelle `uhr` und `organismus`; Antinomie: `ConstitutiveClaim`, `RegulativeMaxim`; modelltheoretische Vereinbarkeit `InquiryDomain`, `InquiryPolicy`, `SatisfiesMaxim`, `JointRegulativeModel`, Unverträglichkeit `constitutive_all_und_non_mechanical_unvertraeglich`; Sperre gegen die Physikotheologie `kein_sprung_vom_regulativen` |
| [KU.lean](KU.lean) | Hauptmodul, der die drei Dateien einbindet |

Alle Dateien sind reines Lean 4 (Kern, ohne Mathlib). Es giebt kein `sorry` und keine eigene `axiom`-Erklärung. Die Brücken zwischen dem Kantischen Begriff und dem Modell stehen als Felder von Strukturen oder als Parameter von Sätzen, damit sie geprüft und bestritten werden können (R5). Die Erläuterungen stehen zweisprachig in den Capiteln: [Vorrede § 7](../00-vorrede/vorrede.md), [Ästhetik §§ 8–9](../01-aesthetik/aesthetik.md), [Teleologie §§ 7–8](../02-teleologie/teleologie.md).

## 2. Prüfung

Mit Lean 4.37.1, vom Stammverzeichniß des Repositoriums aus:

```sh
cd lean
for f in Urteilskraft Aesthetik Teleologie; do lean "$f.lean" || echo "FAIL $f"; lean -o "$f.olean" "$f.lean"; done
LEAN_PATH=. lean KU.lean || echo "FAIL KU"
grep -n -w -E 'sorry|axiom' *.lean   # nur Erwähnungen in Bemerkungen dürfen erscheinen
rm -f *.olean
```

`KU.lean` bindet die anderen Module ein und braucht darum deren übersetzte `.olean`-Dateien im Suchpfad; die einzelnen Dateien lassen sich unmittelbar mit `lean Datei.lean` prüfen. Die Ausgabe `#print axioms` nennt nur die drei logischen Grundsätze, die Lean selbst mitbringt (`propext`, `Classical.choice`, `Quot.sound`), oder gar keine; diese sind keine eingeschmuggelten Behauptungen über die Urtheilskraft.

Grenze: Lean prüft, ob ein Satz aus seinen Voraussetzungen folgt, nicht ob die Voraussetzungen den Kantischen Begriff richtig wiedergeben. Wo ein Satz schwach ist, ist es in den Capiteln gesagt; die frühere Definition von `RegulativVereinbar` als `True` ist durch eine modelltheoretische Bestimmung ersetzt: `RegulativVereinbar a b` heißt nun, daß es eine Nachforschungspolitik giebt, die über jedem Bereich der Nachforschung beide regulativen Maximen erfüllt, und `JointRegulativeModel` ist der Zeuge; die constitutiven Behauptungen `ConstitutiveAllMechanical` und `ConstitutiveNonMechanical` sind dagegen als unverträglich bewiesen (Teleologie § 7).

---

## 1. Contents

| File | Content |
|---|---|
| [Urteilskraft.lean](Urteilskraft.lean) | Determining judgment as a function with a given rule; closed lookup table `LookupTable`; reflective judgment `Reflective`; bridge `ReducedToTable`; theorems `reduced_answer_is_preset` and `not_reduced_of_more_answers` |
| [Aesthetik.lean](Aesthetik.lean) | The four moments `Disinterested`, `SubjectiveUniversal`, `PurposivenessWithoutPurpose`, `ExemplaryNecessity`; `JudgmentOfTaste`; `ConceptProof`; `taste_not_concept_proof`; score `RewardScore` with bridge `ScoreIsDeterminateRubric`; `score_not_taste`; mathematical sublime `AestheticBound`, `no_bound_exhausts` |
| [Teleologie.lean](Teleologie.lean) | `Naturzweck` and `Artifact`, `Wechselseitig`; models `uhr` and `organismus`; antinomy: `ConstitutiveClaim`, `RegulativeMaxim`; block against physico-theology `kein_sprung_vom_regulativen` |
| [KU.lean](KU.lean) | Master module importing the three files |

All files are pure Lean 4 (core, without Mathlib). There is no `sorry` and no user `axiom` declaration. The bridges between the Kantian concept and the model stand as fields of structures or as parameters of theorems, so that they can be inspected and disputed (R5). The explanations are given bilingually in the chapters: [Preface § 7](../00-vorrede/vorrede.md), [Aesthetic §§ 8–9](../01-aesthetik/aesthetik.md), [Teleology §§ 7–8](../02-teleologie/teleologie.md).

## 2. Verification

With Lean 4.37.1, from the repository root, run the commands shown above. `KU.lean` imports the other modules and therefore needs their compiled `.olean` files on the search path; the individual files can be checked directly with `lean File.lean`. The `#print axioms` output names only the three logical principles Lean itself brings (`propext`, `Classical.choice`, `Quot.sound`), or none; these are not smuggled claims about judgment.

Limit: Lean checks whether a theorem follows from its premises, not whether the premises correctly render the Kantian concept. Where a theorem is weak, the chapters say so; the earlier definition of `RegulativVereinbar` as `True` has been replaced by a model-theoretic determination: `RegulativVereinbar a b` now means that there is an inquiry policy that satisfies both regulative maxims over every domain of inquiry, and `JointRegulativeModel` is the witness; the constitutive claims `ConstitutiveAllMechanical` and `ConstitutiveNonMechanical`, by contrast, are proved incompatible (Teleology § 7).
