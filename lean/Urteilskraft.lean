/-
  Urteilskraft.lean — Bestimmende und reflectirende Urtheilskraft
  Determining and reflective judgment

  Kritik der Urtheilskraft für künstliche Intelligenz / Critique of Judgment for AI
  Lean 4 core only (no Mathlib). No sorry, no axiom.
-/

namespace KU.Urteilskraft

/--
  Bestimmende Urtheilskraft: das Allgemeine (die Regel) ist gegeben; das Besondere
  wird darunter subsumirt (AA V 179:19–21). Die Regel allgemein ist ein Parameter,
  der vor dem Fall feststeht.
  ---
  Determining judgment: the universal (the rule) is given; the particular is
  subsumed under it (AA V 179:19–21). The rule allgemein is a parameter fixed
  before the case.
-/
def determining {P : Type} (allgemein : P → Prop) (besonderes : P) : Prop :=
  allgemein besonderes

/-- Die Subsumtion hängt nur davon ab, ob der Fall unter die gegebene Regel fällt.
The subsumption depends only on whether the case falls under the given rule. -/
theorem determining_applies_given_rule {P : Type} (regel : P → Prop) (x : P) :
    determining regel x ↔ regel x := Iff.rfl

/--
  Eine geschlossene bestimmende Nachschlagetafel: eine endliche Liste von Paaren
  (Fall, Allgemeines), die vorgelegt ist, bevor ein Fall beurtheilt wird.
  ---
  A closed determining lookup table: a finite list of pairs (case, universal),
  laid down before any case is judged.
-/
structure LookupTable (P U : Type) where
  entries : List (P × U)

/-- Nachschlagen in der Tafel: das erste passende Paar entscheidet. / Lookup in the table: the first matching pair decides. -/
def LookupTable.lookup {P U : Type} [DecidableEq P] (t : LookupTable P U) (x : P) : Option U :=
  go x t.entries
where
  go (x : P) : List (P × U) → Option U
    | [] => none
    | (k, v) :: rest => if k = x then some v else go x rest

/--
  Reflectirende Urtheilskraft: nur das Besondere ist gegeben, wozu das Allgemeine
  gefunden werden soll (AA V 179:24–26). sucht ist das Verfahren, das zum gegebenen
  Besonderen ein Allgemeines vorschlägt; regulativ drückt aus, daß das leitende
  Princip nur zum Reflectiren, nicht zum Bestimmen dient (AA V 180:25–30). Die
  Bedingungen stehen als Felder, damit sie geprüft und bestritten werden können (R5).
  ---
  Reflective judgment: only the particular is given, for which the universal is to be
  found (AA V 179:24–26). sucht is the procedure that proposes a universal for the
  given particular; regulativ expresses that the guiding principle serves only for
  reflecting, not for determining (AA V 180:25–30). The conditions are fields so that
  they can be inspected and contested (R5).
-/
structure Reflective (P U : Type) where
  sucht : P → Option U
  regulativ : Bool
  regulativ_nur : regulativ = true

/--
  Brücke (Hypothese, R5): Eine reflectirende Urtheilskraft ist auf eine geschlossene
  Tafel zurückgeführt, wenn ihr Verfahren auf jedem Fall dasselbe liefert wie das
  Nachschlagen in einer Tafel, die vor dem Fall feststeht.
  ---
  Bridge (hypothesis, R5): a reflective judgment is reduced to a closed table if its
  procedure returns, on every case, the same as lookup in a table fixed before the case.
-/
def ReducedToTable {P U : Type} [DecidableEq P] (r : Reflective P U)
    (t : LookupTable P U) : Prop :=
  ∀ x, r.sucht x = t.lookup x

/-- Hilfssatz: jede Antwort des Nachschlagens ist ein Eintrag der Tafel.
Lemma: every lookup answer is an entry of the table. -/
theorem lookup_go_mem {P U : Type} [DecidableEq P] (x : P) (u : U) :
    ∀ l : List (P × U), LookupTable.lookup.go x l = some u → ∃ k, (k, u) ∈ l := by
  intro l
  induction l with
  | nil => intro hy; simp [LookupTable.lookup.go] at hy
  | cons hd tl ih =>
    intro hy
    obtain ⟨k, v⟩ := hd
    simp only [LookupTable.lookup.go] at hy
    by_cases hk : k = x
    · simp [hk] at hy
      exact ⟨k, by simp [hy]⟩
    · simp [hk] at hy
      obtain ⟨k', hk'⟩ := ih hy
      exact ⟨k', List.mem_cons_of_mem _ hk'⟩

/--
  Wer auf eine geschlossene Tafel zurückgeführt ist, hat sein Allgemeines im Voraus:
  jede Antwort, die das Verfahren giebt, steht schon als Eintrag in der Tafel, die
  vor dem Fall vorgelegt war. Das ist der Sinn von „weil sie sonst bestimmende
  Urtheilskraft sein würde“ (AA V 180:12–13): das Allgemeine wäre dann anderwärts
  hergenommen, nicht erst zu dem Besonderen gefunden.
  ---
  Whoever is reduced to a closed table has its universal in advance: every answer the
  procedure gives already stands as an entry in the table laid down before the case.
  This is the sense of "because otherwise it would be determining judgment"
  (own translation; AA V 180:12–13): the universal would then be taken from elsewhere,
  not first found for the particular.
-/
theorem reduced_answer_is_preset {P U : Type} [DecidableEq P]
    (r : Reflective P U) (t : LookupTable P U) (h : ReducedToTable r t)
    (x : P) (u : U) (hx : r.sucht x = some u) :
    ∃ k, (k, u) ∈ t.entries := by
  rw [h x] at hx
  exact lookup_go_mem x u t.entries hx

/--
  Grenze der Tafel: Ein reflectirendes Verfahren, das auf n + 1 Fällen lauter
  verschiedene Antworten giebt, kann nicht auf eine Tafel mit nur n Einträgen
  zurückgeführt werden. Eine geschlossene Tafel ist durch die Allgemeinheiten
  erschöpft, die in ihr schon stehen; ein Verfahren, das zu neuen Fällen neue
  Allgemeinheiten findet, ist es nicht.
  ---
  Limit of the table: a reflective procedure that gives pairwise different answers on
  n + 1 cases cannot be reduced to a table with only n entries. A closed table is
  exhausted by the universals already written in it; a procedure that finds new
  universals for new cases is not.
-/
theorem not_reduced_of_more_answers {P U : Type} [DecidableEq P] [DecidableEq U]
    (r : Reflective P U) (t : LookupTable P U)
    (xs : List P)
    (_hdef : ∀ x ∈ xs, (r.sucht x).isSome)
    (hdistinct : (xs.filterMap r.sucht).Nodup)
    (hmore : t.entries.length < (xs.filterMap r.sucht).length) :
    ¬ ReducedToTable r t := by
  intro h
  have heq : xs.filterMap r.sucht = xs.filterMap t.lookup := by
    have : r.sucht = t.lookup := funext h
    rw [this]
  rw [heq] at hdistinct hmore
  have sub : ∀ u ∈ xs.filterMap t.lookup, u ∈ t.entries.map Prod.snd := by
    intro u hu
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hu
    have key : ∀ (l : List (P × U)) (y : P),
        LookupTable.lookup.go y l = some u → u ∈ l.map Prod.snd := by
      intro l
      induction l with
      | nil => intro y hy; simp [LookupTable.lookup.go] at hy
      | cons hd tl ih =>
        intro y hy
        obtain ⟨k, v⟩ := hd
        simp only [LookupTable.lookup.go] at hy
        by_cases hk : k = y
        · simp [hk] at hy; simp [hy]
        · simp [hk] at hy; exact List.mem_cons_of_mem _ (ih y hy)
    exact key t.entries x hx
  have hle : (xs.filterMap t.lookup).length ≤ (t.entries.map Prod.snd).length :=
    hdistinct.length_le_of_subset sub
  rw [List.length_map] at hle
  exact absurd hle (Nat.not_le.mpr hmore)

#print axioms reduced_answer_is_preset
#print axioms not_reduced_of_more_answers

end KU.Urteilskraft
