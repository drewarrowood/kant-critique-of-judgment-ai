/-
  Teleologie.lean — Kritik der teleologischen Urtheilskraft
  Critique of Teleological Judgment

  Lean 4 core only (no Mathlib). No sorry, no axiom.
-/

namespace KU.Teleologie

/- ## Naturzweck und Kunstproduct / Natural purpose and artifact -/

/--
  Ein Erzeugniß, beschrieben durch die Abhängigkeit seiner Theile.
  hervorgebracht i j heißt: Theil i bringt Theil j der Form nach hervor.
  urheberVonAussen heißt: die hervorbringende Ursache der Form liegt außer dem Dinge
  (AA V 374:11–14, von der Uhr).
  ---
  A product described by the dependence of its parts. hervorgebracht i j means: part i
  produces part j as to its form. urheberVonAussen means: the producing cause of the form
  lies outside the thing (AA V 374:11–14, of the watch).
-/
structure Erzeugniss where
  theile : Nat
  hervorgebracht : Fin theile → Fin theile → Bool
  urheberVonAussen : Bool

/--
  Wechselseitige Hervorbringung: zu jedem Theil giebt es einen anderen, der ihn
  hervorbringt, und er bringt selbst einen anderen hervor. Das ist die zweite Bedingung
  des Naturzwecks: die Theile sind „von einander wechselseitig Ursache und Wirkung ihrer
  Form“ (AA V 373:18–19).
  ---
  Reciprocal production: for every part there is another that produces it, and it itself
  produces another. This is the second condition of the natural purpose: the parts are
  reciprocally cause and effect of their form (own translation; AA V 373:18–19).
-/
def Wechselseitig (e : Erzeugniss) : Prop :=
  ∀ j : Fin e.theile,
    (∃ i : Fin e.theile, i ≠ j ∧ e.hervorgebracht i j = true) ∧
    (∃ k : Fin e.theile, k ≠ j ∧ e.hervorgebracht j k = true)

/--
  Naturzweck: ein Erzeugniß, dessen Theile einander wechselseitig hervorbringen und
  dessen Form nicht von einem äußeren Urheber herrührt. Beide Bedingungen sind Felder (R5).
  ---
  Natural purpose: a product whose parts reciprocally produce one another and whose form
  does not come from an external author. Both conditions are fields (R5).
-/
structure Naturzweck where
  ding : Erzeugniss
  wechselseitig : Wechselseitig ding
  nichtVonAussen : ding.urheberVonAussen = false

/--
  Kunstproduct (Artifact): ein Erzeugniß, dessen hervorbringende Ursache außer ihm in
  einem Wesen liegt, „welches nach Ideen eines durch seine Causalität möglichen Ganzen
  wirken kann“ (AA V 374:12–14). In der Uhr ist „nicht ein Rad die wirkende Ursache der
  Hervorbringung des andern“ (AA V 374:09–10).
  ---
  Artifact: a product whose producing cause lies outside it in a being capable of acting
  according to ideas of a whole possible through its causality (own translation;
  AA V 374:12–14). In a watch one wheel is not the efficient cause of the production of
  another (own translation; AA V 374:09–10).
-/
structure Artifact where
  ding : Erzeugniss
  vonAussen : ding.urheberVonAussen = true

/--
  Ein Kunstproduct ist, sofern die Ursache seiner Form außer ihm liegt, kein Naturzweck.
  ---
  An artifact, insofar as the cause of its form lies outside it, is not a natural purpose.
-/
theorem artifact_not_naturzweck (a : Artifact) (n : Naturzweck) (same : n.ding = a.ding) :
    False := by
  have h1 := n.nichtVonAussen
  have h2 := a.vonAussen
  rw [same] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/--
  Die Uhr als Modell: drei Räder, von denen keines das andere hervorbringt; der Urheber
  liegt außer ihr. Das Modell erfüllt die Bedingung des Kunstproducts.
  ---
  The watch as a model: three wheels, none of which produces another; the author lies
  outside it. The model satisfies the condition of the artifact.
-/
def uhr : Erzeugniss :=
  { theile := 3, hervorgebracht := fun _ _ => false, urheberVonAussen := true }

example : Artifact := { ding := uhr, vonAussen := rfl }

/-- Die Uhr ist nicht wechselseitig hervorbringend. / The watch is not reciprocally producing. -/
theorem uhr_nicht_wechselseitig : ¬ Wechselseitig uhr := by
  intro h
  obtain ⟨⟨i, _, hi⟩, _⟩ := h ⟨0, by decide⟩
  exact Bool.noConfusion hi

/--
  Ein organisirtes Modell: drei Theile, jeder vom nächsten im Kreise hervorgebracht und
  jeden nächsten hervorbringend; kein äußerer Urheber der Form. Es erfüllt beide
  Bedingungen des Naturzwecks. Das Modell beweist nicht, daß es solche Wesen giebt; es
  zeigt nur, daß die Bedingungen erfüllbar sind.
  ---
  An organized model: three parts, each produced by the next in the circle and producing
  the next; no external author of the form. It satisfies both conditions of the natural
  purpose. The model does not prove that such beings exist; it only shows that the
  conditions are satisfiable.
-/
def organismus : Erzeugniss :=
  { theile := 3
    hervorgebracht := fun i j => i.val == (j.val + 1) % 3
    urheberVonAussen := false }

theorem organismus_wechselseitig : Wechselseitig organismus := by
  intro j
  have hj := j.isLt
  have h3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by change j.val < 3 at hj; omega
  rcases h3 with h | h | h
  · refine ⟨⟨⟨1, by decide⟩, ?_, ?_⟩, ⟨⟨2, by decide⟩, ?_, ?_⟩⟩ <;> (simp [organismus, h] <;> omega)
  · refine ⟨⟨⟨2, by decide⟩, ?_, ?_⟩, ⟨⟨0, by decide⟩, ?_, ?_⟩⟩ <;> (simp [organismus, h] <;> omega)
  · refine ⟨⟨⟨0, by decide⟩, ?_, ?_⟩, ⟨⟨1, by decide⟩, ?_, ?_⟩⟩ <;> (simp [organismus, h] <;> omega)

example : Naturzweck :=
  { ding := organismus, wechselseitig := organismus_wechselseitig, nichtVonAussen := rfl }

/- ## Die Antinomie der teleologischen Urtheilskraft / The antinomy of teleological judgment -/

/-- Die zwei Maximen: Mechanism und Teleologie. / The two maxims: mechanism and teleology. -/
inductive Maxim where
  | mechanism
  | teleologie
  deriving DecidableEq, Repr

/-- Der Gebrauch einer Maxime: constitutiv (bestimmend) oder regulativ (leitend). -/
inductive Gebrauch where
  | constitutiv
  | regulativ
  deriving DecidableEq, Repr

/--
  ConstitutiveClaim: die Behauptung, wie die Natur an sich sei. Sie sagt von einer
  Maxime, daß sie die Erzeugung der Dinge selbst bestimme.
  ---
  ConstitutiveClaim: the assertion of how nature is in itself. It says of a maxim that it
  determines the production of things themselves.
-/
structure ConstitutiveClaim where
  maxim : Maxim

/--
  RegulativeMaxim: eine Maxime, die nur die Nachforschung leitet und nichts über die
  Natur an sich behauptet (AA V 375:38–41).
  ---
  RegulativeMaxim: a maxim that only guides investigation and asserts nothing about
  nature in itself (AA V 375:38–41).
-/
structure RegulativeMaxim where
  maxim : Maxim

/--
  Widerstreit constitutiver Behauptungen: Mechanism und Teleologie, beide als Aussagen
  über die Natur an sich genommen, können nicht beide gelten; die eine leitet alles aus
  bloß bewegender Ursache ab, die andere aus Absicht. Der Widerstreit ist als Hypothese
  formulirt (R5), nicht als Axiom gesetzt.
  ---
  Conflict of constitutive claims: mechanism and teleology, both taken as statements about
  nature in itself, cannot both hold; the one derives everything from merely moving causes,
  the other from design. The conflict is formulated as a hypothesis (R5), not posited as
  an axiom.
-/
def ConstitutiverWiderstreit (a b : ConstitutiveClaim) : Prop := a.maxim ≠ b.maxim

theorem mechanismus_und_teleologie_constitutiv_widerstreiten :
    ConstitutiverWiderstreit ⟨.mechanism⟩ ⟨.teleologie⟩ := by
  intro h
  exact Maxim.noConfusion h

/--
  Vereinbarkeit regulativer Maximen: Zwei Maximen, die nur leiten, behaupten nichts, was
  einander ausschließen könnte. Sie sind vereinbar, weil keine von beiden sagt, wie die
  Natur an sich sei.
  ---
  Compatibility of regulative maxims: two maxims that only guide assert nothing that could
  exclude one another. They are compatible because neither says how nature is in itself.
-/
def RegulativVereinbar (_a _b : RegulativeMaxim) : Prop := True

theorem mechanismus_und_teleologie_regulativ_vereinbar :
    RegulativVereinbar ⟨.mechanism⟩ ⟨.teleologie⟩ := trivial

/--
  Der Gebrauch entscheidet: dieselbe Maxime kann als regulative gebraucht werden, ohne
  in den constitutiven Widerstreit zu treten. Wer die Antinomie auflöst, ändert nicht
  den Inhalt der Maximen, sondern ihren Gebrauch (AA V 360:36–361:05).
  ---
  The use decides: the same maxim can be used regulatively without entering the
  constitutive conflict. Whoever resolves the antinomy changes not the content of the
  maxims but their use (AA V 360:36–361:05).
-/
structure Maximengebrauch where
  maxim : Maxim
  gebrauch : Gebrauch

def alsRegulativ (m : Maximengebrauch) : Option RegulativeMaxim :=
  if m.gebrauch = .regulativ then some ⟨m.maxim⟩ else none

def alsConstitutiv (m : Maximengebrauch) : Option ConstitutiveClaim :=
  if m.gebrauch = .constitutiv then some ⟨m.maxim⟩ else none

theorem regulativer_gebrauch_nicht_constitutiv (m : Maximengebrauch)
    (h : m.gebrauch = .regulativ) : alsConstitutiv m = none := by
  simp [alsConstitutiv, h]

/- ## Sperre gegen die Physikotheologie / Block against physico-theology -/

/--
  Eine physikotheologische Folgerung: aus der Zweckmäßigkeit der Natur auf ein nach
  Absichten handelndes Wesen als Weltursache schließen. Kant läßt diese Frage „weder
  bejahend noch verneinend“ entschieden (AA V 400:31).
  ---
  A physico-theological inference: concluding from the purposiveness of nature to a being
  acting according to design as world-cause. Kant leaves this question decided neither
  affirmatively nor negatively (own translation; AA V 400:31).
-/
structure Physikotheologie where
  weltursacheNachAbsicht : Bool

/--
  Brücke (Hypothese, R5): Ein Schluß von einer Maxime auf eine constitutive Behauptung
  über die Weltursache ist nur dann erlaubt, wenn die Maxime selbst constitutiv gebraucht
  wird. Wird die Brücke bestritten, so ist der Satz bestritten; sie steht hier offen da.
  ---
  Bridge (hypothesis, R5): an inference from a maxim to a constitutive claim about the
  world-cause is permitted only if the maxim itself is used constitutively. If the bridge
  is disputed, the theorem is disputed; it stands open here.
-/
structure SchlussErlaubt (m : Maximengebrauch) (_p : Physikotheologie) : Prop where
  constitutiv : m.gebrauch = .constitutiv

/--
  Von einer bloß regulativ gebrauchten teleologischen Maxime führt kein erlaubter Schluß
  zur Physikotheologie (N1/Hu2).
  ---
  From a teleological maxim used merely regulatively no permitted inference leads to
  physico-theology (N1/Hu2).
-/
theorem kein_sprung_vom_regulativen (m : Maximengebrauch) (p : Physikotheologie)
    (hreg : m.gebrauch = .regulativ) : ¬ SchlussErlaubt m p := by
  intro h
  have := h.constitutiv
  rw [hreg] at this
  exact Gebrauch.noConfusion this

/--
  Auch der constitutive Gebrauch beweist die Physikotheologie nicht: daß ein Schluß
  erlaubt ist, heißt nur, daß er nicht schon durch den regulativen Status gesperrt ist.
  Ob er wahr ist, bleibt unentschieden (AA V 400:28–31).
  ---
  Even constitutive use does not prove physico-theology: that an inference is permitted
  means only that it is not already blocked by regulative status. Whether it is true
  remains undecided (AA V 400:28–31).
-/
theorem erlaubt_ist_nicht_bewiesen (m : Maximengebrauch) (p : Physikotheologie)
    (_h : SchlussErlaubt m p) : p.weltursacheNachAbsicht = true ∨ p.weltursacheNachAbsicht = false := by
  cases p.weltursacheNachAbsicht
  · exact Or.inr rfl
  · exact Or.inl rfl

#print axioms artifact_not_naturzweck
#print axioms organismus_wechselseitig
#print axioms kein_sprung_vom_regulativen

end KU.Teleologie
