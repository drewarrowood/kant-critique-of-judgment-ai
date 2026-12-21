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

/- ### Modelltheoretische Vereinbarkeit / Model-theoretic compatibility

  Die frühere Definition setzte RegulativVereinbar als True. Sie ist hier ersetzt durch
  eine Bestimmung, die sagt, was es heißt, daß eine Nachforschung eine regulative Maxime
  erfüllt, und durch ein ausdrückliches Modell, das beide Maximen zugleich erfüllt.
  ---
  The earlier definition set RegulativVereinbar to True. It is replaced here by a
  determination of what it means for an inquiry to satisfy a regulative maxim, and by an
  explicit model that satisfies both maxims at once.
-/

/--
  Ein Bereich der Nachforschung: Gegenstände, von denen einige als organisirt gelten,
  und von denen für einige schon ein mechanisches Causalgesetz gefunden ist.
  ---
  A domain of inquiry: objects, some of which count as organized, and for some of which
  a mechanical causal law has already been found.
-/
structure InquiryDomain where
  gegenstaende : Nat
  organisirt : Fin gegenstaende → Bool
  causalgesetzGefunden : Fin gegenstaende → Bool

/--
  Eine Nachforschungspolitik: wie ein Forschender verfährt. mechanischeSuche x sagt, ob er
  für den Gegenstand x eine mechanische Erklärung sucht; teleologischeLeitfaden x, ob er
  die Frage, wozu die Theile dienen, als Leitfaden gebraucht; heuristisch sagt, ob dieser
  Leitfaden nur heuristisch, nicht als Behauptung über die Natur an sich, gebraucht wird.
  ---
  An inquiry policy: how an investigator proceeds. mechanischeSuche x says whether he seeks
  a mechanical explanation for object x; teleologischeLeitfaden x whether he uses the
  question what the parts serve for as a guiding thread; heuristisch says whether this
  guiding thread is used only heuristically, not as an assertion about nature in itself.
-/
structure InquiryPolicy where
  mechanischeSuche : Nat → Bool
  teleologischeLeitfaden : Nat → Bool
  heuristisch : Bool

/-- Die mechanische Maxime als regulative. / The mechanical maxim as regulative. -/
def MechanismusMaxim : RegulativeMaxim := ⟨.mechanism⟩

/-- Die teleologische Maxime als regulative. / The teleological maxim as regulative. -/
def TeleologieMaxim : RegulativeMaxim := ⟨.teleologie⟩

/--
  Was es heißt, daß eine Politik eine regulative Maxime über einem Bereich erfüllt.
  Die mechanische Maxime verlangt: überall, wo ein Causalgesetz gefunden ist, wird die
  mechanische Erklärung gesucht. Die teleologische Maxime verlangt: bei jedem organisirten
  Gegenstande wird die Frage, wozu die Theile dienen, als Leitfaden gebraucht, und zwar
  nur heuristisch.
  ---
  What it means for a policy to satisfy a regulative maxim over a domain. The mechanical
  maxim requires: wherever a causal law is found, the mechanical explanation is sought.
  The teleological maxim requires: for every organized object, the question what the parts
  serve for is used as a guiding thread, and only heuristically.
-/
def SatisfiesMaxim (m : InquiryPolicy) (d : InquiryDomain) (x : RegulativeMaxim) : Prop :=
  match x.maxim with
  | .mechanism =>
      ∀ i : Fin d.gegenstaende, d.causalgesetzGefunden i = true → m.mechanischeSuche i.val = true
  | .teleologie =>
      m.heuristisch = true ∧
      ∀ i : Fin d.gegenstaende, d.organisirt i = true → m.teleologischeLeitfaden i.val = true

/--
  Constitutive Behauptung: jedes Naturproduct ist nur mechanisch. Sie sagt, wie die
  Natur an sich sei.
  ---
  Constitutive claim: every natural product is only mechanical. It says how nature is
  in itself.
-/
def ConstitutiveAllMechanical (d : InquiryDomain) (mechanisch : Fin d.gegenstaende → Bool) : Prop :=
  ∀ i : Fin d.gegenstaende, mechanisch i = true

/--
  Constitutive Behauptung: einiges Naturproduct ist nicht mechanisch.
  ---
  Constitutive claim: some natural product is not mechanical.
-/
def ConstitutiveNonMechanical (d : InquiryDomain) (mechanisch : Fin d.gegenstaende → Bool) : Prop :=
  ∃ i : Fin d.gegenstaende, mechanisch i = false

/--
  Die beiden constitutiven Behauptungen sind unverträglich: kein Bereich und keine
  Bestimmung, was mechanisch sei, erfüllt beide zugleich.
  ---
  The two constitutive claims are incompatible: no domain and no determination of what
  is mechanical satisfies both at once.
-/
theorem constitutive_all_und_non_mechanical_unvertraeglich
    (d : InquiryDomain) (mechanisch : Fin d.gegenstaende → Bool) :
    ¬ (ConstitutiveAllMechanical d mechanisch ∧ ConstitutiveNonMechanical d mechanisch) := by
  intro h
  obtain ⟨hall, i, hi⟩ := h
  have := hall i
  rw [this] at hi
  exact Bool.noConfusion hi

/--
  Gemeinsames regulatives Modell: eine Politik, die für jeden Gegenstand die mechanische
  Erklärung sucht und bei jedem Gegenstand die Frage, wozu die Theile dienen, als
  heuristischen Leitfaden gebraucht, um neue mechanische Wege zu finden.
  ---
  Joint regulative model: a policy that seeks the mechanical explanation for every object
  and uses, for every object, the question what the parts serve for as a heuristic guiding
  thread in order to find new mechanical pathways.
-/
def JointRegulativeModel : InquiryPolicy :=
  { mechanischeSuche := fun _ => true
    teleologischeLeitfaden := fun _ => true
    heuristisch := true }

/-- Ein Bereich mit drei Gegenständen, zwei organisirten, bei zweien ein Causalgesetz gefunden. -/
def bereich : InquiryDomain :=
  { gegenstaende := 3
    organisirt := fun i => i.val != 0
    causalgesetzGefunden := fun i => i.val != 2 }

theorem joint_model_erfuellt_mechanismus (d : InquiryDomain) :
    SatisfiesMaxim JointRegulativeModel d MechanismusMaxim := by
  intro i _
  rfl

theorem joint_model_erfuellt_teleologie (d : InquiryDomain) :
    SatisfiesMaxim JointRegulativeModel d TeleologieMaxim := by
  refine ⟨rfl, ?_⟩
  intro i _
  rfl

/--
  Vereinbarkeit der regulativen Maximen, modelltheoretisch: es giebt eine Politik, die
  über jedem Bereich beide regulativen Maximen zugleich erfüllt.
  ---
  Compatibility of the regulative maxims, model-theoretically: there is a policy that
  satisfies both regulative maxims at once over every domain.
-/
def RegulativVereinbar (a b : RegulativeMaxim) : Prop :=
  ∃ m : InquiryPolicy, ∀ d : InquiryDomain, SatisfiesMaxim m d a ∧ SatisfiesMaxim m d b

theorem mechanismus_und_teleologie_regulativ_vereinbar :
    RegulativVereinbar MechanismusMaxim TeleologieMaxim :=
  ⟨JointRegulativeModel, fun d => ⟨joint_model_erfuellt_mechanismus d, joint_model_erfuellt_teleologie d⟩⟩

/--
  Die Vereinbarkeit ist nicht leer: es giebt auch Politiken, die eine der Maximen nicht
  erfüllen. Eine Politik, die nie mechanisch sucht, erfüllt die mechanische Maxime über
  bereich nicht; eine Politik, die den Leitfaden constitutiv gebraucht, erfüllt die
  teleologische Maxime nicht.
  ---
  The compatibility is not empty: there are also policies that fail one of the maxims.
  A policy that never searches mechanically does not satisfy the mechanical maxim over
  bereich; a policy that uses the guiding thread constitutively does not satisfy the
  teleological maxim.
-/
def nieMechanisch : InquiryPolicy :=
  { mechanischeSuche := fun _ => false, teleologischeLeitfaden := fun _ => true, heuristisch := true }

theorem nieMechanisch_erfuellt_mechanismus_nicht :
    ¬ SatisfiesMaxim nieMechanisch bereich MechanismusMaxim := by
  intro h
  have := h ⟨1, by decide⟩ rfl
  exact Bool.noConfusion this

def constitutiverLeitfaden : InquiryPolicy :=
  { mechanischeSuche := fun _ => true, teleologischeLeitfaden := fun _ => true, heuristisch := false }

theorem constitutiver_leitfaden_erfuellt_teleologie_nicht (d : InquiryDomain) :
    ¬ SatisfiesMaxim constitutiverLeitfaden d TeleologieMaxim := by
  intro h
  exact Bool.noConfusion h.1

/--
  Der Unterschied: constitutiv genommen, sind die beiden Behauptungen über die Natur an
  sich unverträglich; regulativ genommen, als Regeln der Nachforschung, werden beide von
  einer einzigen Politik erfüllt. Die Vereinbarkeit ist damit durch ein Modell gezeigt,
  nicht durch die Setzung True. Sie ist eine Vereinbarkeit von Verfahren, keine Aussage
  darüber, wie organisirte Wesen entstanden sind.
  ---
  The difference: taken constitutively, the two claims about nature in itself are
  incompatible; taken regulatively, as rules of inquiry, both are satisfied by a single
  policy. Compatibility is thus shown by a model, not by setting True. It is a
  compatibility of procedures, not a statement about how organized beings arose.
-/
theorem antinomie_constitutiv_unvertraeglich_regulativ_vereinbar
    (d : InquiryDomain) (mechanisch : Fin d.gegenstaende → Bool) :
    ¬ (ConstitutiveAllMechanical d mechanisch ∧ ConstitutiveNonMechanical d mechanisch) ∧
    RegulativVereinbar MechanismusMaxim TeleologieMaxim :=
  ⟨constitutive_all_und_non_mechanical_unvertraeglich d mechanisch,
   mechanismus_und_teleologie_regulativ_vereinbar⟩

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
#print axioms mechanismus_und_teleologie_regulativ_vereinbar
#print axioms constitutive_all_und_non_mechanical_unvertraeglich
#print axioms antinomie_constitutiv_unvertraeglich_regulativ_vereinbar
#print axioms nieMechanisch_erfuellt_mechanismus_nicht
#print axioms constitutiver_leitfaden_erfuellt_teleologie_nicht

end KU.Teleologie
