/-
  Aesthetik.lean — Kritik der ästhetischen Urtheilskraft
  Critique of Aesthetic Judgment

  Lean 4 core only (no Mathlib). No sorry, no axiom.
-/

namespace KU.Aesthetik

/- ## Die vier Momente des Geschmacksurtheils / The four moments of the judgment of taste -/

/--
  Erstes Moment, der Qualität nach: „Das Wohlgefallen, welches das Geschmacksurtheil
  bestimmt, ist ohne alles Interesse.“ (AA V 204:20–21). Interesse ist das Wohlgefallen,
  das „wir mit der Vorstellung der Existenz eines Gegenstandes verbinden“ (AA V 204:22–23).
  Das Feld ohneInteresse ist eine Bedingung, die das Urtheil erfüllen muß; sie ist nicht
  durch die Definition wahr gemacht.
  ---
  First moment, as to quality: the satisfaction that determines the judgment of taste is
  without any interest (own translation; AA V 204:20–21). Interest is the satisfaction
  connected with the representation of the existence of an object (own translation;
  AA V 204:22–23). The field ohneInteresse is a condition the judgment must satisfy; it is
  not made true by the definition.
-/
structure Disinterested (J : Type) where
  urtheil : J
  /-- Hängt das Wohlgefallen an der Existenz des Gegenstandes oder an seiner Wirkung? -/
  haengtAnExistenz : J → Bool
  ohneInteresse : haengtAnExistenz urtheil = false

/--
  Zweites Moment, der Quantität nach: „Das Schöne ist das, was ohne Begriffe als Object
  eines ALLGEMEINEN Wohlgefallens vorgestellt wird.“ (AA V 211:08–09).
  ---
  Second moment, as to quantity: the beautiful is that which, without concepts, is
  represented as the object of a universal satisfaction (own translation; AA V 211:08–09).
-/
structure SubjectiveUniversal (J : Type) where
  urtheil : J
  /-- Wird die Beistimmung jedermanns angesonnen? -/
  sinntJedermannAn : J → Bool
  /-- Gründet sich das Urtheil auf einen bestimmten Begriff des Gegenstandes? -/
  aufBegriffGegruendet : J → Bool
  allgemein : sinntJedermannAn urtheil = true
  ohneBegriff : aufBegriffGegruendet urtheil = false

/--
  Drittes Moment, der Relation nach: eine „Zweckmäßigkeit ohne Zweck“ (AA V 226:27),
  unabhängig vom Begriffe der Vollkommenheit und vom Guten.
  ---
  Third moment, as to relation: a purposiveness without purpose (own translation;
  AA V 226:27), independent of the concept of perfection and of the good.
-/
structure PurposivenessWithoutPurpose (J : Type) where
  urtheil : J
  /-- Wird ein bestimmter Zweck angegeben, wozu der Gegenstand da sei? -/
  bestimmterZweck : J → Option String
  /-- Stimmt die Form in der bloßen Betrachtung zu den Erkenntnißkräften? -/
  formaleZweckmaessigkeit : J → Bool
  ohneZweck : bestimmterZweck urtheil = none
  zweckmaessig : formaleZweckmaessigkeit urtheil = true

/--
  Viertes Moment, der Modalität nach: eine exemplarische Nothwendigkeit, die nicht aus
  einem Begriffe bewiesen werden kann; das Urtheil ist Muster, nicht Folgerung.
  ---
  Fourth moment, as to modality: an exemplary necessity that cannot be proved from a
  concept; the judgment is a model, not a conclusion.
-/
structure ExemplaryNecessity (J : Type) where
  urtheil : J
  /-- Dient das Urtheil als Beispiel einer Regel, die nicht angegeben werden kann? -/
  exemplarisch : J → Bool
  /-- Ist das Urtheil aus einer Regel abgeleitet, die einen Begriff zum Grunde hat? -/
  ausBegriffAbgeleitet : J → Bool
  muster : exemplarisch urtheil = true
  nichtAbgeleitet : ausBegriffAbgeleitet urtheil = false

/--
  Ein Geschmacksurtheil: alle vier Momente, bezogen auf dasselbe Urtheil.
  ---
  A judgment of taste: all four moments, referred to the same judgment.
-/
structure JudgmentOfTaste (J : Type) where
  urtheil : J
  qualitaet : Disinterested J
  quantitaet : SubjectiveUniversal J
  relation : PurposivenessWithoutPurpose J
  modalitaet : ExemplaryNecessity J
  q1 : qualitaet.urtheil = urtheil
  q2 : quantitaet.urtheil = urtheil
  q3 : relation.urtheil = urtheil
  q4 : modalitaet.urtheil = urtheil

/--
  Ein Beweis aus einem bestimmten Begriff (ConceptProof): eine Ableitung, deren
  Bestimmungsgrund ein gegebener Begriff ist. Wer so urtheilt, gründet sein Urtheil
  auf einen Begriff; das ist der Gegensatz zu „ohne Begriffe“ (AA V 211:08).
  ---
  A proof from a determinate concept (ConceptProof): a derivation whose determining
  ground is a given concept. Whoever judges thus bases the judgment on a concept; this
  is the opposite of "without concepts" (own translation; AA V 211:08).
-/
structure ConceptProof (J : Type) (aufBegriff ausRegel : J → Bool) where
  urtheil : J
  /-- Der bestimmte Begriff, aus dem abgeleitet wird. -/
  begriff : String
  /-- Brücke (R5): eine Ableitung aus einem Begriff gründet das Urtheil auf diesen Begriff. -/
  gruendet : aufBegriff urtheil = true
  /-- Brücke (R5): eine Ableitung aus einem Begriff ist eine Ableitung aus einer Regel. -/
  abgeleitet : ausRegel urtheil = true

/--
  Ein Geschmacksurtheil kann nicht zugleich ein Beweis aus einem bestimmten Begriff sein.
  Der Widerspruch entsteht zwischen dem zweiten Moment (ohne Begriff) und der Brücke
  gruendet des Begriffsbeweises. Beide Bedingungen sind sichtbar; wer die Brücke bestreitet,
  bestreitet den Satz.
  ---
  A judgment of taste cannot at the same time be a proof from a determinate concept.
  The contradiction arises between the second moment (without a concept) and the bridge
  gruendet of the conceptual proof. Both conditions are visible; whoever disputes the
  bridge disputes the theorem.
-/
theorem taste_not_concept_proof {J : Type} (t : JudgmentOfTaste J)
    (ausRegel : J → Bool)
    (c : ConceptProof J t.quantitaet.aufBegriffGegruendet ausRegel)
    (same : c.urtheil = t.urtheil) : False := by
  have h1 := t.quantitaet.ohneBegriff
  have h2 := c.gruendet
  rw [t.q2] at h1
  rw [same] at h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/--
  Dasselbe vom vierten Moment her: was aus einem Begriff abgeleitet ist, ist nicht
  exemplarisch im Sinne einer Regel, die nicht angegeben werden kann.
  ---
  The same from the fourth moment: what is derived from a concept is not exemplary in
  the sense of a rule that cannot be stated.
-/
theorem taste_not_derived {J : Type} (t : JudgmentOfTaste J) :
    t.modalitaet.ausBegriffAbgeleitet t.urtheil = false := by
  have h := t.modalitaet.nichtAbgeleitet
  rw [t.q4] at h
  exact h

/--
  Wenn ein Begriffsbeweis vorliegt und sein Merkmal »aus einer Regel abgeleitet« dasselbe
  ist wie das des vierten Moments, so widerspricht er auch dem vierten Moment.
  ---
  If a conceptual proof is given and its mark "derived from a rule" is the same as that of
  the fourth moment, it also contradicts the fourth moment.
-/
theorem concept_proof_vs_fourth_moment {J : Type} (t : JudgmentOfTaste J)
    (aufBegriff : J → Bool)
    (c : ConceptProof J aufBegriff t.modalitaet.ausBegriffAbgeleitet)
    (same : c.urtheil = t.urtheil) : False := by
  have h1 := taste_not_derived t
  have h2 := c.abgeleitet
  rw [same] at h2
  rw [h1] at h2
  exact Bool.noConfusion h2

/- ## Ästhetische Bewerthungszahl und Geschmacksurtheil / Aesthetic score and judgment of taste -/

/--
  Eine ästhetische Bewerthungszahl eines künstlichen Systems: eine bestimmte Rubrik
  (rubrik), die vor der Ausgabe feststeht, und eine Zahl, die angiebt, wie sehr die
  Ausgabe dieser Rubrik oder dem Beifall der Bewerther entspricht.
  ---
  An aesthetic score of an artificial system: a determinate rubric (rubrik), fixed
  before the output, and a number stating how far the output matches this rubric or the
  approval of the evaluators.
-/
structure RewardScore (J : Type) where
  ausgabe : J
  rubrik : String
  werth : Nat

/--
  Brücke (Hypothese, R5): Eine Bewerthungszahl ist eine bestimmende Beurtheilung nach
  ihrer Rubrik. Wer behauptet, daß die Zahl aus der Rubrik abgeleitet ist und das
  Wohlgefallen an der Wirkung der Ausgabe (Beifall, Nutzen) mißt, liefert dieses Zeugniß.
  Die Felder sind Aussagen über die Zahl, keine Wahrheiten der Definition.
  ---
  Bridge (hypothesis, R5): a score is a determining assessment according to its rubric.
  Whoever claims that the score is derived from the rubric and measures satisfaction in
  the effect of the output (approval, usefulness) supplies this testimony. The fields are
  statements about the score, not truths of the definition.
-/
structure ScoreIsDeterminateRubric {J : Type} (s : RewardScore J)
    (aufBegriff : J → Bool) (anExistenz : J → Bool) where
  ausRubrik : aufBegriff s.ausgabe = true
  misstWirkung : anExistenz s.ausgabe = true

/--
  Ist die Brücke gegeben, so ist die bewerthete Ausgabe kein Geschmacksurtheil: schon
  das erste Moment (ohne Interesse) und das zweite (ohne Begriff) scheitern.
  ---
  Given the bridge, the scored output is not a judgment of taste: already the first
  moment (without interest) and the second (without a concept) fail.
-/
theorem score_not_taste {J : Type} (s : RewardScore J)
    (anExistenz : J → Bool)
    (t : JudgmentOfTaste J)
    (b : ScoreIsDeterminateRubric s t.quantitaet.aufBegriffGegruendet anExistenz)
    (same : t.urtheil = s.ausgabe) : False := by
  have h1 := t.quantitaet.ohneBegriff
  rw [t.q2, same] at h1
  rw [b.ausRubrik] at h1
  exact Bool.noConfusion h1

/-- Die Brücke scheitert auch am ersten Moment allein. / The bridge also fails on the first moment alone. -/
theorem score_not_disinterested {J : Type} (s : RewardScore J)
    (aufBegriff : J → Bool)
    (d : Disinterested J)
    (b : ScoreIsDeterminateRubric s aufBegriff d.haengtAnExistenz)
    (same : d.urtheil = s.ausgabe) : False := by
  have h1 := d.ohneInteresse
  rw [same] at h1
  rw [b.misstWirkung] at h1
  exact Bool.noConfusion h1

/--
  Gegenprobe (R5): Ohne die Brücke folgt nichts. Es ist widerspruchsfrei denkbar, daß
  eine Ausgabe eine Bewerthungszahl erhält und dennoch ohne Interesse und ohne Begriff
  gefällt — dann wäre die Zahl nur ein begleitendes Maß, nicht der Bestimmungsgrund.
  Das Modell unten zeigt, daß die Bedingungen erfüllbar sind, wenn die Brücke fehlt.
  ---
  Counter-check (R5): without the bridge nothing follows. It is consistently conceivable
  that an output receives a score and yet pleases without interest and without a concept —
  then the score would be only an accompanying measure, not the determining ground. The
  model below shows that the conditions are satisfiable when the bridge is absent.
-/
def beispielAusgabe : Bool := true

example : Disinterested Bool :=
  { urtheil := beispielAusgabe, haengtAnExistenz := fun _ => false, ohneInteresse := rfl }

/- ## Das Mathematisch-Erhabene / The mathematical sublime -/

/-
  Auffassung (_apprehensio_) und Zusammenfassung (_comprehensio aesthetica_), AA V 251:33–34.
  Die logische Größenschätzung geht „ungehindert ins Unendliche“ (AA V 254:16–17);
  „in der Zusammenfassung ist ein Größtes, über welches sie nicht hinauskommen kann“
  (AA V 252:07–08).
  ---
  Apprehension and comprehension (AA V 251:33–34). The logical estimation of magnitude
  goes on without hindrance to infinity (Bernard); in comprehension there is a maximum
  beyond which it cannot go (Bernard).
-/

/-- Logische Zusammenfassung durch Begriffe: die Zahl n selbst, ohne Schranke. -/
def comprehensioLogica (n : Nat) : Nat := n

/-- Zu jeder logisch erreichten Größe giebt es eine größere: die Reihe ist unbeschränkt. -/
theorem logical_unbounded (n : Nat) : comprehensioLogica n < comprehensioLogica (n + 1) :=
  Nat.lt_succ_self n

/--
  Eine ästhetische Schranke der Zusammenfassung: ein Größtes, das die Einbildungskraft
  in einer Anschauung zusammenfassen kann. Die Schranke ist ein Parameter (R5).
  ---
  An aesthetic bound of comprehension: a maximum that the imagination can comprehend in
  one intuition. The bound is a parameter (R5).
-/
structure AestheticBound where
  groesstes : Nat

/--
  Keine endliche ästhetische Schranke erschöpft die unbeschränkte Reihe: jenseits jeder
  Schranke liegt eine Größe, die logisch noch begriffen, ästhetisch aber nicht mehr
  zusammengefaßt werden kann.
  ---
  No finite aesthetic bound exhausts the unbounded series: beyond every bound lies a
  magnitude that can still be conceived logically but no longer comprehended aesthetically.
-/
theorem no_bound_exhausts (b : AestheticBound) :
    ∃ n, b.groesstes < comprehensioLogica n :=
  ⟨b.groesstes + 1, Nat.lt_succ_self _⟩

/-- Dasselbe für jede Schranke, wie groß sie auch sei. / The same for every bound, however large. -/
theorem every_bound_exceeded : ∀ g : Nat, ∃ n, g < comprehensioLogica n :=
  fun g => ⟨g + 1, Nat.lt_succ_self _⟩

/--
  Die Lücke bleibt bestehen, auch wenn die Schranke wächst: eine größere Schranke wird
  ebenso überschritten. Dies ist die formale Seite dessen, daß die Zusammenfassung
  „bald zu ihrem Maximum“ gelangt (AA V 251:37).
  ---
  The gap remains even if the bound grows: a larger bound is exceeded just the same.
  This is the formal side of the fact that comprehension soon attains its maximum
  (own translation; AA V 251:37).
-/
theorem gap_persists_for_larger_bound (b : AestheticBound) (k : Nat) :
    ∃ n, (⟨b.groesstes + k⟩ : AestheticBound).groesstes < comprehensioLogica n :=
  no_bound_exhausts _

#print axioms taste_not_concept_proof
#print axioms score_not_taste
#print axioms no_bound_exhausts

end KU.Aesthetik
