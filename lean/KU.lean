/-
  KU.lean — Hauptmodul / master module
  Kritik der Urtheilskraft für künstliche Intelligenz / Critique of Judgment for AI

  Prüfen / verify (Lean 4.37.1, nur Kern / core only):
    cd lean && for f in Urteilskraft Aesthetik Teleologie KU; do lean $f.lean || echo "FAIL $f"; done
-/
import Urteilskraft
import Aesthetik
import Teleologie
