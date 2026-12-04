# Lean-4-Formalisierung

Reines Lean 4 (v4.24.0, ohne Mathlib). Bauen mit `lake build`, Axiome prüfen mit
`lake env lean AxiomCheck.lean`.

**Wichtig:** Die Collatz-Vermutung selbst ist **nicht** bewiesen (sie ist ein offenes
Problem). `CollatzConjecture` ist nur als Aussage definiert. Alle Sätze unten sind
vollständig bewiesen, ohne `sorry` und ohne zusätzliche Axiome.

| Datei | Inhalt |
|---|---|
| `Collatz/Basic.lean` | `step`, `iter`, `ReachesOne`, `CollatzConjecture`; Zweierpotenzen erreichen 1; `2n` erreicht 1 ⇔ `n` erreicht 1 |
| `Collatz/Reduction.lean` | Reduktion auf Abstieg (endliche Stoppzeit); Abstieg für gerade Zahlen, `4a+1`, `16a+3`; Reduktion auf `n ≡ 7, 11, 15 (mod 16)`; `4n+1` und `n` (ungerade) laufen zusammen |
| `Collatz/Sieve.lean` | Verifiziertes Restklassen-Sieb mit Korrektheitsbeweis; nachgerechnet: mod 256 bleiben 19 Klassen, mod 4096 bleiben 226 |
| `Collatz/Sieve16.lean` | Sieb mod 2^16: nur 2114 von 65 536 Klassen (3.2 %) bleiben offen |
| `Collatz/Sieve20.lean` (+ `Sieve20A`–`D`, `Sieve20Count`) | Sieb mod 2^20 durch Hochheben der offenen Klassen mod 2^16: höchstens 27 328 von 1 048 576 Klassen (2.6 %) bleiben offen |
| `Collatz/Verified.lean` | Alle Zahlen 1 bis 10 000 erreichen die 1 (vom Kernel nachgerechnet, mit Korrektheitsbeweis des Prüfers) |
| `Collatz/VerifiedLarge.lean` | Alle Zahlen 1 bis 100 000 erreichen die 1 (nur `n ≡ 3 mod 4` geprüft, in Blöcken) |
| `Collatz/Cycles.lean` | Zyklen und Gegenbeispiele: jeder Zyklus, der die 1 erreicht, ist `1 → 4 → 2`; ein Gegenbeispiel enthält nur Zahlen > 100 000, und sein kleinstes Folgenglied liegt in einer der 2114 offenen Restklassen mod 2^16 |
| `Collatz/Tree.lean` | Collatz-Baum: Vorgänger-Charakterisierung; Vielfache von 3 haben nur den Vorgänger `2n`; ungerade Vorgänger genau für `n ≡ 4 (mod 6)`; jede Folge zur 1 läuft über die 16 |
| `Collatz/Climb.lean` | Beliebig lange Anstiege: `2^k·a − 1` wird nach `2k` Schritten zu `3^k·a − 1` und fällt unterwegs nie unter den Start; es gibt keine feste Abstiegszeit |
| `Collatz/Terras.lean` | Satz von Terras: Der Paritätsvektor der Länge k hängt nur von n mod 2^k ab, und jeder Vektor gehört zu genau einer Klasse; affine Formel T^k(r + 2^k·a) = T^k(r) + 3^o·a; Abstiegskriterium 3^o < 2^k; Zyklusgleichung n·(2^p − 3^o) = c |
| `Collatz/Density.lean` | Fast alle Zahlen fallen ab: Σ 2^o = 3^k über die Klassen mod 2^k; bei 2·3^o ≤ 2^k fällt jedes n ≥ 2^k der Klasse ab; der Anteil der Ausnahmen geht gegen 0 (Terras/Everett) |
| `Collatz/PowerDrop.lean` | Potenz-Abfall: fast alle n in [2^(32w), 2^(32w+1)) erreichen einen Wert x mit x^32 < 2·n^31; Ausnahmen-Anteil ≤ (3^32/2^51)^w → 0 (Korec-artig, für alle Grössenordnungen) |
| `Collatz/InverseTree.lean` | Rückwärtsbaum: jedes n mit 3 ∤ n hat beliebig grosse ungerade Vorfahren; unendlich viele ungerade Zahlen erreichen die 1 |
| `Collatz/TwoAdic.lean` | 2-adische Zahlen: die Paritätsfolge Q ist eine Bijektion Z₂ → {0,1}^ℕ und macht aus T die Verschiebung (Terras, Lagarias) |
| `Collatz/ParityCriterion.lean` | Collatz-Vermutung ⇔ die Paritätsfolge jeder Zahl endet in 1,0,1,0,… |
| `Collatz/OrbitDensity.lean` | Wachstumsschranke 2^k·M^o·T^k(n) ≤ (3M+1)^o·n; das kleinste Glied eines Gegenbeispiels hat für jedes k: 2^k·m^o ≤ (3m+1)^o (Lagarias) |
| `Collatz/OrbitDensity27.lean` | Mit m ≥ 2^27: mindestens 631 ungerade unter den ersten 1000 und 6310 unter den ersten 10 000 Schritten |
| `Collatz/Korec.lean` | Korec (Exponent 4/5): Σ p^o q^(k−o) = (p+q)^k (Chernoff); fast alle n erreichen x mit x^5 < 2·n^4, Ausnahmen ≤ 0.9685^w |
| `Collatz/Crandall.lean` | Crandall-Typ: binärer Baum ungerader Vorfahren ab 5; 2^t verschiedene Zahlen ≤ 5·22^t erreichen die 1 (für alle t), also ≥ ½·(x/5)^0.224 Zahlen ≤ x |
| `Collatz/Mixing.lean` | Lagarias (endliche Form): T ist masstreu und zwei-zu-eins; die ersten j Paritäten sind unabhängig von T^j(n) mod 2^k (genau ein r < 2^(j+k) pro Paar) |
| `Collatz/DenseTree.lean` | 2 ist Primitivwurzel modulo 3^J; jedes n mit 3 ∤ n hat Vorfahren in jeder Restklasse mod 2^k; gäbe es ein Gegenbeispiel, dann in jeder Restklasse mod 2^k |
| `Collatz/MinClasses.lean` | Das kleinste Glied eines Gegenbeispiels liegt mod 2^(1000w) in höchstens einem Anteil 2^(−49w) der Klassen (2-adische Nullmenge; Chernoff mit 630/370) |
| `Collatz/OddRuns.lean` | j ungerade Schritte am Stück ⇒ 2^j ∣ x+1; Mersenne T^j(2^j a − 1) = 3^j a − 1; keine Folge ist ab einem Punkt nur ungerade (anders als −1 in ℤ₂) |
| `Collatz/Steckbrief.lean` | Steckbrief: Gegenbeispiele in jeder Klasse mod 2^k, Minimum ≥ 2^27 in 2-adischer Nullmenge, und divergente Folge oder Zyklus der Länge 1719a + 38609b |
| `Collatz/ManyCounterexamples.lean` | Baum mit beliebiger Wurzel: gäbe es ein Gegenbeispiel r, dann 2^t verschiedene Gegenbeispiele ≤ r·22^t (für alle t) |
| `Collatz/DenseTree3.lean` | Vorfahren in jeder Klasse mod 2^k mit jedem Rest mod 3; gäbe es ein Gegenbeispiel, dann in jeder Klasse mod 3·2^k (auch durch 3 teilbare) |
| `Collatz/Records.lean` | Rekorde: jeder Rekord einer Folge ist 3x+1 mit x ungerade, also ≡ 4 mod 6; eine divergente Folge hat Rekorde über jeder Schranke |
| `Collatz/ThreeAdic.lean` | 3-adisch und 2-adisch zugleich: Vorfahren in jeder Klasse mod 2^k und mod 3^J; gäbe es ein Gegenbeispiel, dann in jeder Klasse mod 2^k·3^J; die Vermutung für eine solche Klasse genügt; dann sogar unendlich viele Gegenbeispiele in jeder Klasse (Satz 44) |
| `Collatz/Weighted.lean` | Gewichteter Crandall-Baum (Satz 45): das kleine Kind ist < 6n; C(t,a) verschiedene Zahlen ≤ 5·6^a·22^(t−a) erreichen die 1, Exponent ≈ 0.291 statt 0.224; ebenso für Gegenbeispiele |
| `Collatz/KrasikovClass.lean` | Satz 48: Satz 47 gilt in jeder Restklasse modulo 2^K, mit demselben Exponenten 0.665 und einer nur von K abhängigen Konstanten; ebenso für Gegenbeispiele |
| `Collatz/KrasikovClass6.lean` | Satz 49: dasselbe in jeder Restklasse modulo 2^K · 3^J (auch durch 3 teilbare Klassen), Exponent 0.665; ebenso für Gegenbeispiele |
| `Collatz/Ancestors.lean` | Satz 50: Vorfahren-Dichotomie: bei 3 ∣ n nur 2^j·n, bei 3 ∤ n mindestens 58525359050790615^k Vorfahren ≤ 6n·(2^163/3^50)^k, also etwa (x/n)^0.665 |
| `Collatz/ManyCounterexamples665.lean` | Satz 51: Gäbe es ein Gegenbeispiel, dann eines n (3 ∤ n) mit mindestens 58525359050790615^k Gegenbeispielen ≤ 6n·(2^163/3^50)^k, also etwa (x/6n)^0.665 (verbessert Satz 40 von 0.224) |
| `Collatz/CycleBasin.lean` | Satz 52: Jedes Zyklusglied n hat mindestens 58525359050790615^k Vorfahren ≤ 6n·(2^163/3^50)^k; bei einem nichttrivialen Zyklus sind das alles Gegenbeispiele |
| `Collatz/AncestorGaps.lean` | Satz 53: Jedes n mit 3 ∤ n hat für jedes y ≥ n einen ungeraden Vorfahren in [y, 4y]; gäbe es ein Gegenbeispiel, dann ungerade Gegenbeispiele in jedem [y, 4y] ab einem n |
| `Collatz/LocalDensity.lean` | Satz 54: Lokale Version von Satz 50: jedes Intervall [y, 2y) mit 2^(163k)·6n ≤ 3^(50k)·y enthält mindestens 58525359050790615^k Vorfahren von n (3 ∤ n), also etwa (y/6n)^0.665; ebenso Gegenbeispiele |
| `Collatz/TwoThreeDense.lean` | Satz 55: Für jedes N ≥ 1 gibt es a, b mit 1 < 2^a/3^b < 1 + 1/N (Euklid auf Brüchen, Bernoulli, ohne Logarithmen) |
| `Collatz/FineGaps.lean` | Satz 56: Ist 3 ∤ n, dann liegt für jedes N ≥ 1 in jedem [y, (1+1/N)·y] mit grossem y ein ungerader Vorfahre von n (auch: Gegenbeispiele hätten beliebig feine Lücken) |
| `Collatz/WindowDensity.lean` | Satz 57: Ist 3 ∤ n, dann enthält jedes [y, (1+1/N)·y] mit grossem y etwa y^0.665 Vorfahren von n (Schubfach + gleich lange Rückwärtswege) |
| `Collatz/PeriodicParity.lean` | Satz 58: Schliesslich periodische Paritätsfolge ⇒ die Bahn mündet genau dort in einen Zyklus; divergente Bahnen haben aperiodische Paritätsfolgen |
| `Collatz/RepeatedBlocks.lean` | Satz 59: Wiederholt x einen Paritätsblock der Länge p genau J-mal hintereinander und ist T^p(x) ≠ x, dann 2^(p(J−1)) ≤ max(x, T^p x) |
| `Collatz/NoFiniteMemory.lean` | Satz 60: Keine Regel mit endlichem Gedächtnis (nächste Parität aus den letzten k) beschreibt eine divergente Bahn, auch nicht ab einer späten Stelle |
| `Collatz/FactorComplexity.lean` | Satz 61: Eine divergente Bahn hat ab jeder Stelle mindestens k+1 verschiedene Paritätsfenster der Länge k (Morse–Hedlund) |
| `Collatz/DoubleOdd.lean` | Satz 62: Ohne zwei ungerade Schritte hintereinander bleibt eine Bahn durch 2x+1 beschränkt; divergente Bahnen enthalten unendlich oft das Muster 11 |
| `Collatz/DoubleOddCount.lean` | Satz 63: x_{m+j}+1 ≤ 2·4^c·(x_m+1), wobei c die Zahl der Doppel-Aufstiege (Muster 11) ist; Wachstum kostet Doppel-Aufstiege |
| `Collatz/DoubleOddDensity.lean` | Satz 64: 2·(ungerade Schritte) ≤ J + (Doppel-Aufstiege) + 1; ab dem kleinsten Glied eines Gegenbeispiels beginnt mindestens jeder vierte Schritt einen Doppel-Aufstieg |
| `Collatz/DoubleOddMod4.lean` | Satz 65: Doppel-Aufstieg an Stelle i ⇔ x_i ≡ 3 mod 4; ab dem kleinsten Glied eines Gegenbeispiels ist mindestens jedes vierte Bahnglied ≡ 3 mod 4 |
| `Collatz/Mod4Sharp.lean` | Satz 66: allgemeine Form für jeden Bruch p/q < log 2/log 3; mit 41/65 ist ab dem kleinsten Glied eines Gegenbeispiels mehr als 26 % der Bahnglieder ≡ 3 mod 4 (Methodengrenze ≈ 26,19 %) |
| `Collatz/Mod3Orbit.lean` | Satz 67: Reste mod 3 entlang der Bahn sind durch die Parität bestimmt (ungerader Schritt ⇒ Rest 2); ab dem kleinsten Glied eines Gegenbeispiels liegen mehr als 63 % der Glieder bei Rest 2 mod 3, höchstens 37 % bei Rest 1 |
| `Collatz/Mod6Orbit.lean` | Satz 68: x_i ≡ 3 mod 4 ⇒ x_{i+1} ≡ 5 mod 6; ab dem kleinsten Glied eines Gegenbeispiels sind mehr als 26 % der Glieder ≡ 5 mod 6 |
| `Collatz/WindowBarrier.lean` | Satz 69 (Fenster-Barriere): für alle J, B gibt es m ≥ B mit m ≤ T^k(m) für k ≤ J; Aussagen aus endlichen Fenstern (wie Sätze 32, 64–68) können nie einen Widerspruch liefern |
| `Collatz/TwoBlockCycle.lean` | Satz 70: exakte Gleichung eines Zyklus mit zwei Aufstiegsblöcken 1^a 0^b 1^c 0^d: n·(2^L − 3^(a+c)) = 3^c(3^a − 2^a) + 2^(a+b)(3^c − 2^c); der vollständige Ausschluss (Simons 2005) braucht Baker-Theorie |
| `Collatz/CycleExtremes.lean` | Satz 71: In jedem Zyklus (auch {1,2}) ist das Maximum ≡ 2 (mod 6) und wird aus einem Glied q ≡ 1 (mod 4) per q → (3q+1)/2 erreicht; das Minimum ist ungerade und hat den Vorgänger 2m. |
| `Collatz/CycleSpread.lean` | Satz 72: In jedem Zyklus gilt Maximum ≥ 2·Minimum; Gleichheit nur beim trivialen Zyklus {1,2}, jeder andere Zyklus hat ein Glied > 2·Minimum. |
| `Collatz/SteinerShape.lean` | Satz 73: 1-Zyklen (o Aufstiege, dann e Halbierungen) erfüllen m+1 = 2^o·t und t(2^(o+e) − 3^o) = 2^e − 1; daraus o < 2e und 2^o − 1 ≤ m < 2^(o+e); für e ≤ 3 nur der triviale Zyklus. |
| `Collatz/TwoBlockShape.lean` | Satz 74: 2-Zyklen erfüllen m+1 = 2^o₁t₁, m₂+1 = 2^o₂t₂ und ein lineares System in t₁, t₂; daraus 3^(o₁+o₂) < 2^(o₁+e₁+o₂+e₂); bei e₁+e₂ ≤ 3 nur der triviale Zyklus. |
| `Collatz/BlockSystem.lean` | Satz 75: Jeder Zyklus mit k Blöcken ist positive Lösung des zyklischen linearen Systems 2^(eᵢ+oᵢ₊₁)tᵢ₊₁ + 1 = 3^oᵢ tᵢ + 2^eᵢ mit mᵢ+1 = 2^oᵢ tᵢ. |
| `Collatz/BlockRatio.lean` | Satz 76: Exakte Blockabbildung 2^(o+e)·y + 2^o = 3^o·(m+1); am Minimum eines Zyklus gilt 2^(o+e)·m < 3^o·(m+1), bei m ≥ 3^o sogar 2^(o+e) < 3^o; am Maximum 3^o < 2^(o+e). |
| `Collatz/BlockProduct.lean` | Satz 77: Produktformel eines k-Block-Zyklus 2^L·Π mᵢ < 3^O·Π(mᵢ+1); mit Minimum μ folgt 2^L·μ^k < 3^O·(μ+1)^k, also 3^O < 2^L < 3^O(1+1/μ)^k. |
| `Collatz/BlockMinUpper.lean` | Satz 78: Im Blockbild 3^O < 2^L; für jede untere Schranke μ der Blockstarts (3^O+1)·μ^k < 3^O·(μ+1)^k; ein 1-Block-Zyklus hat m < 3^o (schärfer als Steiner m < 2^(o+e)). |
| `Collatz/BlockResidues.lean` | Satz 79: Restklassen-Signatur eines Blocks: m ≡ 2^o − 1 (mod 2^(o+1)), und der nächste Blockstart y ist ≡ 1 (mod 3) bei ungeradem e, ≡ 2 (mod 3) bei geradem e. |
| `Collatz/BlockThreeChain.lean` | Satz 80: 3^o teilt 2^e·y+1, und m ≡ 2 (mod 3) genau dann, wenn 3^(o+1) teilt; Kette über zwei Blöcke: e_i gerade ⟺ 3^(o_{i+1}+1) teilt 2^(e_{i+1})·m_{i+2}+1. |
| `Collatz/BlockTwoChain.lean` | Satz 81: für zwei Blöcke m → y → z ist 3^o·t + 2^e − 1 = 2^(e+o')·t' mit ungeradem t', die 2-Potenz ist also genau 2^(e+o'). |
| `Collatz/AscentExact.lean` | Satz 82: aus m+1 = 2^o·t folgen o Aufstiege und T^o(m)+1 = 3^o·t; bei ungeradem t endet der Aufstieg genau dort. Mit Satz 79: genau o Aufstiege ⟺ m ≡ 2^o − 1 (mod 2^(o+1)). |
| `Collatz/BlockDecomp.lean` | Satz 83: jede ungerade Zahl m beginnt einen Block: es gibt o ≥ 1, e ≥ 1 und ungerades y mit o Aufstiegen, T^o(m) = 2^e·y und T^(o+e)(m) = y. Jede Bahn zerfällt lückenlos in Blöcke. |
| `Collatz/BlockUnique.lean` | Satz 84: die Blockzerlegung ist eindeutig (o, e, y sind durch m bestimmt); die Blockabbildung B(m) = y ist wohldefiniert, jede Bahn hat genau eine Blockfolge. |
| `Collatz/BlockPredecessor.lean` | Satz 85: zu jeder ungeraden Zahl y mit 3 ∤ y und jeder Aufstiegslänge o ≥ 1 gibt es einen Block-Vorgänger m mit genau o Aufstiegsschritten. |
| `Collatz/AscentAffine.lean` | Satz 86: die Aufstiegsphase ist auf jeder Restklasse m mod 2^(o+1) affin: T^o(m + 2^(o+1)k) = T^o(m) + 2·3^o·k, mit gleicher Aufstiegslänge o. |
| `../lean-mathlib/CollatzM/LogRatio.lean` | Satz 87 (mit Mathlib): log₂ 3 ist irrational, und aus 3^O < 2^L folgt log₂ 3 < L/O. Jeder Zyklus hat also ein Verhältnis L/O echt über log₂ 3. |
| `../lean-mathlib/CollatzM/CycleGap.lean` | Satz 88 (mit Mathlib): aus 2^L·μ^k < 3^O·(μ+1)^k (Satz 77b) folgt (L/O − log₂ 3)·log 2 < 1/μ. Das Zyklus-Minimum ist durch den Abstand von L/O zu log₂ 3 beschränkt. |
| `../lean-mathlib/CollatzM/RhinAxiom.lean` | **Satz 89 (BEDINGT, nutzt das zitierte Axiom `rhin_simons_de_weger` = Simons–de Weger 2005, Lemma 12, nach Rhin 1987):** das Minimum μ eines k-Block-Zyklus mit O ungeraden Schritten erfüllt μ < O·e^{13.3(0.46057+log O)} ≈ 458·O^14.3. Kein axiomfreier Beweis. |
| `../lean-mathlib/CollatzM/CycleExpBound.lean` | Satz 90 (mit Mathlib, axiomfrei): aus 3^O < 2^L folgt L·log2 − O·log3 ≥ 1/(3^O+1); mit Satz 88 hat jeder k-Block-Zyklus ein Minimum μ < O·(3^O+1). |
| `Collatz/CycleProduct.lean` | Satz 91: entlang einer Bahn, die nie unter μ fällt, gilt 2^k·T^k(n)·μ^O ≤ n·(3μ+1)^O; für einen Zyklus mit Minimum μ also 2^p·μ^O ≤ (3μ+1)^O. Elementar, ohne Block-Zerlegung. |
| `../lean-mathlib/CollatzM/CycleDirect.lean` | Satz 92 (mit Mathlib): aus Satz 91 folgt p·log2 − O·log3 ≤ O/(3μ). Axiomfrei: 3μ ≤ O·(3^O+1). Bedingt auf das Rhin-Axiom: 3μ < O·e^{13.3(0.46057+log O)}. |
| `Collatz/CycleSandwich.lean` | Satz 93: untere Böhm–Sontacchi-Schranke c_k(n) + 2^O ≥ 3^O; für jeden Zyklus 3^O·(n+1) ≤ 2^p·n + 2^O. Mit Satz 91 ein Sandwich, das allein aber keinen Zyklus ausschliesst. |
| `Collatz/CycleUpper.lean` | Satz 94: obere Böhm–Sontacchi-Schranke c_k(n)·2^O + 2^k·2^O ≤ 2^k·3^O; für jedes Element n eines Zyklus (auch das Maximum) 2^O·(2^p − 3^O)·n ≤ 2^p·(3^O − 2^O). |
| `Collatz/CycleSum.lean` | Satz 95: Summen-Identität S_E(k,n) + 2·T^k(n) = S_O(k,n) + O_k(n) + 2n für jede Bahn; in jedem T-Zyklus Summe der geraden Elemente = Summe der ungeraden + deren Anzahl. |
| `Collatz/CycleSquares.lean` | Satz 96: Quadratsummen-Identität 3·Q_E + 4·T^k(n)² = 5·Q_O + 6·S_O + O + 4n² für jede Bahn; in jedem T-Zyklus 3·Q_E = 5·Q_O + 6·S_O + O. |
| `Collatz/CycleMoments.lean` | Satz 97: Master-Momenten-Identität: für jedes f und jeden T-Zyklus Σ F(n_j) = Σ f(2n_j) mit F(x) = f(x) (gerade) bzw. f(3x+1) (ungerade); Potenz-Momente Σ_gerade n^d + Σ_ungerade (3n+1)^d = 2^d Σ n^d für alle d (verallgemeinert Sätze 95, 96). |
| `Collatz/CycleBalance.lean` | Satz 98: Gleichgewicht: in jedem T-Zyklus mit Elementen in [μ, M] gilt O·(μ+1) ≤ (p − O)·M (aus Satz 95 mit S_O ≥ O·μ und S_E ≤ E·M). |
| `Collatz/CycleRatio.lean` | Satz 99: Spreizung: für je zwei Elemente a, b eines T-Zyklus mit O ≥ 1 gilt 2^O·a ≤ 2^p·b, also max/min ≤ 2^E (E = Anzahl gerader Schritte); dazu Rotationsinvarianz von O. |
| `Collatz/CycleRun.lean` | Satz 100: Ein Lauf von r aufeinanderfolgenden ungeraden Elementen in einem T-Zyklus erfüllt 3^r·2^O ≤ 2^r·2^p, d. h. (3/2)^r ≤ 2^E, also r ≤ ≈1.71·E. |
| `Collatz/CycleWindow.lean` | Satz 101: Fenster-Ungleichung: jedes Fenster von w Schritten eines T-Zyklus mit o ungeraden Schritten erfüllt 3^o·2^O ≤ 2^w·2^p, also 3^o ≤ 2^(w+E) (lokale Dichteschranke); dazu das Wachstums-Lemma 3^o·x ≤ 2^w·T^w(x) für alle Bahnen. |
| `Collatz/CycleMod4Balance.lean` | Satz 102: Paritätswechsel-Bilanz: für jedes Bahnstück #{≡1 mod 4} + [Ende ungerade] = #{≡2 mod 4} + [Start ungerade]; in jedem T-Zyklus gibt es gleich viele Glieder ≡ 1 wie ≡ 2 (mod 4). |
| `Collatz/CycleShift.lean` | Satz 103: Verschiebungs-Invarianz Σg(T x) + g(x_0) = Σg(x) + g(x_k) für jede Funktion g; im Zyklus #{≡2 mod 6} = #{≡1 mod 3} (da T(x) ≡ 1 mod 3 ⇔ x ≡ 2 mod 6). |
| `Collatz/CycleMod8Balance.lean` | Satz 104: im Zyklus #{≡4 mod 8} = #{≡5 mod 8} (T(x) ≡ 0 mod 4 ⇔ x ≡ 0 oder 5 mod 8); dazu Additivität der Bahnsummen. |
| `Collatz/CycleFlow.lean` | Satz 105: Fluss-Bilanz mod 2^(k+1) für alle k: im Zyklus #{≡r}+#{≡r+2^k} = #{≡2r}+#{≡s} mit 3s+1 ≡ 2r (Urbild-Zerlegung, 3 invertierbar mod 2^k). |
| `Collatz/OrbitFlow.lean` | Satz 106: Fluss-Bilanz mod 2^(j+1) für jedes Bahnstück, exakt bis auf die zwei Randglieder (Abweichung ≤ 1, auch für divergente Bahnen). |
| `Collatz/TwoAdicBarrier.lean` | Satz 107: 2-adische Barriere: x ≡ −1 mod 2^(k+1) ⇒ x ungerade und T x ≡ −1 mod 2^k. Der 2-adische Fixpunkt −1 erfüllt alle Restklassen-Bilanzen; Zyklus-Ausschluss braucht Grösseninformation. |
| `Collatz/BarrierRun.lean` | Satz 108: x ≡ −1 mod 2^r ⇒ r ungerade Schritte; liegt ein Zyklusglied in dieser Klasse, gilt 3^r·2^O ≤ 2^r·2^p, d. h. (3/2)^r ≤ 2^E. Erste Kombination von 2-adischer und archimedischer Information. |
| `Collatz/WindowMean.lean` | Satz 109: Fenster-Mittel: Σ über alle Zyklusglieder von oddsT w x = w·O für jedes w (jeder ungerade Schritt wird w-mal gezählt). |
| `Collatz/WindowPigeon.lean` | Satz 110: Schubfach für Fenster: im Zyklus gibt es für jedes w ein Fenster mit w·O ≤ p·o_w, das zugleich 3^(o_w)·2^O ≤ 2^w·2^p erfüllt, und eines mit p·o_w ≤ w·O. |
| `Collatz/PlusOneGrowth.lean` | Satz 111: Plus-Eins-Wachstum 2^o·(T^w x + 1) ≤ 3^o·(x + 1) für alle x, w; im Zyklus 2^O·(T^j n + 1) ≤ 3^O·(n + 1), also Max + 1 ≤ (3/2)^O·(Min + 1). |
| `Collatz/MaxPrefix.lean` | Satz 112: Ist n ≥ 1 Maximum seiner Vorwärtsbahn, gilt 3^(oddsT w n) ≤ 2^w für jedes w; insbesondere ist n gerade. |
| `Collatz/MinPrefix.lean` | Satz 113: 2^w·(T^w x + 1) ≤ 3^o·(x + 2^e) für alle x, w (o ungerade, e gerade Schritte); am Bahnminimum μ: 2^w·(μ+1) ≤ 3^o·(μ+2^e), Spiegel zu Satz 112. |
| `Collatz/CyclePrefixSandwich.lean` | Satz 114: Zyklus-Sandwich 3^O ≤ 2^p (vom Maximum) und 2^p·(x+1) ≤ 3^O·(x+2^E) für jedes Zyklusglied x, am schärfsten beim Maximum. |
| `Collatz/MinSuffix.lean` | Satz 115: Suffix-Bedingungen: jedes Fenster, das am Zyklusminimum endet, hat 3^o ≤ 2^w; Fenster, die am Maximum enden, erfüllen 2^w·(M+1) ≤ 3^o·(M+2^e). |
| `Collatz/ExtremeWindows.lean` | Satz 116: Abstieg Max→Min erfüllt 3^o·M ≤ 2^w·μ, Aufstieg Min→Max erfüllt 2^o'·(M+1) ≤ 3^o'·(μ+1); zusammen begrenzen beide Bögen die Spreizung. |
| `Collatz/WindowDichotomy.lean` | Satz 117: Vorzeichen-Dichotomie: fallendes Fenster ⇒ 3^o ≤ 2^w; steigendes Fenster mit Start x ≥ 2^e ⇒ 2^w ≤ 2·3^o. |
| `Collatz/CyclePinned.lean` | Satz 118: Zyklus mit einem Glied x ≥ 2^E hat 3^O ≤ 2^p ≤ 2·3^O, die Länge p ist durch O festgelegt. |
| `Collatz/DescentThreshold.lean` | Satz 119: Fenster-Sandwich 3^o·x ≤ 2^w·T^w x < 3^o·(x+2^e) und explizite Absinkschwelle: 3^o(x+2^e) ≤ 2^w·x ⇒ T^w x < x. |
| `Collatz/EventualDescent.lean` | Satz 120: Absinkgarantie für kontrahierende Fenster: 3^o < 2^w und x ≥ 3^o·2^(w-o) ⇒ T^w x < x (allgemeiner 3^o·2^e ≤ (2^w−3^o)·x). |
| `Collatz/SignDetermined.lean` | Satz 121: Der Paritätsvektor bestimmt das Vorzeichen: T^w x < x ⇒ 3^o < 2^w (immer), und für x ≥ 3^o·2^(w-o) gilt T^w x < x ⇔ 3^o < 2^w. |
| `Collatz/CycleBelowThreshold.lean` | Satz 122: Jedes Zyklenglied x ≥ 1 (Länge p ≥ 1, O ungerade Schritte) erfüllt x < 3^O·2^(p−O); dazu 3^O ≠ 2^p. |
| `Collatz/CycleSharpBound.lean` | Satz 123: Scharfe Zyklenschranke: Ist 2^p = 3^O + d, so gilt für jedes Zyklenglied d·x + 2^p ≤ 3^O·2^(p−O). |
| `Collatz/CycleBracket.lean` | Satz 124: Zweiseitige Zyklenklammer: Jedes Zyklenglied x_j erfüllt 3^O − 2^O ≤ d·x_j und d·x_j + 2^p ≤ 3^O·2^(p−O) (d = 2^p − 3^O). |
| `Collatz/CycleNoThree.lean` | Satz 125: Kein Glied eines positiven Zyklus ist durch 3 teilbar (jeder solche Zyklus hat mindestens einen ungeraden Schritt). |
| `Collatz/CycleMinPred.lean` | Satz 126: Das Glied vor dem Zyklenminimum m ist genau 2m (der Schritt davor ist immer ein Halbierungsschritt). |
| `Collatz/CycleMinPred2.lean` | Satz 127: Das Glied zwei Schritte vor dem Zyklenminimum m ist 4m oder die ungerade Zahl (4m−1)/3; letzteres nur bei m ≡ 1 (mod 3). |
| `Collatz/CycleMinMod16.lean` | Satz 128: Das Minimum m ≥ 2 einer Bahn (z. B. eines Zyklus) erfüllt m ≡ 3 (mod 4) und m ≢ 3 (mod 16), also m ≡ 7, 11 oder 15 (mod 16). |
| `Collatz/CycleMinRise.lean` | Satz 129: Vom Bahnminimum m ≥ 2 aus sind die ersten zwei Schritte ungerade (steigend), T²(m) = (9m+5)/4. |
| `Collatz/CycleMinMod32.lean` | Satz 130: Das Bahnminimum m ≥ 2 liegt in einer der Klassen 7, 15, 27, 31 mod 32 (11 und 23 fallen in 5 Schritten unter m). |
| `Collatz/CycleMinMod128.lean` | Satz 131: Das Bahnminimum m ≥ 2 liegt in 13 von 128 Restklassen (7, 15, 59 mod 128 fallen in 7 Schritten unter m). |
| `Collatz/MinResidueCriterion.lean` | Satz 132: Allgemeines Restklassen-Kriterium: Ist 3^o < 2^k und T^k(r) < r für den Vertreter r, so ist keine Zahl ≡ r mod 2^k ein Bahnminimum (Sätze 128–131 als Einzelfälle). |
| `Collatz/MaxResidueCriterion.lean` | Satz 133: Duales Kriterium für Bahnmaxima: Ist 2^k ≤ 3^o und r < T^k(r), so ist keine Zahl ≡ r mod 2^k ein Bahnmaximum; Korollar: ein Zyklenmaximum ist gerade und ≢ 6 mod 8. |
| `Collatz/ExtremeBounds.lean` | Satz 134: Quantitative Restklassen-Schranken: Bahnminimum m ≡ r mod 2^k mit 3^o ≤ 2^k erfüllt r + (2^k − 3^o)·⌊m/2^k⌋ ≤ T^k(r) (dual für Maxima); in kontrahierenden Klassen nur endlich viele Bahnminima; Korollar: Bahnminimum ≡ 1 mod 4 ist 1. |
| `Collatz/SmallestRepresentative.lean` | Satz 135: Prinzip des kleinsten Vertreters: Ist 3^o < 2^k und 3^o − 2^o < (2^k − 3^o)·2^o, so fällt jedes n ≥ 2^k nach k Schritten; stets erfüllt bei 2·3^o ≤ 2^k. Bahnminima in stark kontrahierenden Fenstern sind < 2^k. Grenzfall 3^o ≈ 2^k ist eine Baker-Frage. |
| `Collatz/SmallestRepSharp.lean` | Satz 136: Schärfe von Satz 135: n = 2^E·(2^(O+1)−1) hat O ungerade Schritte und T^(E+O)(n) = 2·3^O − 1; ist 2·(2^k − 3^O) < 2^E, fällt dieses n ≥ 2^k nicht. Das Prinzip des kleinsten Vertreters ist bis auf Faktor 2 äquivalent zu 2^k − 3^O ≳ (3/2)^O (Baker-Typ). |
| `Collatz/CycleStrongBelow.lean` | Satz 137: Ein Zyklus T^p(x) = x mit 2·3^O ≤ 2^p (allgemeiner unter der Bedingung von Satz 135) hat x < 2^p; um den Faktor (3/2)^O schärfer als Satz 122. Kein Zyklenausschluss (dreifache Runde 1→2). |
| `Collatz/PowerGap.lean` | Satz 138: Elementare Lücke: k ≥ 3 und 3^O < 2^k ⇒ 2^k − 3^O ≥ 5 (Parität, mod 3, mod 8 / Gersonides). Folgerung: Das Prinzip des kleinsten Vertreters gilt für alle Fenster mit k ≥ 3 und O ≤ 4. |
| `Collatz/MinPrefixDichotomy.lean` | Satz 139: Dichotomie der Anfangsfenster am Bahnminimum: Ist m Bahnminimum und 2^k ≤ m, so wächst das Fenster (2^k ≤ 3^O) oder die Diophantische Ungleichung (2^k − 3^O + 1)·2^O ≤ 3^O gilt. Für O ≤ 4 und k ≥ 3 ist nur der erste Fall möglich. Ehrlich: in diesem Bereich gleichwertig zu Satz 113, kein Zyklenausschluss. |
| `Collatz/PowerGap13.lean` | Satz 140: Elementare Lücke 13: k ≥ 6 und 3^O < 2^k ⇒ 2^k − 3^O ≥ 13 (scharf bei 256 − 243), bewiesen über Restklassen modulo 5440 = 64·5·17. Folgerung: Prinzip des kleinsten Vertreters für alle Fenster mit k ≥ 6 und O ≤ 6; am Bahnminimum wächst jedes solche Fenster. |
| `Collatz/PowerGap269.lean` | Satz 141: Elementare Lücke 269: k ≥ 9 und 3^O < 2^k ⇒ 2^k − 3^O ≥ 269 (scharf bei 512 − 243), über Restklassen modulo 512·17·257. Folgerung: Prinzip des kleinsten Vertreters für k ≥ 9 und O ≤ 13; am Bahnminimum wächst jedes solche Fenster. |
| `Collatz/StoppingAgree22.lean` | Satz 142: Stoppzeit = Koeffizienten-Stoppzeit für alle Fensterlängen 1 ≤ k ≤ 22 und jedes n ≥ 2^k: T^k(n) < n ⟺ 3^o < 2^k (Terras-Vermutung in diesem Bereich). Am Minimum einer Bahn mit m ≥ 2^22 sind alle Anfangsfenster der Länge 1..22 nicht kontrahierend. |
| `Collatz/PowerGap72023.lean` | Satz 143: Elementare Lücke 72023: k ≥ 17 und 3^O < 2^k ⇒ 2^k − 3^O ≥ 72023 (scharf bei 2^17 − 3^10), über Restklassen modulo 2^17·17·257·65537 (65536 Restklassen in 16 Blöcken). Folgerungen: Prinzip des kleinsten Vertreters für O ≤ 27; Stoppzeit = Koeffizienten-Stoppzeit für alle Fensterlängen k ≤ 44 und n ≥ 2^k. |
| `Collatz/CycleBelow44.lean` | Satz 144: Jedes Glied eines Zyklus der Länge 1 ≤ p ≤ 44 ist kleiner als 2^p (aus Satz 143). Dazu die ehrliche Grenze der Lückenleiter: die Fast-Lösung 2^18 = 3^11 + 84997 erzeugt Scheinlösungen in allen billigen Moduln. |
| `Collatz/CyclePeriodWord.lean` | Satz 145: Für einen Zyklus-Startpunkt x ≥ 1 der Länge p gilt T^d(x) = x genau dann, wenn das Paritätswort unter zyklischer Verschiebung um d gleich bleibt. Folgerung: Ein Zyklus mit primitivem Wort hat exakte Minimalperiode p. |
| `Collatz/CycleScaled.lean` | Satz 146: Mit D = 2^p − 3^O gilt D·x_j = c_p(x_j) für alle Glieder; die Ordnung der Glieder ist die Ordnung ihrer c-Werte, und die c-Werte bilden einen Zyklus der 3n+D-Abbildung T_D (T_D(D·x) = D·T(x) für ungerades D). |
| `Collatz/WordTD.lean` | Satz 147: Jedes Wort w mit 3^O < 2^p trägt rein kombinatorisch einen Zyklus der 3n+D-Abbildung (D = 2^p − 3^O) auf den c-Werten seiner Drehungen. Teilt D den Wert c(w), so ist c(w)/D ein 3n+1-Zyklus; umgekehrt teilt D den c-Wert jedes 3n+1-Zyklus. |
| `Collatz/SmallOddCycles.lean` | Satz 148: Jedes Glied eines Zyklus mit höchstens zwei ungeraden Schritten ist 1 oder 2, für jede Länge p (über die Teilbarkeit aus Satz 147: c(w) = 2^i bzw. 3·2^i + 2^j). |
| `Collatz/FourOddCycles.lean` | Satz 149: Jedes Glied eines Zyklus mit höchstens vier ungeraden Schritten ist 1 oder 2, für jede Länge p. Das Zyklenminimum ist ungerade und nicht durch 3 teilbar; mit der Böhm–Sontacchi-Schranke folgt m < 5, also m = 1 (Ausnahmen p ≤ 8 per endlicher Prüfung). |
| `Collatz/EightOddCycles.lean` | Satz 150: Zyklen mit höchstens acht ungeraden Schritten sind trivial, für jede Länge p. Ein nichttriviales Zyklenminimum ist ≥ 31 (Restklassen mod 128 und mod 3); dann folgt p ≤ 14, und Zyklen der Länge ≤ 14 werden endlich geprüft. |
| `Collatz/CycleMinBound.lean` | Satz 151: Zyklen mit höchstens 28 ungeraden Schritten sind trivial, für jede Länge p. Ein Zyklenminimum fällt nie unter sich; jede Zahl 2 ≤ n < 2^20 tut es (Kernel-Prüfung). Also ist ein nichttriviales Minimum ≥ 2^20, und mit der Böhm–Sontacchi-Schranke folgt für jedes O ≤ 28 ein Widerspruch. |
| `Collatz/CycleMinDefs.lean`, `Collatz/CycleMinChunk0.lean` … `CycleMinChunk15.lean` | Abstiegsprüfer `dscChk` mit Korrektheitsbeweis und die 16 Prüfblöcke zu je 2^16 Zahlen für Satz 151. |
| `Collatz/CycleTransfer.lean` | Satz 152 (Übertragungsprinzip): Fällt jede Zahl 2 ≤ n < B unter sich und erfüllt O die Zahlbedingung B·2^O·3^O < 2^q·(B·2^O + 2^O − 3^O) (2^q kleinste Zweierpotenz über 3^O), so ist jeder Zyklus mit O ungeraden Schritten trivial, für jede Länge. |
| `Collatz/CycleLengthRigid.lean` | Satz 153 (Längenstarrheit): Hat ein Zyklus mit O ungeraden Schritten ein Glied x mit 2·3^O ≤ x·2^O, so ist 2^p < 2·3^O, also p die kürzestmögliche Länge. Mit Satz 151: nichttriviale Zyklen mit O ≤ 32 hätten die kürzeste Länge. |
| `Collatz/CycleSmallProfile.lean` | Satz 154: Steckbrief der Zyklen mit höchstens 32 ungeraden Schritten. Ein nichttrivialer solcher Zyklus hat entweder O = 29, p = 46 und Minimum in [2^20, 5174656], oder O = 32, p = 51 und Minimum in [2^20, 2436217]. O = 30, 31 sind schon mit B = 2^20 ausgeschlossen. |
| `Collatz/CycleWindowNarrow.lean` | Satz 155: In den zwei Restfällen liegt jedes Zyklenglied in einem engen Fenster: O = 29 in [2^20, 5174656] (kein Glied durch 8 teilbar), O = 32 in [2^20, 2436217] (kein Glied durch 4 teilbar, nie zwei gerade Schritte hintereinander). |
| `Collatz/MinProductBound.lean` | Satz 156: Produktschranke (Verallgemeinerung von Satz 91) 2^p · m^O ≤ (3m+1)^O für jeden Zyklus mit Minimum m. Satz 157: Jeder Zyklus mit weniger als 2966 ungeraden Schritten ist trivial. |
| `Collatz/MinProductTransfer.lean` | Satz 158: Übertragungsprinzip II. Abstieg unter B plus Produktschranke schliesst alle Zyklen mit weniger als N ungeraden Schritten aus, sobald eine endliche Zahlbedingung gilt (B = 2^20 gibt N = 2966). |
| `Collatz/OddDensityUniform.lean` | Satz 159: Fällt m ≥ 2 nie unter sich, so gilt für jedes k: 306·k ≤ 485·(ungerade Schritte unter den ersten k). Mindestens 63.09 % ungerade Schritte in jedem Anfangsstück, ohne Auswahlaxiom. |
| `Collatz/DoubleOddUniform.lean` | Satz 160: Für jedes Bahnminimum m ≥ 2 und jedes J gilt 127·J ≤ 485·(Doppel-Aufstiege + 1), also mindestens 26.18 % statt 25 % (Satz 64), ohne Auswahlaxiom. |
| `Collatz/MaxProductBound.lean` | Satz 161: Produkt-Sandwich (3M+1)^O ≤ 2^p·M^O für jede obere Schranke M eines Zyklus, daraus O·3^O ≤ 3M(2^p − 3^O): das Maximum ist mindestens O·3^(O−1)/(2^p − 3^O). |
| `Collatz/HarmonicCycle.lean` | Satz 162: Kehrwertsumme eines Zyklus, ∑ 1/x ≤ 3(2^p − 3^O)/3^O über die ungeraden Glieder; Zählform: höchstens 3y(2^p − 3^O)/3^O ungerade Glieder ≤ y; Satz 161 als Spezialfall y = M. |
| `Collatz/FourKids.lean` | Vier Kinder pro Knoten (Satz 46): mit c ist auch 64c+21 Vorfahre; C(t,a)·C(t,h) verschiedene Zahlen ≤ 5·6^a·22^(t−a)·64^h erreichen die 1, Exponent ≈ 0.374; ebenso für Gegenbeispiele |
| `Collatz/Krasikov.lean` | Rückwärtsbaum mit Buchführung modulo 3^J (Methode von Krasikov): allgemeiner Zählsatz aus einer Tabelle (Zertifikat) und Block-Iteration für alle Grössen |
| `Collatz/KrasikovFast.lean` | Zeilenweise Tabellenrechnung `fastNext` (verschieben, addieren, Minimum), bewiesen gleich `nextT`, für den Kernel etwa 25-mal schneller |
| `Collatz/KrasikovData5.lean`, `Collatz/KrasikovB5.lean` … `KrasikovB50.lean` | Zwischenstände der Tabelle (Klassen mod 243, E ≤ 14, S ≤ 163) und ihre Nachrechnung in zehn Etappen (je decide +kernel, ~30 s) |
| `Collatz/KrasikovBound.lean` | Satz 47: für jedes k gibt es 58525359050790615^k verschiedene Zahlen ≤ 5·(2^163/3^50)^k, die die 1 erreichen, also etwa x^0.665; ebenso für Gegenbeispiele |
| `Collatz/OneCycle.lean` | 1-Zyklen (Steiner-Typ): Gleichung n·(2^(o+e) − 3^o) = 3^o − 2^o; kein nichttrivialer 1-Zyklus mit o ≤ 30 000 ungeraden Schritten |
| `Collatz/Counterexample.lean` | Steckbrief eines Gegenbeispiels (kleinstes Glied ≥ 2^22, offene Klasse mod 2^20, mindestens 14 ungerade unter den ersten 22 Schritten); Vermutung für `T` ⇔ Vermutung für die Collatz-Abbildung |
| `Collatz/Variants.lean` | Varianten qn+1: unter 5n+1 erreicht die 13 nie die 1 (Zyklus), unter n+1 erreicht jede Zahl die 1 |
| `Collatz/Dichotomy.lean` | Vermutung ⇔ alle Folgen beschränkt und kein nichttrivialer Zyklus (mit Schubfachprinzip) |
| `Collatz/CycleLength.lean` | Jeder nichttriviale Zyklus hat mindestens 971 ungerade Glieder und 2510 Schritte |
| `Collatz/CycleCheck.lean` | Schnelle Kernel-Prüfung der Zyklus-Ungleichung (Potenzen laufen mit) und allgemeine Schranke `cycle_odd_gt` |
| `Collatz/VerifiedHuge.lean` (+ `VerifiedHugeA`–`H`) | Nachrechnen nur in den offenen Klassen mod 2^16: alle Zahlen unter 2^22 fallen ab (64 Blöcke) |
| `Collatz/VerifiedHugeAll.lean` | Alle `n < 2^22` erreichen die 1; ein weiterer Zyklus enthält nur Zahlen ≥ 2^22 und hat ≥ 7621 ungerade Glieder und ≥ 19 700 Schritte; das kleinste Glied eines Gegenbeispiels liegt in einer offenen Klasse mod 2^20 |
| `Collatz/Verified24.lean` (+ `V24/F00`–`F31`) | Nachrechnen nur in den 27 328 offenen Klassen mod 2^20: alle Zahlen von 2^22 bis 2^24 fallen ab (128 Blöcke) |
| `Collatz/Verified24All.lean` | Alle `n < 2^24` erreichen die 1; ein weiterer Zyklus enthält nur Zahlen ≥ 2^24 und hat ≥ 12 276 ungerade Glieder und ≥ 31 733 Schritte |
| `Collatz/Verified25.lean` (+ `V25/G00`–`G63`) | Dasselbe von 2^24 bis 2^25 (128 Blöcke in 64 Dateien) |
| `Collatz/Verified25All.lean`, `CycleShape25.lean` | Alle `n < 2^25` erreichen die 1; ein weiterer Zyklus hat ≥ 14 271 ungerade Glieder, ≥ 36 890 Schritte, Länge 1719a + 35 171b |
| `Collatz/Verified26.lean` (+ `V26/H000`–`H255`) | Dasselbe von 2^25 bis 2^26 (256 Dateien mit je 256 Klassen) |
| `Collatz/Verified26All.lean`, `CycleShape26.lean` | Alle `n < 2^26` erreichen die 1; ein weiterer Zyklus hat ≥ 14 936 ungerade Glieder, ≥ 38 609 Schritte, Länge 1719a + 36 890b |
| `Collatz/Verified27.lean` (+ `V27/I000`–`I511`) | Dasselbe von 2^26 bis 2^27 (512 Dateien mit je 128 Klassen, in der CI in acht parallelen Jobs) |
| `Collatz/Verified27All.lean`, `CycleShape27.lean` | Alle `n < 2^27` erreichen die 1; ein weiterer Zyklus hat ≥ 15 601 ungerade Glieder, ≥ 40 328 Schritte, Länge 1719a + 38 609b |
| `Collatz/CycleShape.lean` | Form eines weiteren Zyklus über Stern-Brocot-Nachbarn: o = 665a + 11 611b ungerade Glieder, Länge 1719a + 30 014b mit a, b ≥ 1 |
| `Collatz/Binomial.lean` | Binomialverteilung der ungeraden Schritte: genau C(k, j) Klassen mod 2^k haben j ungerade unter den ersten k Schritten; Σ x^o = (1+x)^k |
| `Collatz/CoeffStopping.lean` | Koeffizienten-Stoppzeit τ ≤ Stoppzeit σ, Gleichheit für grosse n; Terras' Vermutung σ = τ (offen) würde alle weiteren T-Zyklen ausschliessen |
| `Collatz/ModThree.lean` | Vielfache von 3 kommen nur im Halbierungs-Anfangsstück vor; kein Zyklus enthält ein Vielfaches von 3 |
| `Collatz/Negative.lean` | Collatz auf ganzen Zahlen: drei Zyklen bei negativen Zahlen (-1, -5, -17), ein Beweis muss Positivität benutzen |
| `Collatz/CycleUnique.lean` | Böhm–Sontacchi: zu jedem Paritätsvektor gehört höchstens ein Zyklus, und auf Zyklen gilt 3^o < 2^p |
