(* ================================================================= *)
(* Phase 70 (companion): the factored closed identities of the     *)
(* twenty-fourth descent's tail (front offsets S70f1-f3, the TOP22     *)
(* S-identities in ATOM form, the band floor NUM70k, and the      *)
(* closing bridges NUM70m / NUM70n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind38c* components.       *)
(* The five S-identities NUM70b / NUM70e' / NUM70f' / NUM70i' /   *)
(* NUM70j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~2.24 x 10^11).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind38c1 Grind38c2 Grind38c3 Grind38c4 Grind38c5 Grind38c6 Grind38c7 Grind38c8 Grind38c9 Grind38c10 Grind38c11 Grind38c12 Grind38c13 Grind38c14.

Lemma S70f1 : 105259407757 = (105259407758 - 1).
Proof.
  rewrite (Nat.div_mod_eq (105259407757) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((105259407758 - 1)) 1048576) at 1.
  rewrite D70f1X, M70f1X, D70f1Y, M70f1Y. reflexivity.
Qed.

Lemma S70f2 : 105259407757 = S (S (S 105259407754)).
Proof.
  rewrite (Nat.div_mod_eq (105259407757) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 105259407754))) 1048576) at 1.
  rewrite D70f2X, M70f2X, D70f2Y, M70f2Y. reflexivity.
Qed.

Lemma S70f3 : 105259407758 = S (S (S (S 105259407754))).
Proof.
  rewrite (Nat.div_mod_eq (105259407758) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 105259407754)))) 1048576) at 1.
  rewrite D70f3X, M70f3X, D70f3Y, M70f3Y. reflexivity.
Qed.

Lemma NUM70h : 224257712446 = (224257712447 - 1).
Proof.
  rewrite (Nat.div_mod_eq (224257712446) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((224257712447 - 1)) 1048576) at 1.
  rewrite D70hX, M70hX, D70hY, M70hY. reflexivity.
Qed.

Lemma NUM70b : 149972557538 = S 149972557537.
Proof.
  rewrite (Nat.div_mod_eq (149972557538) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 149972557537) 1048576) at 1.
  rewrite D70bX, M70bX, D70bY, M70bY. reflexivity.
Qed.

Lemma NUM70e' : 224257712447 = S 224257712446.
Proof.
  rewrite (Nat.div_mod_eq (224257712447) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 224257712446) 1048576) at 1.
  rewrite D70eX, M70eX, D70eY, M70eY. reflexivity.
Qed.

Lemma NUM70f' : 224257712448 = S (S 224257712446).
Proof.
  rewrite (Nat.div_mod_eq (224257712448) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 224257712446)) 1048576) at 1.
  rewrite D70fpX, M70fpX, D70fpY, M70fpY. reflexivity.
Qed.

Lemma NUM70g : 149972557539 = S 149972557538.
Proof.
  rewrite (Nat.div_mod_eq (149972557539) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 149972557538) 1048576) at 1.
  rewrite D70gX, M70gX, D70gY, M70gY. reflexivity.
Qed.

Lemma NUM70i' : 224257712446 = S 224257712445.
Proof.
  rewrite (Nat.div_mod_eq (224257712446) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 224257712445) 1048576) at 1.
  rewrite D70iX, M70iX, D70iY, M70iY. reflexivity.
Qed.

Lemma NUM70j' : 224257712447 = S (S 224257712445).
Proof.
  rewrite (Nat.div_mod_eq (224257712447) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 224257712445)) 1048576) at 1.
  rewrite D70jX, M70jX, D70jY, M70jY. reflexivity.
Qed.

Lemma NUM70k : 224257712446 = (224257712447 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (224257712446) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((224257712447 + 2) - 3) 1048576) at 1.
  rewrite D70kX, M70kX, D70kY, M70kY. reflexivity.
Qed.

Lemma NUM70m : 224257712450 = S (224257712447 + 2).
Proof.
  rewrite (Nat.div_mod_eq (224257712450) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (224257712447 + 2)) 1048576) at 1.
  rewrite D70mX, M70mX, D70mY, M70mY. reflexivity.
Qed.

Lemma NUM70n : 224257712448 = S 224257712447.
Proof.
  rewrite (Nat.div_mod_eq (224257712448) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 224257712447) 1048576) at 1.
  rewrite D70nX, M70nX, D70nY, M70nY. reflexivity.
Qed.

Lemma NUM70m2 : 105259407758 = S 105259407757.
Proof.
  rewrite (Nat.div_mod_eq (105259407758) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 105259407757) 1048576) at 1.
  rewrite D70m2X, M70m2X, D70m2Y, M70m2Y. reflexivity.
Qed.

