(* ================================================================= *)
(* Phase 69 (companion): the factored closed identities of the     *)
(* twenty-third descent's tail (front offsets S69f1-f3, the TOP22     *)
(* S-identities in ATOM form, the band floor NUM69k, and the      *)
(* closing bridges NUM69m / NUM69n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind37c* components.       *)
(* The five S-identities NUM69b / NUM69e' / NUM69f' / NUM69i' /   *)
(* NUM69j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~1.05 x 10^11).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind37c1 Grind37c2 Grind37c3 Grind37c4 Grind37c5 Grind37c6 Grind37c7 Grind37c8 Grind37c9 Grind37c10 Grind37c11 Grind37c12 Grind37c13 Grind37c14.

Lemma S69f1 : 52629703877 = (52629703878 - 1).
Proof.
  rewrite (Nat.div_mod_eq (52629703877) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((52629703878 - 1)) 1048576) at 1.
  rewrite D69f1X, M69f1X, D69f1Y, M69f1Y. reflexivity.
Qed.

Lemma S69f2 : 52629703877 = S (S (S 52629703874)).
Proof.
  rewrite (Nat.div_mod_eq (52629703877) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 52629703874))) 1048576) at 1.
  rewrite D69f2X, M69f2X, D69f2Y, M69f2Y. reflexivity.
Qed.

Lemma S69f3 : 52629703878 = S (S (S (S 52629703874))).
Proof.
  rewrite (Nat.div_mod_eq (52629703878) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 52629703874)))) 1048576) at 1.
  rewrite D69f3X, M69f3X, D69f3Y, M69f3Y. reflexivity.
Qed.

Lemma NUM69h : 105259407754 = (105259407755 - 1).
Proof.
  rewrite (Nat.div_mod_eq (105259407754) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((105259407755 - 1)) 1048576) at 1.
  rewrite D69hX, M69hX, D69hY, M69hY. reflexivity.
Qed.

Lemma NUM69b : 54204527085 = S 54204527084.
Proof.
  rewrite (Nat.div_mod_eq (54204527085) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 54204527084) 1048576) at 1.
  rewrite D69bX, M69bX, D69bY, M69bY. reflexivity.
Qed.

Lemma NUM69e' : 105259407755 = S 105259407754.
Proof.
  rewrite (Nat.div_mod_eq (105259407755) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 105259407754) 1048576) at 1.
  rewrite D69eX, M69eX, D69eY, M69eY. reflexivity.
Qed.

Lemma NUM69f' : 105259407756 = S (S 105259407754).
Proof.
  rewrite (Nat.div_mod_eq (105259407756) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 105259407754)) 1048576) at 1.
  rewrite D69fpX, M69fpX, D69fpY, M69fpY. reflexivity.
Qed.

Lemma NUM69g : 54204527086 = S 54204527085.
Proof.
  rewrite (Nat.div_mod_eq (54204527086) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 54204527085) 1048576) at 1.
  rewrite D69gX, M69gX, D69gY, M69gY. reflexivity.
Qed.

Lemma NUM69i' : 105259407754 = S 105259407753.
Proof.
  rewrite (Nat.div_mod_eq (105259407754) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 105259407753) 1048576) at 1.
  rewrite D69iX, M69iX, D69iY, M69iY. reflexivity.
Qed.

Lemma NUM69j' : 105259407755 = S (S 105259407753).
Proof.
  rewrite (Nat.div_mod_eq (105259407755) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 105259407753)) 1048576) at 1.
  rewrite D69jX, M69jX, D69jY, M69jY. reflexivity.
Qed.

Lemma NUM69k : 105259407754 = (105259407755 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (105259407754) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((105259407755 + 2) - 3) 1048576) at 1.
  rewrite D69kX, M69kX, D69kY, M69kY. reflexivity.
Qed.

Lemma NUM69m : 105259407758 = S (105259407755 + 2).
Proof.
  rewrite (Nat.div_mod_eq (105259407758) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (105259407755 + 2)) 1048576) at 1.
  rewrite D69mX, M69mX, D69mY, M69mY. reflexivity.
Qed.

Lemma NUM69n : 105259407756 = S 105259407755.
Proof.
  rewrite (Nat.div_mod_eq (105259407756) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 105259407755) 1048576) at 1.
  rewrite D69nX, M69nX, D69nY, M69nY. reflexivity.
Qed.

Lemma NUM69m2 : 52629703878 = S 52629703877.
Proof.
  rewrite (Nat.div_mod_eq (52629703878) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 52629703877) 1048576) at 1.
  rewrite D69m2X, M69m2X, D69m2Y, M69m2Y. reflexivity.
Qed.

