(* ================================================================= *)
(* Phase 72 (companion): the factored closed identities of the     *)
(* twenty-sixth descent's tail (front offsets S72f1-f3, the TOP25     *)
(* S-identities in ATOM form, the band floor NUM72k, and the      *)
(* closing bridges NUM72m / NUM72n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind40c* components.       *)
(* The five S-identities NUM72b / NUM72e' / NUM72f' / NUM72i' /   *)
(* NUM72j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~9.04 x 10^11).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind40c1 Grind40c2 Grind40c3 Grind40c4 Grind40c5 Grind40c6 Grind40c7 Grind40c8 Grind40c9 Grind40c10 Grind40c11 Grind40c12 Grind40c13 Grind40c14.

Lemma S72f1 : 448515424901 = (448515424902 - 1).
Proof.
  rewrite (Nat.div_mod_eq (448515424901) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((448515424902 - 1)) 1048576) at 1.
  rewrite D72f1X, M72f1X, D72f1Y, M72f1Y. reflexivity.
Qed.

Lemma S72f2 : 448515424901 = S (S (S 448515424898)).
Proof.
  rewrite (Nat.div_mod_eq (448515424901) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 448515424898))) 1048576) at 1.
  rewrite D72f2X, M72f2X, D72f2Y, M72f2Y. reflexivity.
Qed.

Lemma S72f3 : 448515424902 = S (S (S (S 448515424898))).
Proof.
  rewrite (Nat.div_mod_eq (448515424902) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 448515424898)))) 1048576) at 1.
  rewrite D72f3X, M72f3X, D72f3Y, M72f3Y. reflexivity.
Qed.

Lemma NUM72h : 904006860900 = (904006860901 - 1).
Proof.
  rewrite (Nat.div_mod_eq (904006860900) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((904006860901 - 1)) 1048576) at 1.
  rewrite D72hX, M72hX, D72hY, M72hY. reflexivity.
Qed.

Lemma NUM72b : 658375001412 = S 658375001411.
Proof.
  rewrite (Nat.div_mod_eq (658375001412) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 658375001411) 1048576) at 1.
  rewrite D72bX, M72bX, D72bY, M72bY. reflexivity.
Qed.

Lemma NUM72e' : 904006860901 = S 904006860900.
Proof.
  rewrite (Nat.div_mod_eq (904006860901) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 904006860900) 1048576) at 1.
  rewrite D72eX, M72eX, D72eY, M72eY. reflexivity.
Qed.

Lemma NUM72f' : 904006860902 = S (S 904006860900).
Proof.
  rewrite (Nat.div_mod_eq (904006860902) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 904006860900)) 1048576) at 1.
  rewrite D72fpX, M72fpX, D72fpY, M72fpY. reflexivity.
Qed.

Lemma NUM72g : 658375001413 = S 658375001412.
Proof.
  rewrite (Nat.div_mod_eq (658375001413) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 658375001412) 1048576) at 1.
  rewrite D72gX, M72gX, D72gY, M72gY. reflexivity.
Qed.

Lemma NUM72i' : 904006860900 = S 904006860899.
Proof.
  rewrite (Nat.div_mod_eq (904006860900) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 904006860899) 1048576) at 1.
  rewrite D72iX, M72iX, D72iY, M72iY. reflexivity.
Qed.

Lemma NUM72j' : 904006860901 = S (S 904006860899).
Proof.
  rewrite (Nat.div_mod_eq (904006860901) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 904006860899)) 1048576) at 1.
  rewrite D72jX, M72jX, D72jY, M72jY. reflexivity.
Qed.

Lemma NUM72k : 904006860900 = (904006860901 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (904006860900) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((904006860901 + 2) - 3) 1048576) at 1.
  rewrite D72kX, M72kX, D72kY, M72kY. reflexivity.
Qed.

Lemma NUM72m : 904006860904 = S (904006860901 + 2).
Proof.
  rewrite (Nat.div_mod_eq (904006860904) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (904006860901 + 2)) 1048576) at 1.
  rewrite D72mX, M72mX, D72mY, M72mY. reflexivity.
Qed.

Lemma NUM72n : 904006860902 = S 904006860901.
Proof.
  rewrite (Nat.div_mod_eq (904006860902) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 904006860901) 1048576) at 1.
  rewrite D72nX, M72nX, D72nY, M72nY. reflexivity.
Qed.

Lemma NUM72m2 : 448515424902 = S 448515424901.
Proof.
  rewrite (Nat.div_mod_eq (448515424902) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 448515424901) 1048576) at 1.
  rewrite D72m2X, M72m2X, D72m2Y, M72m2Y. reflexivity.
Qed.

