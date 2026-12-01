(* ================================================================= *)
(* Phase 75 (companion): the factored closed identities of the     *)
(* twenty-ninth descent's tail (front offsets S75f1-f3, the TOP28     *)
(* S-identities in ATOM form, the band floor NUM75k, and the      *)
(* closing bridges NUM75m / NUM75n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind43c* components.       *)
(* The five S-identities NUM75b / NUM75e' / NUM75f' / NUM75i' /   *)
(* NUM75j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~8.52 x 10^12).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind43c1 Grind43c2 Grind43c3 Grind43c4 Grind43c5 Grind43c6 Grind43c7 Grind43c8 Grind43c9 Grind43c10 Grind43c11 Grind43c12 Grind43c13 Grind43c14.

Lemma S75f1 : 4258174892345 = (4258174892346 - 1).
Proof.
  rewrite (Nat.div_mod_eq (4258174892345) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((4258174892346 - 1)) 1048576) at 1.
  rewrite D75f1X, M75f1X, D75f1Y, M75f1Y. reflexivity.
Qed.

Lemma S75f2 : 4258174892345 = S (S (S 4258174892342)).
Proof.
  rewrite (Nat.div_mod_eq (4258174892345) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 4258174892342))) 1048576) at 1.
  rewrite D75f2X, M75f2X, D75f2Y, M75f2Y. reflexivity.
Qed.

Lemma S75f3 : 4258174892346 = S (S (S (S 4258174892342))).
Proof.
  rewrite (Nat.div_mod_eq (4258174892346) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 4258174892342)))) 1048576) at 1.
  rewrite D75f3X, M75f3X, D75f3Y, M75f3Y. reflexivity.
Qed.

Lemma NUM75h : 8516349784690 = (8516349784691 - 1).
Proof.
  rewrite (Nat.div_mod_eq (8516349784690) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((8516349784691 - 1)) 1048576) at 1.
  rewrite D75hX, M75hX, D75hY, M75hY. reflexivity.
Qed.

Lemma NUM75b : 4577375063547 = S 4577375063546.
Proof.
  rewrite (Nat.div_mod_eq (4577375063547) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4577375063546) 1048576) at 1.
  rewrite D75bX, M75bX, D75bY, M75bY. reflexivity.
Qed.

Lemma NUM75e' : 8516349784691 = S 8516349784690.
Proof.
  rewrite (Nat.div_mod_eq (8516349784691) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 8516349784690) 1048576) at 1.
  rewrite D75eX, M75eX, D75eY, M75eY. reflexivity.
Qed.

Lemma NUM75f' : 8516349784692 = S (S 8516349784690).
Proof.
  rewrite (Nat.div_mod_eq (8516349784692) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 8516349784690)) 1048576) at 1.
  rewrite D75fpX, M75fpX, D75fpY, M75fpY. reflexivity.
Qed.

Lemma NUM75g : 4577375063548 = S 4577375063547.
Proof.
  rewrite (Nat.div_mod_eq (4577375063548) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4577375063547) 1048576) at 1.
  rewrite D75gX, M75gX, D75gY, M75gY. reflexivity.
Qed.

Lemma NUM75i' : 8516349784690 = S 8516349784689.
Proof.
  rewrite (Nat.div_mod_eq (8516349784690) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 8516349784689) 1048576) at 1.
  rewrite D75iX, M75iX, D75iY, M75iY. reflexivity.
Qed.

Lemma NUM75j' : 8516349784691 = S (S 8516349784689).
Proof.
  rewrite (Nat.div_mod_eq (8516349784691) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 8516349784689)) 1048576) at 1.
  rewrite D75jX, M75jX, D75jY, M75jY. reflexivity.
Qed.

Lemma NUM75k : 8516349784690 = (8516349784691 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (8516349784690) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((8516349784691 + 2) - 3) 1048576) at 1.
  rewrite D75kX, M75kX, D75kY, M75kY. reflexivity.
Qed.

Lemma NUM75m : 8516349784694 = S (8516349784691 + 2).
Proof.
  rewrite (Nat.div_mod_eq (8516349784694) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (8516349784691 + 2)) 1048576) at 1.
  rewrite D75mX, M75mX, D75mY, M75mY. reflexivity.
Qed.

Lemma NUM75n : 8516349784692 = S 8516349784691.
Proof.
  rewrite (Nat.div_mod_eq (8516349784692) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 8516349784691) 1048576) at 1.
  rewrite D75nX, M75nX, D75nY, M75nY. reflexivity.
Qed.

Lemma NUM75m2 : 4258174892346 = S 4258174892345.
Proof.
  rewrite (Nat.div_mod_eq (4258174892346) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4258174892345) 1048576) at 1.
  rewrite D75m2X, M75m2X, D75m2Y, M75m2Y. reflexivity.
Qed.

