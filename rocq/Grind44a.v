(* ================================================================= *)
(* Phase 76 (companion): the factored closed identities of the     *)
(* thirtieth descent's tail (front offsets S76f1-f3, the TOP29     *)
(* S-identities in ATOM form, the band floor NUM76k, and the      *)
(* closing bridges NUM76m / NUM76n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind44c* components.       *)
(* The five S-identities NUM76b / NUM76e' / NUM76f' / NUM76i' /   *)
(* NUM76j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~1.87 x 10^13).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind44c1 Grind44c2 Grind44c3 Grind44c4 Grind44c5 Grind44c6 Grind44c7 Grind44c8 Grind44c9 Grind44c10 Grind44c11 Grind44c12 Grind44c13 Grind44c14.

Lemma S76f1 : 8516349784693 = (8516349784694 - 1).
Proof.
  rewrite (Nat.div_mod_eq (8516349784693) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((8516349784694 - 1)) 1048576) at 1.
  rewrite D76f1X, M76f1X, D76f1Y, M76f1Y. reflexivity.
Qed.

Lemma S76f2 : 8516349784693 = S (S (S 8516349784690)).
Proof.
  rewrite (Nat.div_mod_eq (8516349784693) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 8516349784690))) 1048576) at 1.
  rewrite D76f2X, M76f2X, D76f2Y, M76f2Y. reflexivity.
Qed.

Lemma S76f3 : 8516349784694 = S (S (S (S 8516349784690))).
Proof.
  rewrite (Nat.div_mod_eq (8516349784694) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 8516349784690)))) 1048576) at 1.
  rewrite D76f3X, M76f3X, D76f3Y, M76f3Y. reflexivity.
Qed.

Lemma NUM76h : 18687013175380 = (18687013175381 - 1).
Proof.
  rewrite (Nat.div_mod_eq (18687013175380) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((18687013175381 - 1)) 1048576) at 1.
  rewrite D76hX, M76hX, D76hY, M76hY. reflexivity.
Qed.

Lemma NUM76b : 11684714049078 = S 11684714049077.
Proof.
  rewrite (Nat.div_mod_eq (11684714049078) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 11684714049077) 1048576) at 1.
  rewrite D76bX, M76bX, D76bY, M76bY. reflexivity.
Qed.

Lemma NUM76e' : 18687013175381 = S 18687013175380.
Proof.
  rewrite (Nat.div_mod_eq (18687013175381) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 18687013175380) 1048576) at 1.
  rewrite D76eX, M76eX, D76eY, M76eY. reflexivity.
Qed.

Lemma NUM76f' : 18687013175382 = S (S 18687013175380).
Proof.
  rewrite (Nat.div_mod_eq (18687013175382) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 18687013175380)) 1048576) at 1.
  rewrite D76fpX, M76fpX, D76fpY, M76fpY. reflexivity.
Qed.

Lemma NUM76g : 11684714049079 = S 11684714049078.
Proof.
  rewrite (Nat.div_mod_eq (11684714049079) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 11684714049078) 1048576) at 1.
  rewrite D76gX, M76gX, D76gY, M76gY. reflexivity.
Qed.

Lemma NUM76i' : 18687013175380 = S 18687013175379.
Proof.
  rewrite (Nat.div_mod_eq (18687013175380) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 18687013175379) 1048576) at 1.
  rewrite D76iX, M76iX, D76iY, M76iY. reflexivity.
Qed.

Lemma NUM76j' : 18687013175381 = S (S 18687013175379).
Proof.
  rewrite (Nat.div_mod_eq (18687013175381) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 18687013175379)) 1048576) at 1.
  rewrite D76jX, M76jX, D76jY, M76jY. reflexivity.
Qed.

Lemma NUM76k : 18687013175380 = (18687013175381 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (18687013175380) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((18687013175381 + 2) - 3) 1048576) at 1.
  rewrite D76kX, M76kX, D76kY, M76kY. reflexivity.
Qed.

Lemma NUM76m : 18687013175384 = S (18687013175381 + 2).
Proof.
  rewrite (Nat.div_mod_eq (18687013175384) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (18687013175381 + 2)) 1048576) at 1.
  rewrite D76mX, M76mX, D76mY, M76mY. reflexivity.
Qed.

Lemma NUM76n : 18687013175382 = S 18687013175381.
Proof.
  rewrite (Nat.div_mod_eq (18687013175382) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 18687013175381) 1048576) at 1.
  rewrite D76nX, M76nX, D76nY, M76nY. reflexivity.
Qed.

Lemma NUM76m2 : 8516349784694 = S 8516349784693.
Proof.
  rewrite (Nat.div_mod_eq (8516349784694) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 8516349784693) 1048576) at 1.
  rewrite D76m2X, M76m2X, D76m2Y, M76m2Y. reflexivity.
Qed.

