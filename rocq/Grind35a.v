(* ================================================================= *)
(* Phase 67 (companion): the factored closed identities of the     *)
(* twenty-first descent's tail (front offsets S67f1-f3, the TOP20     *)
(* S-identities in ATOM form, the band floor NUM67k, and the      *)
(* closing bridges NUM67m / NUM67n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind35c* components.       *)
(* The five S-identities NUM67b / NUM67e' / NUM67f' / NUM67i' /   *)
(* NUM67j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~1.18 x 10^10).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind35c1 Grind35c2 Grind35c3 Grind35c4 Grind35c5 Grind35c6 Grind35c7 Grind35c8 Grind35c9 Grind35c10 Grind35c11 Grind35c12 Grind35c13 Grind35c14.

Lemma S67f1 : 11761035289 = (11761035290 - 1).
Proof.
  rewrite (Nat.div_mod_eq (11761035289) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((11761035290 - 1)) 1048576) at 1.
  rewrite D67f1X, M67f1X, D67f1Y, M67f1Y. reflexivity.
Qed.

Lemma S67f2 : 11761035289 = S (S (S 11761035286)).
Proof.
  rewrite (Nat.div_mod_eq (11761035289) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 11761035286))) 1048576) at 1.
  rewrite D67f2X, M67f2X, D67f2Y, M67f2Y. reflexivity.
Qed.

Lemma S67f3 : 11761035290 = S (S (S (S 11761035286))).
Proof.
  rewrite (Nat.div_mod_eq (11761035290) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 11761035286)))) 1048576) at 1.
  rewrite D67f3X, M67f3X, D67f3Y, M67f3Y. reflexivity.
Qed.

Lemma NUM67h : 23522070578 = (23522070579 - 1).
Proof.
  rewrite (Nat.div_mod_eq (23522070578) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((23522070579 - 1)) 1048576) at 1.
  rewrite D67hX, M67hX, D67hY, M67hY. reflexivity.
Qed.

Lemma NUM67b : 13187741965 = S 13187741964.
Proof.
  rewrite (Nat.div_mod_eq (13187741965) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 13187741964) 1048576) at 1.
  rewrite D67bX, M67bX, D67bY, M67bY. reflexivity.
Qed.

Lemma NUM67e' : 23522070579 = S 23522070578.
Proof.
  rewrite (Nat.div_mod_eq (23522070579) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 23522070578) 1048576) at 1.
  rewrite D67eX, M67eX, D67eY, M67eY. reflexivity.
Qed.

Lemma NUM67f' : 23522070580 = S (S 23522070578).
Proof.
  rewrite (Nat.div_mod_eq (23522070580) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 23522070578)) 1048576) at 1.
  rewrite D67fpX, M67fpX, D67fpY, M67fpY. reflexivity.
Qed.

Lemma NUM67g : 13187741966 = S 13187741965.
Proof.
  rewrite (Nat.div_mod_eq (13187741966) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 13187741965) 1048576) at 1.
  rewrite D67gX, M67gX, D67gY, M67gY. reflexivity.
Qed.

Lemma NUM67i' : 23522070578 = S 23522070577.
Proof.
  rewrite (Nat.div_mod_eq (23522070578) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 23522070577) 1048576) at 1.
  rewrite D67iX, M67iX, D67iY, M67iY. reflexivity.
Qed.

Lemma NUM67j' : 23522070579 = S (S 23522070577).
Proof.
  rewrite (Nat.div_mod_eq (23522070579) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 23522070577)) 1048576) at 1.
  rewrite D67jX, M67jX, D67jY, M67jY. reflexivity.
Qed.

Lemma NUM67k : 23522070578 = (23522070579 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (23522070578) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((23522070579 + 2) - 3) 1048576) at 1.
  rewrite D67kX, M67kX, D67kY, M67kY. reflexivity.
Qed.

Lemma NUM67m : 23522070582 = S (23522070579 + 2).
Proof.
  rewrite (Nat.div_mod_eq (23522070582) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (23522070579 + 2)) 1048576) at 1.
  rewrite D67mX, M67mX, D67mY, M67mY. reflexivity.
Qed.

Lemma NUM67n : 23522070580 = S 23522070579.
Proof.
  rewrite (Nat.div_mod_eq (23522070580) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 23522070579) 1048576) at 1.
  rewrite D67nX, M67nX, D67nY, M67nY. reflexivity.
Qed.

Lemma NUM67m2 : 11761035290 = S 11761035289.
Proof.
  rewrite (Nat.div_mod_eq (11761035290) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 11761035289) 1048576) at 1.
  rewrite D67m2X, M67m2X, D67m2Y, M67m2Y. reflexivity.
Qed.

