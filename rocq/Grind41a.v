(* ================================================================= *)
(* Phase 73 (companion): the factored closed identities of the     *)
(* twenty-seventh descent's tail (front offsets S73f1-f3, the TOP26     *)
(* S-identities in ATOM form, the band floor NUM73k, and the      *)
(* closing bridges NUM73m / NUM73n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind41c* components.       *)
(* The five S-identities NUM73b / NUM73e' / NUM73f' / NUM73i' /   *)
(* NUM73j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~1.81 x 10^12).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind41c1 Grind41c2 Grind41c3 Grind41c4 Grind41c5 Grind41c6 Grind41c7 Grind41c8 Grind41c9 Grind41c10 Grind41c11 Grind41c12 Grind41c13 Grind41c14.

Lemma S73f1 : 904006860903 = (904006860904 - 1).
Proof.
  rewrite (Nat.div_mod_eq (904006860903) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((904006860904 - 1)) 1048576) at 1.
  rewrite D73f1X, M73f1X, D73f1Y, M73f1Y. reflexivity.
Qed.

Lemma S73f2 : 904006860903 = S (S (S 904006860900)).
Proof.
  rewrite (Nat.div_mod_eq (904006860903) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 904006860900))) 1048576) at 1.
  rewrite D73f2X, M73f2X, D73f2Y, M73f2Y. reflexivity.
Qed.

Lemma S73f3 : 904006860904 = S (S (S (S 904006860900))).
Proof.
  rewrite (Nat.div_mod_eq (904006860904) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 904006860900)))) 1048576) at 1.
  rewrite D73f3X, M73f3X, D73f3Y, M73f3Y. reflexivity.
Qed.

Lemma NUM73h : 1808013721806 = (1808013721807 - 1).
Proof.
  rewrite (Nat.div_mod_eq (1808013721806) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((1808013721807 - 1)) 1048576) at 1.
  rewrite D73hX, M73hX, D73hY, M73hY. reflexivity.
Qed.

Lemma NUM73b : 1270499756129 = S 1270499756128.
Proof.
  rewrite (Nat.div_mod_eq (1270499756129) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1270499756128) 1048576) at 1.
  rewrite D73bX, M73bX, D73bY, M73bY. reflexivity.
Qed.

Lemma NUM73e' : 1808013721807 = S 1808013721806.
Proof.
  rewrite (Nat.div_mod_eq (1808013721807) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1808013721806) 1048576) at 1.
  rewrite D73eX, M73eX, D73eY, M73eY. reflexivity.
Qed.

Lemma NUM73f' : 1808013721808 = S (S 1808013721806).
Proof.
  rewrite (Nat.div_mod_eq (1808013721808) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 1808013721806)) 1048576) at 1.
  rewrite D73fpX, M73fpX, D73fpY, M73fpY. reflexivity.
Qed.

Lemma NUM73g : 1270499756130 = S 1270499756129.
Proof.
  rewrite (Nat.div_mod_eq (1270499756130) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1270499756129) 1048576) at 1.
  rewrite D73gX, M73gX, D73gY, M73gY. reflexivity.
Qed.

Lemma NUM73i' : 1808013721806 = S 1808013721805.
Proof.
  rewrite (Nat.div_mod_eq (1808013721806) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1808013721805) 1048576) at 1.
  rewrite D73iX, M73iX, D73iY, M73iY. reflexivity.
Qed.

Lemma NUM73j' : 1808013721807 = S (S 1808013721805).
Proof.
  rewrite (Nat.div_mod_eq (1808013721807) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 1808013721805)) 1048576) at 1.
  rewrite D73jX, M73jX, D73jY, M73jY. reflexivity.
Qed.

Lemma NUM73k : 1808013721806 = (1808013721807 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (1808013721806) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((1808013721807 + 2) - 3) 1048576) at 1.
  rewrite D73kX, M73kX, D73kY, M73kY. reflexivity.
Qed.

Lemma NUM73m : 1808013721810 = S (1808013721807 + 2).
Proof.
  rewrite (Nat.div_mod_eq (1808013721810) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (1808013721807 + 2)) 1048576) at 1.
  rewrite D73mX, M73mX, D73mY, M73mY. reflexivity.
Qed.

Lemma NUM73n : 1808013721808 = S 1808013721807.
Proof.
  rewrite (Nat.div_mod_eq (1808013721808) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1808013721807) 1048576) at 1.
  rewrite D73nX, M73nX, D73nY, M73nY. reflexivity.
Qed.

Lemma NUM73m2 : 904006860904 = S 904006860903.
Proof.
  rewrite (Nat.div_mod_eq (904006860904) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 904006860903) 1048576) at 1.
  rewrite D73m2X, M73m2X, D73m2Y, M73m2Y. reflexivity.
Qed.

