(* ================================================================= *)
(* Phase 79 (companion): the factored closed identities of the     *)
(* thirty-third descent's tail (front offsets S79f1-f3, the TOP32     *)
(* S-identities in ATOM form, the band floor NUM79k, and the      *)
(* closing bridges NUM79m / NUM79n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind47c* components.       *)
(* The five S-identities NUM79b / NUM79e' / NUM79f' / NUM79i' /   *)
(* NUM79j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~1.55 x 10^14).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind47c1 Grind47c2 Grind47c3 Grind47c4 Grind47c5 Grind47c6 Grind47c7 Grind47c8 Grind47c9 Grind47c10 Grind47c11 Grind47c12 Grind47c13 Grind47c14.

Lemma S79f1 : 77683979725725 = (77683979725726 - 1).
Proof.
  rewrite (Nat.div_mod_eq (77683979725725) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((77683979725726 - 1)) 1048576) at 1.
  rewrite D79f1X, M79f1X, D79f1Y, M79f1Y. reflexivity.
Qed.

Lemma S79f2 : 77683979725725 = S (S (S 77683979725722)).
Proof.
  rewrite (Nat.div_mod_eq (77683979725725) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 77683979725722))) 1048576) at 1.
  rewrite D79f2X, M79f2X, D79f2Y, M79f2Y. reflexivity.
Qed.

Lemma S79f3 : 77683979725726 = S (S (S (S 77683979725722))).
Proof.
  rewrite (Nat.div_mod_eq (77683979725726) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 77683979725722)))) 1048576) at 1.
  rewrite D79f3X, M79f3X, D79f3Y, M79f3Y. reflexivity.
Qed.

Lemma NUM79h : 155367959451450 = (155367959451451 - 1).
Proof.
  rewrite (Nat.div_mod_eq (155367959451450) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((155367959451451 - 1)) 1048576) at 1.
  rewrite D79hX, M79hX, D79hY, M79hY. reflexivity.
Qed.

Lemma NUM79b : 110523173716183 = S 110523173716182.
Proof.
  rewrite (Nat.div_mod_eq (110523173716183) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 110523173716182) 1048576) at 1.
  rewrite D79bX, M79bX, D79bY, M79bY. reflexivity.
Qed.

Lemma NUM79e' : 155367959451451 = S 155367959451450.
Proof.
  rewrite (Nat.div_mod_eq (155367959451451) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 155367959451450) 1048576) at 1.
  rewrite D79eX, M79eX, D79eY, M79eY. reflexivity.
Qed.

Lemma NUM79f' : 155367959451452 = S (S 155367959451450).
Proof.
  rewrite (Nat.div_mod_eq (155367959451452) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 155367959451450)) 1048576) at 1.
  rewrite D79fpX, M79fpX, D79fpY, M79fpY. reflexivity.
Qed.

Lemma NUM79g : 110523173716184 = S 110523173716183.
Proof.
  rewrite (Nat.div_mod_eq (110523173716184) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 110523173716183) 1048576) at 1.
  rewrite D79gX, M79gX, D79gY, M79gY. reflexivity.
Qed.

Lemma NUM79i' : 155367959451450 = S 155367959451449.
Proof.
  rewrite (Nat.div_mod_eq (155367959451450) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 155367959451449) 1048576) at 1.
  rewrite D79iX, M79iX, D79iY, M79iY. reflexivity.
Qed.

Lemma NUM79j' : 155367959451451 = S (S 155367959451449).
Proof.
  rewrite (Nat.div_mod_eq (155367959451451) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 155367959451449)) 1048576) at 1.
  rewrite D79jX, M79jX, D79jY, M79jY. reflexivity.
Qed.

Lemma NUM79k : 155367959451450 = (155367959451451 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (155367959451450) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((155367959451451 + 2) - 3) 1048576) at 1.
  rewrite D79kX, M79kX, D79kY, M79kY. reflexivity.
Qed.

Lemma NUM79m : 155367959451454 = S (155367959451451 + 2).
Proof.
  rewrite (Nat.div_mod_eq (155367959451454) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (155367959451451 + 2)) 1048576) at 1.
  rewrite D79mX, M79mX, D79mY, M79mY. reflexivity.
Qed.

Lemma NUM79n : 155367959451452 = S 155367959451451.
Proof.
  rewrite (Nat.div_mod_eq (155367959451452) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 155367959451451) 1048576) at 1.
  rewrite D79nX, M79nX, D79nY, M79nY. reflexivity.
Qed.

Lemma NUM79m2 : 77683979725726 = S 77683979725725.
Proof.
  rewrite (Nat.div_mod_eq (77683979725726) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 77683979725725) 1048576) at 1.
  rewrite D79m2X, M79m2X, D79m2Y, M79m2Y. reflexivity.
Qed.

