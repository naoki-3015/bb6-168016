(* ================================================================= *)
(* Phase 68 (companion): the factored closed identities of the     *)
(* twenty-second descent's tail (front offsets S68f1-f3, the TOP21     *)
(* S-identities in ATOM form, the band floor NUM68k, and the      *)
(* closing bridges NUM68m / NUM68n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind36c* components.       *)
(* The five S-identities NUM68b / NUM68e' / NUM68f' / NUM68i' /   *)
(* NUM68j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~5.26 x 10^10).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind36c1 Grind36c2 Grind36c3 Grind36c4 Grind36c5 Grind36c6 Grind36c7 Grind36c8 Grind36c9 Grind36c10 Grind36c11 Grind36c12 Grind36c13 Grind36c14.

Lemma S68f1 : 23522070581 = (23522070582 - 1).
Proof.
  rewrite (Nat.div_mod_eq (23522070581) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((23522070582 - 1)) 1048576) at 1.
  rewrite D68f1X, M68f1X, D68f1Y, M68f1Y. reflexivity.
Qed.

Lemma S68f2 : 23522070581 = S (S (S 23522070578)).
Proof.
  rewrite (Nat.div_mod_eq (23522070581) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 23522070578))) 1048576) at 1.
  rewrite D68f2X, M68f2X, D68f2Y, M68f2Y. reflexivity.
Qed.

Lemma S68f3 : 23522070582 = S (S (S (S 23522070578))).
Proof.
  rewrite (Nat.div_mod_eq (23522070582) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 23522070578)))) 1048576) at 1.
  rewrite D68f3X, M68f3X, D68f3Y, M68f3Y. reflexivity.
Qed.

Lemma NUM68h : 52629703874 = (52629703875 - 1).
Proof.
  rewrite (Nat.div_mod_eq (52629703874) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((52629703875 - 1)) 1048576) at 1.
  rewrite D68hX, M68hX, D68hY, M68hY. reflexivity.
Qed.

Lemma NUM68b : 31124249834 = S 31124249833.
Proof.
  rewrite (Nat.div_mod_eq (31124249834) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 31124249833) 1048576) at 1.
  rewrite D68bX, M68bX, D68bY, M68bY. reflexivity.
Qed.

Lemma NUM68e' : 52629703875 = S 52629703874.
Proof.
  rewrite (Nat.div_mod_eq (52629703875) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 52629703874) 1048576) at 1.
  rewrite D68eX, M68eX, D68eY, M68eY. reflexivity.
Qed.

Lemma NUM68f' : 52629703876 = S (S 52629703874).
Proof.
  rewrite (Nat.div_mod_eq (52629703876) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 52629703874)) 1048576) at 1.
  rewrite D68fpX, M68fpX, D68fpY, M68fpY. reflexivity.
Qed.

Lemma NUM68g : 31124249835 = S 31124249834.
Proof.
  rewrite (Nat.div_mod_eq (31124249835) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 31124249834) 1048576) at 1.
  rewrite D68gX, M68gX, D68gY, M68gY. reflexivity.
Qed.

Lemma NUM68i' : 52629703874 = S 52629703873.
Proof.
  rewrite (Nat.div_mod_eq (52629703874) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 52629703873) 1048576) at 1.
  rewrite D68iX, M68iX, D68iY, M68iY. reflexivity.
Qed.

Lemma NUM68j' : 52629703875 = S (S 52629703873).
Proof.
  rewrite (Nat.div_mod_eq (52629703875) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 52629703873)) 1048576) at 1.
  rewrite D68jX, M68jX, D68jY, M68jY. reflexivity.
Qed.

Lemma NUM68k : 52629703874 = (52629703875 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (52629703874) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((52629703875 + 2) - 3) 1048576) at 1.
  rewrite D68kX, M68kX, D68kY, M68kY. reflexivity.
Qed.

Lemma NUM68m : 52629703878 = S (52629703875 + 2).
Proof.
  rewrite (Nat.div_mod_eq (52629703878) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (52629703875 + 2)) 1048576) at 1.
  rewrite D68mX, M68mX, D68mY, M68mY. reflexivity.
Qed.

Lemma NUM68n : 52629703876 = S 52629703875.
Proof.
  rewrite (Nat.div_mod_eq (52629703876) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 52629703875) 1048576) at 1.
  rewrite D68nX, M68nX, D68nY, M68nY. reflexivity.
Qed.

Lemma NUM68m2 : 23522070582 = S 23522070581.
Proof.
  rewrite (Nat.div_mod_eq (23522070582) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 23522070581) 1048576) at 1.
  rewrite D68m2X, M68m2X, D68m2Y, M68m2Y. reflexivity.
Qed.

