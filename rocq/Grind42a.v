(* ================================================================= *)
(* Phase 74 (companion): the factored closed identities of the     *)
(* twenty-eighth descent's tail (front offsets S74f1-f3, the TOP27     *)
(* S-identities in ATOM form, the band floor NUM74k, and the      *)
(* closing bridges NUM74m / NUM74n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind42c* components.       *)
(* The five S-identities NUM74b / NUM74e' / NUM74f' / NUM74i' /   *)
(* NUM74j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~3.62 x 10^12).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind42c1 Grind42c2 Grind42c3 Grind42c4 Grind42c5 Grind42c6 Grind42c7 Grind42c8 Grind42c9 Grind42c10 Grind42c11 Grind42c12 Grind42c13 Grind42c14.

Lemma S74f1 : 1808013721809 = (1808013721810 - 1).
Proof.
  rewrite (Nat.div_mod_eq (1808013721809) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((1808013721810 - 1)) 1048576) at 1.
  rewrite D74f1X, M74f1X, D74f1Y, M74f1Y. reflexivity.
Qed.

Lemma S74f2 : 1808013721809 = S (S (S 1808013721806)).
Proof.
  rewrite (Nat.div_mod_eq (1808013721809) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 1808013721806))) 1048576) at 1.
  rewrite D74f2X, M74f2X, D74f2Y, M74f2Y. reflexivity.
Qed.

Lemma S74f3 : 1808013721810 = S (S (S (S 1808013721806))).
Proof.
  rewrite (Nat.div_mod_eq (1808013721810) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 1808013721806)))) 1048576) at 1.
  rewrite D74f3X, M74f3X, D74f3Y, M74f3Y. reflexivity.
Qed.

Lemma NUM74h : 4258174892342 = (4258174892343 - 1).
Proof.
  rewrite (Nat.div_mod_eq (4258174892342) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((4258174892343 - 1)) 1048576) at 1.
  rewrite D74hX, M74hX, D74hY, M74hY. reflexivity.
Qed.

Lemma NUM74b : 2511496264362 = S 2511496264361.
Proof.
  rewrite (Nat.div_mod_eq (2511496264362) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 2511496264361) 1048576) at 1.
  rewrite D74bX, M74bX, D74bY, M74bY. reflexivity.
Qed.

Lemma NUM74e' : 4258174892343 = S 4258174892342.
Proof.
  rewrite (Nat.div_mod_eq (4258174892343) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4258174892342) 1048576) at 1.
  rewrite D74eX, M74eX, D74eY, M74eY. reflexivity.
Qed.

Lemma NUM74f' : 4258174892344 = S (S 4258174892342).
Proof.
  rewrite (Nat.div_mod_eq (4258174892344) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 4258174892342)) 1048576) at 1.
  rewrite D74fpX, M74fpX, D74fpY, M74fpY. reflexivity.
Qed.

Lemma NUM74g : 2511496264363 = S 2511496264362.
Proof.
  rewrite (Nat.div_mod_eq (2511496264363) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 2511496264362) 1048576) at 1.
  rewrite D74gX, M74gX, D74gY, M74gY. reflexivity.
Qed.

Lemma NUM74i' : 4258174892342 = S 4258174892341.
Proof.
  rewrite (Nat.div_mod_eq (4258174892342) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4258174892341) 1048576) at 1.
  rewrite D74iX, M74iX, D74iY, M74iY. reflexivity.
Qed.

Lemma NUM74j' : 4258174892343 = S (S 4258174892341).
Proof.
  rewrite (Nat.div_mod_eq (4258174892343) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 4258174892341)) 1048576) at 1.
  rewrite D74jX, M74jX, D74jY, M74jY. reflexivity.
Qed.

Lemma NUM74k : 4258174892342 = (4258174892343 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (4258174892342) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((4258174892343 + 2) - 3) 1048576) at 1.
  rewrite D74kX, M74kX, D74kY, M74kY. reflexivity.
Qed.

Lemma NUM74m : 4258174892346 = S (4258174892343 + 2).
Proof.
  rewrite (Nat.div_mod_eq (4258174892346) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (4258174892343 + 2)) 1048576) at 1.
  rewrite D74mX, M74mX, D74mY, M74mY. reflexivity.
Qed.

Lemma NUM74n : 4258174892344 = S 4258174892343.
Proof.
  rewrite (Nat.div_mod_eq (4258174892344) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4258174892343) 1048576) at 1.
  rewrite D74nX, M74nX, D74nY, M74nY. reflexivity.
Qed.

Lemma NUM74m2 : 1808013721810 = S 1808013721809.
Proof.
  rewrite (Nat.div_mod_eq (1808013721810) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1808013721809) 1048576) at 1.
  rewrite D74m2X, M74m2X, D74m2Y, M74m2Y. reflexivity.
Qed.

