(* ================================================================= *)
(* Phase 77 (companion): the factored closed identities of the     *)
(* thirty-first descent's tail (front offsets S77f1-f3, the TOP30     *)
(* S-identities in ATOM form, the band floor NUM77k, and the      *)
(* closing bridges NUM77m / NUM77n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind45c* components.       *)
(* The five S-identities NUM77b / NUM77e' / NUM77f' / NUM77i' /   *)
(* NUM77j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~3.74 x 10^13).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind45c1 Grind45c2 Grind45c3 Grind45c4 Grind45c5 Grind45c6 Grind45c7 Grind45c8 Grind45c9 Grind45c10 Grind45c11 Grind45c12 Grind45c13 Grind45c14.

Lemma S77f1 : 18687013175383 = (18687013175384 - 1).
Proof.
  rewrite (Nat.div_mod_eq (18687013175383) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((18687013175384 - 1)) 1048576) at 1.
  rewrite D77f1X, M77f1X, D77f1Y, M77f1Y. reflexivity.
Qed.

Lemma S77f2 : 18687013175383 = S (S (S 18687013175380)).
Proof.
  rewrite (Nat.div_mod_eq (18687013175383) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 18687013175380))) 1048576) at 1.
  rewrite D77f2X, M77f2X, D77f2Y, M77f2Y. reflexivity.
Qed.

Lemma S77f3 : 18687013175384 = S (S (S (S 18687013175380))).
Proof.
  rewrite (Nat.div_mod_eq (18687013175384) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 18687013175380)))) 1048576) at 1.
  rewrite D77f3X, M77f3X, D77f3Y, M77f3Y. reflexivity.
Qed.

Lemma NUM77h : 37374026350766 = (37374026350767 - 1).
Proof.
  rewrite (Nat.div_mod_eq (37374026350766) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((37374026350767 - 1)) 1048576) at 1.
  rewrite D77hX, M77hX, D77hY, M77hY. reflexivity.
Qed.

Lemma NUM77b : 26452327195851 = S 26452327195850.
Proof.
  rewrite (Nat.div_mod_eq (26452327195851) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 26452327195850) 1048576) at 1.
  rewrite D77bX, M77bX, D77bY, M77bY. reflexivity.
Qed.

Lemma NUM77e' : 37374026350767 = S 37374026350766.
Proof.
  rewrite (Nat.div_mod_eq (37374026350767) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 37374026350766) 1048576) at 1.
  rewrite D77eX, M77eX, D77eY, M77eY. reflexivity.
Qed.

Lemma NUM77f' : 37374026350768 = S (S 37374026350766).
Proof.
  rewrite (Nat.div_mod_eq (37374026350768) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 37374026350766)) 1048576) at 1.
  rewrite D77fpX, M77fpX, D77fpY, M77fpY. reflexivity.
Qed.

Lemma NUM77g : 26452327195852 = S 26452327195851.
Proof.
  rewrite (Nat.div_mod_eq (26452327195852) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 26452327195851) 1048576) at 1.
  rewrite D77gX, M77gX, D77gY, M77gY. reflexivity.
Qed.

Lemma NUM77i' : 37374026350766 = S 37374026350765.
Proof.
  rewrite (Nat.div_mod_eq (37374026350766) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 37374026350765) 1048576) at 1.
  rewrite D77iX, M77iX, D77iY, M77iY. reflexivity.
Qed.

Lemma NUM77j' : 37374026350767 = S (S 37374026350765).
Proof.
  rewrite (Nat.div_mod_eq (37374026350767) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 37374026350765)) 1048576) at 1.
  rewrite D77jX, M77jX, D77jY, M77jY. reflexivity.
Qed.

Lemma NUM77k : 37374026350766 = (37374026350767 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (37374026350766) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((37374026350767 + 2) - 3) 1048576) at 1.
  rewrite D77kX, M77kX, D77kY, M77kY. reflexivity.
Qed.

Lemma NUM77m : 37374026350770 = S (37374026350767 + 2).
Proof.
  rewrite (Nat.div_mod_eq (37374026350770) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (37374026350767 + 2)) 1048576) at 1.
  rewrite D77mX, M77mX, D77mY, M77mY. reflexivity.
Qed.

Lemma NUM77n : 37374026350768 = S 37374026350767.
Proof.
  rewrite (Nat.div_mod_eq (37374026350768) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 37374026350767) 1048576) at 1.
  rewrite D77nX, M77nX, D77nY, M77nY. reflexivity.
Qed.

Lemma NUM77m2 : 18687013175384 = S 18687013175383.
Proof.
  rewrite (Nat.div_mod_eq (18687013175384) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 18687013175383) 1048576) at 1.
  rewrite D77m2X, M77m2X, D77m2Y, M77m2Y. reflexivity.
Qed.

