(* ================================================================= *)
(* Phase 66 (companion): the factored closed identities of the     *)
(* twentieth descent's tail (front offsets S66f1-f3, the TOP19     *)
(* S-identities in ATOM form, the band floor NUM66k, and the      *)
(* closing bridges NUM66m / NUM66n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind34c* components.       *)
(* The five S-identities NUM66b / NUM66e' / NUM66f' / NUM66i' /   *)
(* NUM66j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 65 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~1.18 x 10^10).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind34c1 Grind34c2 Grind34c3 Grind34c4 Grind34c5 Grind34c6 Grind34c7 Grind34c8 Grind34c9 Grind34c10 Grind34c11 Grind34c12 Grind34c13 Grind34c14.

Lemma S66f1 : 4879104353 = (4879104354 - 1).
Proof.
  rewrite (Nat.div_mod_eq (4879104353) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((4879104354 - 1)) 1048576) at 1.
  rewrite D66f1X, M66f1X, D66f1Y, M66f1Y. reflexivity.
Qed.

Lemma S66f2 : 4879104353 = S (S (S 4879104350)).
Proof.
  rewrite (Nat.div_mod_eq (4879104353) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 4879104350))) 1048576) at 1.
  rewrite D66f2X, M66f2X, D66f2Y, M66f2Y. reflexivity.
Qed.

Lemma S66f3 : 4879104354 = S (S (S (S 4879104350))).
Proof.
  rewrite (Nat.div_mod_eq (4879104354) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 4879104350)))) 1048576) at 1.
  rewrite D66f3X, M66f3X, D66f3Y, M66f3Y. reflexivity.
Qed.

Lemma NUM66h : 11761035286 = (11761035287 - 1).
Proof.
  rewrite (Nat.div_mod_eq (11761035286) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((11761035287 - 1)) 1048576) at 1.
  rewrite D66hX, M66hX, D66hY, M66hY. reflexivity.
Qed.

Lemma NUM66b : 6562513644 = S 6562513643.
Proof.
  rewrite (Nat.div_mod_eq (6562513644) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 6562513643) 1048576) at 1.
  rewrite D66bX, M66bX, D66bY, M66bY. reflexivity.
Qed.

Lemma NUM66e' : 11761035287 = S 11761035286.
Proof.
  rewrite (Nat.div_mod_eq (11761035287) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 11761035286) 1048576) at 1.
  rewrite D66eX, M66eX, D66eY, M66eY. reflexivity.
Qed.

Lemma NUM66f' : 11761035288 = S (S 11761035286).
Proof.
  rewrite (Nat.div_mod_eq (11761035288) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 11761035286)) 1048576) at 1.
  rewrite D66fpX, M66fpX, D66fpY, M66fpY. reflexivity.
Qed.

Lemma NUM66g : 6562513645 = S 6562513644.
Proof.
  rewrite (Nat.div_mod_eq (6562513645) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 6562513644) 1048576) at 1.
  rewrite D66gX, M66gX, D66gY, M66gY. reflexivity.
Qed.

Lemma NUM66i' : 11761035286 = S 11761035285.
Proof.
  rewrite (Nat.div_mod_eq (11761035286) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 11761035285) 1048576) at 1.
  rewrite D66iX, M66iX, D66iY, M66iY. reflexivity.
Qed.

Lemma NUM66j' : 11761035287 = S (S 11761035285).
Proof.
  rewrite (Nat.div_mod_eq (11761035287) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 11761035285)) 1048576) at 1.
  rewrite D66jX, M66jX, D66jY, M66jY. reflexivity.
Qed.

Lemma NUM66k : 11761035286 = (11761035287 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (11761035286) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((11761035287 + 2) - 3) 1048576) at 1.
  rewrite D66kX, M66kX, D66kY, M66kY. reflexivity.
Qed.

Lemma NUM66m : 11761035290 = S (11761035287 + 2).
Proof.
  rewrite (Nat.div_mod_eq (11761035290) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (11761035287 + 2)) 1048576) at 1.
  rewrite D66mX, M66mX, D66mY, M66mY. reflexivity.
Qed.

Lemma NUM66n : 11761035288 = S 11761035287.
Proof.
  rewrite (Nat.div_mod_eq (11761035288) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 11761035287) 1048576) at 1.
  rewrite D66nX, M66nX, D66nY, M66nY. reflexivity.
Qed.

Lemma NUM66m2 : 4879104354 = S 4879104353.
Proof.
  rewrite (Nat.div_mod_eq (4879104354) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 4879104353) 1048576) at 1.
  rewrite D66m2X, M66m2X, D66m2Y, M66m2Y. reflexivity.
Qed.

