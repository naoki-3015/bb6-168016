(* ================================================================= *)
(* Phase 63 (companion): the factored closed identities of the     *)
(* eighteenth descent's tail (front offsets S64f1-f3, the TOP17     *)
(* S-identities in (V - 1) form, the band floor NUM64k, and the    *)
(* closing bridges NUM64m / NUM64n), each proved by div/mod        *)
(* decomposition at k = 2^20 from the Grind32c* components.        *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind32c1 Grind32c2 Grind32c3 Grind32c4 Grind32c5 Grind32c6 Grind32c7 Grind32c8 Grind32c9 Grind32c10 Grind32c11 Grind32c12 Grind32c13 Grind32c14.

Lemma S64f1 : 1191297121 = (1191297122 - 1).
Proof.
  rewrite (Nat.div_mod_eq (1191297121) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((1191297122 - 1)) 1048576) at 1.
  rewrite D64f1X, M64f1X, D64f1Y, M64f1Y. reflexivity.
Qed.

Lemma S64f2 : 1191297121 = S (S (S 1191297118)).
Proof.
  rewrite (Nat.div_mod_eq (1191297121) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 1191297118))) 1048576) at 1.
  rewrite D64f2X, M64f2X, D64f2Y, M64f2Y. reflexivity.
Qed.

Lemma S64f3 : 1191297122 = S (S (S (S 1191297118))).
Proof.
  rewrite (Nat.div_mod_eq (1191297122) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 1191297118)))) 1048576) at 1.
  rewrite D64f3X, M64f3X, D64f3Y, M64f3Y. reflexivity.
Qed.

Lemma NUM64h : 2439552172 = (2439552173 - 1).
Proof.
  rewrite (Nat.div_mod_eq (2439552172) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((2439552173 - 1)) 1048576) at 1.
  rewrite D64hX, M64hX, D64hY, M64hY. reflexivity.
Qed.

Lemma NUM64b : 1714721272 = S (1714721272 - 1).
Proof.
  rewrite (Nat.div_mod_eq (1714721272) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (1714721272 - 1)) 1048576) at 1.
  rewrite D64bX, M64bX, D64bY, M64bY. reflexivity.
Qed.

Lemma NUM64e' : 2439552173 = S (2439552173 - 1).
Proof.
  rewrite (Nat.div_mod_eq (2439552173) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (2439552173 - 1)) 1048576) at 1.
  rewrite D64eX, M64eX, D64eY, M64eY. reflexivity.
Qed.

Lemma NUM64f' : 2439552174 = S (S (2439552173 - 1)).
Proof.
  rewrite (Nat.div_mod_eq (2439552174) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (2439552173 - 1))) 1048576) at 1.
  rewrite D64fpX, M64fpX, D64fpY, M64fpY. reflexivity.
Qed.

Lemma NUM64g : 1714721273 = S 1714721272.
Proof.
  rewrite (Nat.div_mod_eq (1714721273) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1714721272) 1048576) at 1.
  rewrite D64gX, M64gX, D64gY, M64gY. reflexivity.
Qed.

Lemma NUM64i' : 2439552172 = S (2439552173 - 1 - 1).
Proof.
  rewrite (Nat.div_mod_eq (2439552172) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (2439552173 - 1 - 1)) 1048576) at 1.
  rewrite D64iX, M64iX, D64iY, M64iY. reflexivity.
Qed.

Lemma NUM64j' : 2439552173 = S (S (2439552173 - 1 - 1)).
Proof.
  rewrite (Nat.div_mod_eq (2439552173) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (2439552173 - 1 - 1))) 1048576) at 1.
  rewrite D64jX, M64jX, D64jY, M64jY. reflexivity.
Qed.

Lemma NUM64k : 2439552172 = (2439552173 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (2439552172) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((2439552173 + 2) - 3) 1048576) at 1.
  rewrite D64kX, M64kX, D64kY, M64kY. reflexivity.
Qed.

Lemma NUM64m : 2439552176 = S (2439552173 + 2).
Proof.
  rewrite (Nat.div_mod_eq (2439552176) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (2439552173 + 2)) 1048576) at 1.
  rewrite D64mX, M64mX, D64mY, M64mY. reflexivity.
Qed.

Lemma NUM64n : 2439552174 = S 2439552173.
Proof.
  rewrite (Nat.div_mod_eq (2439552174) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 2439552173) 1048576) at 1.
  rewrite D64nX, M64nX, D64nY, M64nY. reflexivity.
Qed.

Lemma NUM64m2 : 1191297122 = S 1191297121.
Proof.
  rewrite (Nat.div_mod_eq (1191297122) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 1191297121) 1048576) at 1.
  rewrite D64m2X, M64m2X, D64m2Y, M64m2Y. reflexivity.
Qed.

