(* ================================================================= *)
(* Phase 78 (companion): the factored closed identities of the     *)
(* thirty-second descent's tail (front offsets S78f1-f3, the TOP31     *)
(* S-identities in ATOM form, the band floor NUM78k, and the      *)
(* closing bridges NUM78m / NUM78n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind46c* components.       *)
(* The five S-identities NUM78b / NUM78e' / NUM78f' / NUM78i' /   *)
(* NUM78j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~7.77 x 10^13).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind46c1 Grind46c2 Grind46c3 Grind46c4 Grind46c5 Grind46c6 Grind46c7 Grind46c8 Grind46c9 Grind46c10 Grind46c11 Grind46c12 Grind46c13 Grind46c14.

Lemma S78f1 : 37374026350769 = (37374026350770 - 1).
Proof.
  rewrite (Nat.div_mod_eq (37374026350769) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((37374026350770 - 1)) 1048576) at 1.
  rewrite D78f1X, M78f1X, D78f1Y, M78f1Y. reflexivity.
Qed.

Lemma S78f2 : 37374026350769 = S (S (S 37374026350766)).
Proof.
  rewrite (Nat.div_mod_eq (37374026350769) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 37374026350766))) 1048576) at 1.
  rewrite D78f2X, M78f2X, D78f2Y, M78f2Y. reflexivity.
Qed.

Lemma S78f3 : 37374026350770 = S (S (S (S 37374026350766))).
Proof.
  rewrite (Nat.div_mod_eq (37374026350770) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 37374026350766)))) 1048576) at 1.
  rewrite D78f3X, M78f3X, D78f3Y, M78f3Y. reflexivity.
Qed.

Lemma NUM78h : 77683979725722 = (77683979725723 - 1).
Proof.
  rewrite (Nat.div_mod_eq (77683979725722) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((77683979725723 - 1)) 1048576) at 1.
  rewrite D78hX, M78hX, D78hY, M78hY. reflexivity.
Qed.

Lemma NUM78b : 53051626465216 = S 53051626465215.
Proof.
  rewrite (Nat.div_mod_eq (53051626465216) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 53051626465215) 1048576) at 1.
  rewrite D78bX, M78bX, D78bY, M78bY. reflexivity.
Qed.

Lemma NUM78e' : 77683979725723 = S 77683979725722.
Proof.
  rewrite (Nat.div_mod_eq (77683979725723) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 77683979725722) 1048576) at 1.
  rewrite D78eX, M78eX, D78eY, M78eY. reflexivity.
Qed.

Lemma NUM78f' : 77683979725724 = S (S 77683979725722).
Proof.
  rewrite (Nat.div_mod_eq (77683979725724) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 77683979725722)) 1048576) at 1.
  rewrite D78fpX, M78fpX, D78fpY, M78fpY. reflexivity.
Qed.

Lemma NUM78g : 53051626465217 = S 53051626465216.
Proof.
  rewrite (Nat.div_mod_eq (53051626465217) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 53051626465216) 1048576) at 1.
  rewrite D78gX, M78gX, D78gY, M78gY. reflexivity.
Qed.

Lemma NUM78i' : 77683979725722 = S 77683979725721.
Proof.
  rewrite (Nat.div_mod_eq (77683979725722) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 77683979725721) 1048576) at 1.
  rewrite D78iX, M78iX, D78iY, M78iY. reflexivity.
Qed.

Lemma NUM78j' : 77683979725723 = S (S 77683979725721).
Proof.
  rewrite (Nat.div_mod_eq (77683979725723) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 77683979725721)) 1048576) at 1.
  rewrite D78jX, M78jX, D78jY, M78jY. reflexivity.
Qed.

Lemma NUM78k : 77683979725722 = (77683979725723 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (77683979725722) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((77683979725723 + 2) - 3) 1048576) at 1.
  rewrite D78kX, M78kX, D78kY, M78kY. reflexivity.
Qed.

Lemma NUM78m : 77683979725726 = S (77683979725723 + 2).
Proof.
  rewrite (Nat.div_mod_eq (77683979725726) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (77683979725723 + 2)) 1048576) at 1.
  rewrite D78mX, M78mX, D78mY, M78mY. reflexivity.
Qed.

Lemma NUM78n : 77683979725724 = S 77683979725723.
Proof.
  rewrite (Nat.div_mod_eq (77683979725724) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 77683979725723) 1048576) at 1.
  rewrite D78nX, M78nX, D78nY, M78nY. reflexivity.
Qed.

Lemma NUM78m2 : 37374026350770 = S 37374026350769.
Proof.
  rewrite (Nat.div_mod_eq (37374026350770) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 37374026350769) 1048576) at 1.
  rewrite D78m2X, M78m2X, D78m2Y, M78m2Y. reflexivity.
Qed.

