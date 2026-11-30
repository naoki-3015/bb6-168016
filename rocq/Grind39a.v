(* ================================================================= *)
(* Phase 71 (companion): the factored closed identities of the     *)
(* twenty-fifth descent's tail (front offsets S71f1-f3, the TOP25     *)
(* S-identities in ATOM form, the band floor NUM71k, and the      *)
(* closing bridges NUM71m / NUM71n), each proved by div/mod       *)
(* decomposition at k = 2^20 from the Grind39c* components.       *)
(* The five S-identities NUM71b / NUM71e' / NUM71f' / NUM71i' /   *)
(* NUM71j' are stated in ATOM form (S applied to the predecessor  *)
(* literal) from the start -- the Phase 66 lesson: in (V - 1)     *)
(* form the apply sites force kernel conversions of the shape    *)
(* atom = S (atom - 1), which explode above ~3 x 10^9 (this       *)
(* phase's scale is ~4.49 x 10^11).                               *)
(* ================================================================= *)

Require Import Arith.
Require Import Grind39c1 Grind39c2 Grind39c3 Grind39c4 Grind39c5 Grind39c6 Grind39c7 Grind39c8 Grind39c9 Grind39c10 Grind39c11 Grind39c12 Grind39c13 Grind39c14.

Lemma S71f1 : 224257712449 = (224257712450 - 1).
Proof.
  rewrite (Nat.div_mod_eq (224257712449) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((224257712450 - 1)) 1048576) at 1.
  rewrite D71f1X, M71f1X, D71f1Y, M71f1Y. reflexivity.
Qed.

Lemma S71f2 : 224257712449 = S (S (S 224257712446)).
Proof.
  rewrite (Nat.div_mod_eq (224257712449) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S 224257712446))) 1048576) at 1.
  rewrite D71f2X, M71f2X, D71f2Y, M71f2Y. reflexivity.
Qed.

Lemma S71f3 : 224257712450 = S (S (S (S 224257712446))).
Proof.
  rewrite (Nat.div_mod_eq (224257712450) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S (S (S 224257712446)))) 1048576) at 1.
  rewrite D71f3X, M71f3X, D71f3Y, M71f3Y. reflexivity.
Qed.

Lemma NUM71h : 448515424898 = (448515424899 - 1).
Proof.
  rewrite (Nat.div_mod_eq (448515424898) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((448515424899 - 1)) 1048576) at 1.
  rewrite D71hX, M71hX, D71hY, M71hY. reflexivity.
Qed.

Lemma NUM71b : 321765375861 = S 321765375860.
Proof.
  rewrite (Nat.div_mod_eq (321765375861) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 321765375860) 1048576) at 1.
  rewrite D71bX, M71bX, D71bY, M71bY. reflexivity.
Qed.

Lemma NUM71e' : 448515424899 = S 448515424898.
Proof.
  rewrite (Nat.div_mod_eq (448515424899) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 448515424898) 1048576) at 1.
  rewrite D71eX, M71eX, D71eY, M71eY. reflexivity.
Qed.

Lemma NUM71f' : 448515424900 = S (S 448515424898).
Proof.
  rewrite (Nat.div_mod_eq (448515424900) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 448515424898)) 1048576) at 1.
  rewrite D71fpX, M71fpX, D71fpY, M71fpY. reflexivity.
Qed.

Lemma NUM71g : 321765375862 = S 321765375861.
Proof.
  rewrite (Nat.div_mod_eq (321765375862) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 321765375861) 1048576) at 1.
  rewrite D71gX, M71gX, D71gY, M71gY. reflexivity.
Qed.

Lemma NUM71i' : 448515424898 = S 448515424897.
Proof.
  rewrite (Nat.div_mod_eq (448515424898) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 448515424897) 1048576) at 1.
  rewrite D71iX, M71iX, D71iY, M71iY. reflexivity.
Qed.

Lemma NUM71j' : 448515424899 = S (S 448515424897).
Proof.
  rewrite (Nat.div_mod_eq (448515424899) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (S 448515424897)) 1048576) at 1.
  rewrite D71jX, M71jX, D71jY, M71jY. reflexivity.
Qed.

Lemma NUM71k : 448515424898 = (448515424899 + 2) - 3.
Proof.
  rewrite (Nat.div_mod_eq (448515424898) 1048576) at 1.
  rewrite (Nat.div_mod_eq ((448515424899 + 2) - 3) 1048576) at 1.
  rewrite D71kX, M71kX, D71kY, M71kY. reflexivity.
Qed.

Lemma NUM71m : 448515424902 = S (448515424899 + 2).
Proof.
  rewrite (Nat.div_mod_eq (448515424902) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S (448515424899 + 2)) 1048576) at 1.
  rewrite D71mX, M71mX, D71mY, M71mY. reflexivity.
Qed.

Lemma NUM71n : 448515424900 = S 448515424899.
Proof.
  rewrite (Nat.div_mod_eq (448515424900) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 448515424899) 1048576) at 1.
  rewrite D71nX, M71nX, D71nY, M71nY. reflexivity.
Qed.

Lemma NUM71m2 : 224257712450 = S 224257712449.
Proof.
  rewrite (Nat.div_mod_eq (224257712450) 1048576) at 1.
  rewrite (Nat.div_mod_eq (S 224257712449) 1048576) at 1.
  rewrite D71m2X, M71m2X, D71m2Y, M71m2Y. reflexivity.
Qed.

