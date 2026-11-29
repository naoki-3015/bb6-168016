(* ================================================================= *)
(* Phase 70 (companion): NUM70a, 224257712446 = 2 * 112128856221 + 4, the             *)
(* hGRIND_even bridge of the TOP24 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind38c15.

Lemma E70aS : 112128856221 = 1048576 * 106934 + 430237.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT70aS : 430237 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D70aS : 112128856221 / 1048576 = 106934.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70aS E70aS). Qed.
Lemma M70aS : 112128856221 mod 1048576 = 430237.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70aS E70aS). Qed.

Lemma R70a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R70a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R70a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E70a : 430237 + 430237 + 4 = 860478.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E70a2 : 106934 + 106934 = 213868.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM70a : 224257712446 = 2 * 112128856221 + 4.
Proof.
  rewrite (Nat.div_mod_eq 224257712446 1048576) at 1.
  rewrite D70aX, M70aX.
  rewrite R70a0.
  rewrite (Nat.div_mod_eq 112128856221 1048576).
  rewrite D70aS, M70aS.
  rewrite R70a1.
  rewrite E70a.
  rewrite E70a2.
  reflexivity.
Qed.
