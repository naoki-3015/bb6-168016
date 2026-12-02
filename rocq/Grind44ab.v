(* ================================================================= *)
(* Phase 76 (companion): NUM76a, 18687013175380 = 2 * 9343506587688 + 4, the             *)
(* hGRIND_even bridge of the TOP30 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind44c15.

Lemma E76aS : 9343506587688 = 1048576 * 8910662 + 270376.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT76aS : 270376 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D76aS : 9343506587688 / 1048576 = 8910662.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76aS E76aS). Qed.
Lemma M76aS : 9343506587688 mod 1048576 = 270376.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76aS E76aS). Qed.

Lemma R76a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R76a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R76a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E76a : 270376 + 270376 + 4 = 540756.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E76a2 : 8910662 + 8910662 = 17821324.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM76a : 18687013175380 = 2 * 9343506587688 + 4.
Proof.
  rewrite (Nat.div_mod_eq 18687013175380 1048576) at 1.
  rewrite D76aX, M76aX.
  rewrite R76a0.
  rewrite (Nat.div_mod_eq 9343506587688 1048576).
  rewrite D76aS, M76aS.
  rewrite R76a1.
  rewrite E76a.
  rewrite E76a2.
  reflexivity.
Qed.
