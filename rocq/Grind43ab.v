(* ================================================================= *)
(* Phase 75 (companion): NUM75a, 8516349784690 = 2 * 4258174892343 + 4, the             *)
(* hGRIND_even bridge of the TOP29 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind43c15.

Lemma E75aS : 4258174892343 = 1048576 * 4060912 + 31031.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT75aS : 31031 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D75aS : 4258174892343 / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75aS E75aS). Qed.
Lemma M75aS : 4258174892343 mod 1048576 = 31031.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75aS E75aS). Qed.

Lemma R75a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R75a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R75a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E75a : 31031 + 31031 + 4 = 62066.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E75a2 : 4060912 + 4060912 = 8121824.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM75a : 8516349784690 = 2 * 4258174892343 + 4.
Proof.
  rewrite (Nat.div_mod_eq 8516349784690 1048576) at 1.
  rewrite D75aX, M75aX.
  rewrite R75a0.
  rewrite (Nat.div_mod_eq 4258174892343 1048576).
  rewrite D75aS, M75aS.
  rewrite R75a1.
  rewrite E75a.
  rewrite E75a2.
  reflexivity.
Qed.
