(* ================================================================= *)
(* Phase 68 (companion): NUM68a, 52629703874 = 2 * 26314851935 + 4, the             *)
(* hGRIND_even bridge of the TOP21 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind36c15.

Lemma E68aS : 26314851935 = 1048576 * 25095 + 837215.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT68aS : 837215 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D68aS : 26314851935 / 1048576 = 25095.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68aS E68aS). Qed.
Lemma M68aS : 26314851935 mod 1048576 = 837215.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68aS E68aS). Qed.

Lemma R68a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R68a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R68a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E68a : 837215 + 837215 + 4 = 1048576 + 625858.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM68a : 52629703874 = 2 * 26314851935 + 4.
Proof.
  rewrite (Nat.div_mod_eq 52629703874 1048576) at 1.
  rewrite D68aX, M68aX.
  rewrite R68a0.
  rewrite (Nat.div_mod_eq 26314851935 1048576).
  rewrite D68aS, M68aS.
  rewrite R68a1.
  rewrite E68a.
  rewrite R68a2.
  reflexivity.
Qed.
