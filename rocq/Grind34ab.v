(* ================================================================= *)
(* Phase 66 (companion): NUM66a, 11761035286 = 2 * 5880517641 + 4, the             *)
(* hGRIND_even bridge of the TOP19 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind34c15.

Lemma E66aS : 5880517641 = 1048576 * 5608 + 103433.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT66aS : 103433 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D66aS : 5880517641 / 1048576 = 5608.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66aS E66aS). Qed.
Lemma M66aS : 5880517641 mod 1048576 = 103433.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66aS E66aS). Qed.

Lemma R66a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R66a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R66a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E66a : 103433 + 103433 + 4 = 206870.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E66a2 : 5608 + 5608 = 11216.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM66a : 11761035286 = 2 * 5880517641 + 4.
Proof.
  rewrite (Nat.div_mod_eq 11761035286 1048576) at 1.
  rewrite D66aX, M66aX.
  rewrite R66a0.
  rewrite (Nat.div_mod_eq 5880517641 1048576).
  rewrite D66aS, M66aS.
  rewrite R66a1.
  rewrite E66a.
  rewrite E66a2.
  reflexivity.
Qed.
