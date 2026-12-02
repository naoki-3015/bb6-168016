(* ================================================================= *)
(* Phase 77 (companion): NUM77a, 37374026350766 = 2 * 18687013175381 + 4, the             *)
(* hGRIND_even bridge of the TOP31 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind45c15.

Lemma E77aS : 18687013175381 = 1048576 * 17821324 + 540757.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT77aS : 540757 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D77aS : 18687013175381 / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77aS E77aS). Qed.
Lemma M77aS : 18687013175381 mod 1048576 = 540757.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77aS E77aS). Qed.

Lemma R77a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R77a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R77a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E77a : 540757 + 540757 + 4 = 1048576 + 32942.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E77a2 : 17821324 + 17821324 + 1 = 35642649.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM77a : 37374026350766 = 2 * 18687013175381 + 4.
Proof.
  rewrite (Nat.div_mod_eq 37374026350766 1048576) at 1.
  rewrite D77aX, M77aX.
  rewrite R77a0.
  rewrite (Nat.div_mod_eq 18687013175381 1048576).
  rewrite D77aS, M77aS.
  rewrite R77a1.
  rewrite E77a.
  rewrite (R77a2 1048576 (17821324 + 17821324) 32942).
  rewrite E77a2.
  reflexivity.
Qed.
