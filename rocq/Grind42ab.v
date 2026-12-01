(* ================================================================= *)
(* Phase 74 (companion): NUM74a, 4258174892342 = 2 * 2129087446169 + 4, the             *)
(* hGRIND_even bridge of the TOP28 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind42c15.

Lemma E74aS : 2129087446169 = 1048576 * 2030456 + 15513.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74aS : 15513 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74aS : 2129087446169 / 1048576 = 2030456.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74aS E74aS). Qed.
Lemma M74aS : 2129087446169 mod 1048576 = 15513.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74aS E74aS). Qed.

Lemma R74a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R74a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R74a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E74a : 15513 + 15513 + 4 = 31030.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E74a2 : 2030456 + 2030456 = 4060912.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM74a : 4258174892342 = 2 * 2129087446169 + 4.
Proof.
  rewrite (Nat.div_mod_eq 4258174892342 1048576) at 1.
  rewrite D74aX, M74aX.
  rewrite R74a0.
  rewrite (Nat.div_mod_eq 2129087446169 1048576).
  rewrite D74aS, M74aS.
  rewrite R74a1.
  rewrite E74a.
  rewrite E74a2.
  reflexivity.
Qed.
