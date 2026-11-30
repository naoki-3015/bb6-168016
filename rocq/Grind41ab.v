(* ================================================================= *)
(* Phase 73 (companion): NUM73a, 1808013721806 = 2 * 904006860901 + 4, the             *)
(* hGRIND_even bridge of the TOP27 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind41c15.

Lemma E73aS : 904006860901 = 1048576 * 862128 + 131173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT73aS : 131173 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D73aS : 904006860901 / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73aS E73aS). Qed.
Lemma M73aS : 904006860901 mod 1048576 = 131173.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73aS E73aS). Qed.

Lemma R73a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R73a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R73a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E73a : 131173 + 131173 + 4 = 262350.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E73a2 : 862128 + 862128 = 1724256.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM73a : 1808013721806 = 2 * 904006860901 + 4.
Proof.
  rewrite (Nat.div_mod_eq 1808013721806 1048576) at 1.
  rewrite D73aX, M73aX.
  rewrite R73a0.
  rewrite (Nat.div_mod_eq 904006860901 1048576).
  rewrite D73aS, M73aS.
  rewrite R73a1.
  rewrite E73a.
  rewrite E73a2.
  reflexivity.
Qed.
