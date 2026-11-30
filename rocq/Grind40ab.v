(* ================================================================= *)
(* Phase 72 (companion): NUM72a, 904006860900 = 2 * 452003430448 + 4, the             *)
(* hGRIND_even bridge of the TOP26 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind40c15.

Lemma E72aS : 452003430448 = 1048576 * 431064 + 65584.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72aS : 65584 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72aS : 452003430448 / 1048576 = 431064.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72aS E72aS). Qed.
Lemma M72aS : 452003430448 mod 1048576 = 65584.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72aS E72aS). Qed.

Lemma R72a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R72a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R72a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E72a : 65584 + 65584 + 4 = 131172.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma E72a2 : 431064 + 431064 = 862128.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.

Lemma NUM72a : 904006860900 = 2 * 452003430448 + 4.
Proof.
  rewrite (Nat.div_mod_eq 904006860900 1048576) at 1.
  rewrite D72aX, M72aX.
  rewrite R72a0.
  rewrite (Nat.div_mod_eq 452003430448 1048576).
  rewrite D72aS, M72aS.
  rewrite R72a1.
  rewrite E72a.
  rewrite E72a2.
  reflexivity.
Qed.
