(* ================================================================= *)
(* Phase 79 (companion): NUM79a, 155367959451450 = 2 * 77683979725723 + 4, the             *)
(* hGRIND_even bridge of the TOP33 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind47c15.

Lemma E79aS : 77683979725723 = 1048576 * 74085216 + 273307.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT79aS : 273307 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D79aS : 77683979725723 / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79aS E79aS). Qed.
Lemma M79aS : 77683979725723 mod 1048576 = 273307.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79aS E79aS). Qed.

Lemma R79a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R79a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R79a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E79a : 273307 + 273307 + 4 = 546618.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E79a2 : 74085216 + 74085216 = 148170432.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma NUM79a : 155367959451450 = 2 * 77683979725723 + 4.
Proof.
  rewrite (Nat.div_mod_eq 155367959451450 1048576) at 1.
  rewrite D79aX, M79aX.
  rewrite R79a0.
  rewrite (Nat.div_mod_eq 77683979725723 1048576).
  rewrite D79aS, M79aS.
  rewrite R79a1.
  rewrite E79a.
  rewrite E79a2.
  reflexivity.
Qed.
