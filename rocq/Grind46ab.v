(* ================================================================= *)
(* Phase 78 (companion): NUM78a, 77683979725722 = 2 * 38841989862859 + 4, the             *)
(* hGRIND_even bridge of the TOP32 closings, by div/mod           *)
(* decomposition (the NUM60a pattern).  The sum side is           *)
(* decomposed symbolically: Nat.div_mod_eq is applied to each     *)
(* summand separately, and the parts are recombined with          *)
(* variable-only ring lemmas plus one small eqb step.             *)
(* ================================================================= *)

Require Import Arith Lia.
Require Import Grind46c15.

Lemma E78aS : 38841989862859 = 1048576 * 37042608 + 136651.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT78aS : 136651 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D78aS : 38841989862859 / 1048576 = 37042608.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78aS E78aS). Qed.
Lemma M78aS : 38841989862859 mod 1048576 = 136651.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78aS E78aS). Qed.

Lemma R78a0 : forall x, 2 * x + 4 = (x + x) + 4.
Proof. intro x. ring. Qed.
Lemma R78a1 : forall k a r, (k * a + r) + (k * a + r) + 4
  = k * (a + a) + (r + r + 4).
Proof. intros k a r. ring. Qed.
Lemma R78a2 : forall k a r, k * a + (k + r) = k * (a + 1) + r.
Proof. intros k a r. ring. Qed.
Lemma E78a : 136651 + 136651 + 4 = 273306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E78a2 : 37042608 + 37042608 = 74085216.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma NUM78a : 77683979725722 = 2 * 38841989862859 + 4.
Proof.
  rewrite (Nat.div_mod_eq 77683979725722 1048576) at 1.
  rewrite D78aX, M78aX.
  rewrite R78a0.
  rewrite (Nat.div_mod_eq 38841989862859 1048576).
  rewrite D78aS, M78aS.
  rewrite R78a1.
  rewrite E78a.
  rewrite E78a2.
  reflexivity.
Qed.
