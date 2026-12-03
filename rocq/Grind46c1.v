(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c1.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78f1X : 37374026350769 = 1048576 * 35642649 + 32945.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78f1X : 32945 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78f1X : (37374026350769) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78f1X E78f1X). Qed.

Lemma M78f1X : (37374026350769) mod 1048576 = 32945.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78f1X E78f1X). Qed.

Lemma E78f1Y : (37374026350770 - 1) = 1048576 * 35642649 + 32945.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78f1Y : 32945 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78f1Y : ((37374026350770 - 1)) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78f1Y E78f1Y). Qed.

Lemma M78f1Y : ((37374026350770 - 1)) mod 1048576 = 32945.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78f1Y E78f1Y). Qed.
