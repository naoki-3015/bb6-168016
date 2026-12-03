(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c2.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78f2X : 37374026350769 = 1048576 * 35642649 + 32945.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78f2X : 32945 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78f2X : (37374026350769) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78f2X E78f2X). Qed.

Lemma M78f2X : (37374026350769) mod 1048576 = 32945.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78f2X E78f2X). Qed.

Lemma E78f2Y : S (S (S 37374026350766)) = 1048576 * 35642649 + 32945.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78f2Y : 32945 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78f2Y : (S (S (S 37374026350766))) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78f2Y E78f2Y). Qed.

Lemma M78f2Y : (S (S (S 37374026350766))) mod 1048576 = 32945.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78f2Y E78f2Y). Qed.
