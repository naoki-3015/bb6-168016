(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c1.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74f1X : 1808013721809 = 1048576 * 1724256 + 262353.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74f1X : 262353 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74f1X : (1808013721809) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74f1X E74f1X). Qed.

Lemma M74f1X : (1808013721809) mod 1048576 = 262353.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74f1X E74f1X). Qed.

Lemma E74f1Y : (1808013721810 - 1) = 1048576 * 1724256 + 262353.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74f1Y : 262353 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74f1Y : ((1808013721810 - 1)) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74f1Y E74f1Y). Qed.

Lemma M74f1Y : ((1808013721810 - 1)) mod 1048576 = 262353.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74f1Y E74f1Y). Qed.
