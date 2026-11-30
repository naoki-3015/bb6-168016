(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c12.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73mX : 1808013721810 = 1048576 * 1724256 + 262354.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73mX : 262354 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73mX : (1808013721810) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73mX E73mX). Qed.

Lemma M73mX : (1808013721810) mod 1048576 = 262354.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73mX E73mX). Qed.

Lemma E73mY : S (1808013721807 + 2) = 1048576 * 1724256 + 262354.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73mY : 262354 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73mY : (S (1808013721807 + 2)) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73mY E73mY). Qed.

Lemma M73mY : (S (1808013721807 + 2)) mod 1048576 = 262354.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73mY E73mY). Qed.
