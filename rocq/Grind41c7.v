(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c7.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73fpX : 1808013721808 = 1048576 * 1724256 + 262352.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73fpX : 262352 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73fpX : (1808013721808) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73fpX E73fpX). Qed.

Lemma M73fpX : (1808013721808) mod 1048576 = 262352.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73fpX E73fpX). Qed.

Lemma E73fpY : S (S 1808013721806) = 1048576 * 1724256 + 262352.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73fpY : 262352 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73fpY : (S (S 1808013721806)) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73fpY E73fpY). Qed.

Lemma M73fpY : (S (S 1808013721806)) mod 1048576 = 262352.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73fpY E73fpY). Qed.
