(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c10.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73jX : 1808013721807 = 1048576 * 1724256 + 262351.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73jX : 262351 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73jX : (1808013721807) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73jX E73jX). Qed.

Lemma M73jX : (1808013721807) mod 1048576 = 262351.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73jX E73jX). Qed.

Lemma E73jY : S (S 1808013721805) = 1048576 * 1724256 + 262351.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73jY : 262351 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73jY : (S (S 1808013721805)) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73jY E73jY). Qed.

Lemma M73jY : (S (S 1808013721805)) mod 1048576 = 262351.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73jY E73jY). Qed.
