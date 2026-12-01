(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c6.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75eX : 8516349784691 = 1048576 * 8121824 + 62067.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75eX : 62067 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75eX : (8516349784691) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75eX E75eX). Qed.

Lemma M75eX : (8516349784691) mod 1048576 = 62067.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75eX E75eX). Qed.

Lemma E75eY : S 8516349784690 = 1048576 * 8121824 + 62067.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75eY : 62067 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75eY : (S 8516349784690) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75eY E75eY). Qed.

Lemma M75eY : (S 8516349784690) mod 1048576 = 62067.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75eY E75eY). Qed.
