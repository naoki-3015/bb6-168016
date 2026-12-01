(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c10.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75jX : 8516349784691 = 1048576 * 8121824 + 62067.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75jX : 62067 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75jX : (8516349784691) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75jX E75jX). Qed.

Lemma M75jX : (8516349784691) mod 1048576 = 62067.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75jX E75jX). Qed.

Lemma E75jY : S (S 8516349784689) = 1048576 * 8121824 + 62067.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75jY : 62067 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75jY : (S (S 8516349784689)) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75jY E75jY). Qed.

Lemma M75jY : (S (S 8516349784689)) mod 1048576 = 62067.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75jY E75jY). Qed.
