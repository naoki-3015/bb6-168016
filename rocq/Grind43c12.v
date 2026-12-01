(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c12.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75mX : 8516349784694 = 1048576 * 8121824 + 62070.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75mX : 62070 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75mX : (8516349784694) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75mX E75mX). Qed.

Lemma M75mX : (8516349784694) mod 1048576 = 62070.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75mX E75mX). Qed.

Lemma E75mY : S (8516349784691 + 2) = 1048576 * 8121824 + 62070.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75mY : 62070 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75mY : (S (8516349784691 + 2)) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75mY E75mY). Qed.

Lemma M75mY : (S (8516349784691 + 2)) mod 1048576 = 62070.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75mY E75mY). Qed.
