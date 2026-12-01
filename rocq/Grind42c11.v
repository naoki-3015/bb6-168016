(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c11.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74kX : 4258174892342 = 1048576 * 4060912 + 31030.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74kX : 31030 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74kX : (4258174892342) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74kX E74kX). Qed.

Lemma M74kX : (4258174892342) mod 1048576 = 31030.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74kX E74kX). Qed.

Lemma E74kY : (4258174892343 + 2) - 3 = 1048576 * 4060912 + 31030.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74kY : 31030 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74kY : ((4258174892343 + 2) - 3) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74kY E74kY). Qed.

Lemma M74kY : ((4258174892343 + 2) - 3) mod 1048576 = 31030.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74kY E74kY). Qed.
