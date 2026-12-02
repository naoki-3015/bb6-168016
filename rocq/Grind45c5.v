(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c5.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77bX : 26452327195851 = 1048576 * 25226905 + 58571.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77bX : 58571 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77bX : (26452327195851) / 1048576 = 25226905.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77bX E77bX). Qed.

Lemma M77bX : (26452327195851) mod 1048576 = 58571.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77bX E77bX). Qed.

Lemma E77bY : S 26452327195850 = 1048576 * 25226905 + 58571.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77bY : 58571 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77bY : (S 26452327195850) / 1048576 = 25226905.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77bY E77bY). Qed.

Lemma M77bY : (S 26452327195850) mod 1048576 = 58571.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77bY E77bY). Qed.
