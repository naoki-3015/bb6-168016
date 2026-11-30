(* ================================================================= *)
(* Phase 71 (companion): div/mod values, file Grind39c11.  At ~4.49 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E71kX : 448515424898 = 1048576 * 427737 + 672386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71kX : 672386 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71kX : (448515424898) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71kX E71kX). Qed.

Lemma M71kX : (448515424898) mod 1048576 = 672386.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71kX E71kX). Qed.

Lemma E71kY : (448515424899 + 2) - 3 = 1048576 * 427737 + 672386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71kY : 672386 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71kY : ((448515424899 + 2) - 3) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71kY E71kY). Qed.

Lemma M71kY : ((448515424899 + 2) - 3) mod 1048576 = 672386.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71kY E71kY). Qed.
