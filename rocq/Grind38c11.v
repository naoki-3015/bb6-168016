(* ================================================================= *)
(* Phase 70 (companion): div/mod values, file Grind38c11.  At ~2.24 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E70kX : 224257712446 = 1048576 * 213868 + 860478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70kX : 860478 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70kX : (224257712446) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70kX E70kX). Qed.

Lemma M70kX : (224257712446) mod 1048576 = 860478.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70kX E70kX). Qed.

Lemma E70kY : (224257712447 + 2) - 3 = 1048576 * 213868 + 860478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70kY : 860478 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70kY : ((224257712447 + 2) - 3) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70kY E70kY). Qed.

Lemma M70kY : ((224257712447 + 2) - 3) mod 1048576 = 860478.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70kY E70kY). Qed.
