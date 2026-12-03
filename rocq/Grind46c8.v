(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c8.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78gX : 53051626465217 = 1048576 * 50593973 + 632769.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78gX : 632769 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78gX : (53051626465217) / 1048576 = 50593973.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78gX E78gX). Qed.

Lemma M78gX : (53051626465217) mod 1048576 = 632769.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78gX E78gX). Qed.

Lemma E78gY : S 53051626465216 = 1048576 * 50593973 + 632769.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78gY : 632769 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78gY : (S 53051626465216) / 1048576 = 50593973.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78gY E78gY). Qed.

Lemma M78gY : (S 53051626465216) mod 1048576 = 632769.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78gY E78gY). Qed.
