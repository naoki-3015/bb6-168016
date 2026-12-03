(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c5.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78bX : 53051626465216 = 1048576 * 50593973 + 632768.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78bX : 632768 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78bX : (53051626465216) / 1048576 = 50593973.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78bX E78bX). Qed.

Lemma M78bX : (53051626465216) mod 1048576 = 632768.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78bX E78bX). Qed.

Lemma E78bY : S 53051626465215 = 1048576 * 50593973 + 632768.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78bY : 632768 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78bY : (S 53051626465215) / 1048576 = 50593973.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78bY E78bY). Qed.

Lemma M78bY : (S 53051626465215) mod 1048576 = 632768.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78bY E78bY). Qed.
