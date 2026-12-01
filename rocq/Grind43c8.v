(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c8.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75gX : 4577375063548 = 1048576 * 4365325 + 36348.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75gX : 36348 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75gX : (4577375063548) / 1048576 = 4365325.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75gX E75gX). Qed.

Lemma M75gX : (4577375063548) mod 1048576 = 36348.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75gX E75gX). Qed.

Lemma E75gY : S 4577375063547 = 1048576 * 4365325 + 36348.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75gY : 36348 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75gY : (S 4577375063547) / 1048576 = 4365325.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75gY E75gY). Qed.

Lemma M75gY : (S 4577375063547) mod 1048576 = 36348.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75gY E75gY). Qed.
