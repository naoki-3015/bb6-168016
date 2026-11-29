(* ================================================================= *)
(* Phase 68 (companion): div/mod values, file Grind36c8.  At ~5.26 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E68gX : 31124249835 = 1048576 * 29682 + 417003.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68gX : 417003 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68gX : (31124249835) / 1048576 = 29682.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68gX E68gX). Qed.

Lemma M68gX : (31124249835) mod 1048576 = 417003.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68gX E68gX). Qed.

Lemma E68gY : S 31124249834 = 1048576 * 29682 + 417003.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68gY : 417003 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68gY : (S 31124249834) / 1048576 = 29682.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68gY E68gY). Qed.

Lemma M68gY : (S 31124249834) mod 1048576 = 417003.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68gY E68gY). Qed.
