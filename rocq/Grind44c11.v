(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c11.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76kX : 18687013175380 = 1048576 * 17821324 + 540756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76kX : 540756 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76kX : (18687013175380) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76kX E76kX). Qed.

Lemma M76kX : (18687013175380) mod 1048576 = 540756.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76kX E76kX). Qed.

Lemma E76kY : (18687013175381 + 2) - 3 = 1048576 * 17821324 + 540756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76kY : 540756 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76kY : ((18687013175381 + 2) - 3) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76kY E76kY). Qed.

Lemma M76kY : ((18687013175381 + 2) - 3) mod 1048576 = 540756.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76kY E76kY). Qed.
