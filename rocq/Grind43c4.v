(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c4.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75hX : 8516349784690 = 1048576 * 8121824 + 62066.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75hX : 62066 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75hX : (8516349784690) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75hX E75hX). Qed.

Lemma M75hX : (8516349784690) mod 1048576 = 62066.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75hX E75hX). Qed.

Lemma E75hY : (8516349784691 - 1) = 1048576 * 8121824 + 62066.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75hY : 62066 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75hY : ((8516349784691 - 1)) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75hY E75hY). Qed.

Lemma M75hY : ((8516349784691 - 1)) mod 1048576 = 62066.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75hY E75hY). Qed.
