(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c4.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77hX : 37374026350766 = 1048576 * 35642649 + 32942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77hX : 32942 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77hX : (37374026350766) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77hX E77hX). Qed.

Lemma M77hX : (37374026350766) mod 1048576 = 32942.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77hX E77hX). Qed.

Lemma E77hY : (37374026350767 - 1) = 1048576 * 35642649 + 32942.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77hY : 32942 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77hY : ((37374026350767 - 1)) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77hY E77hY). Qed.

Lemma M77hY : ((37374026350767 - 1)) mod 1048576 = 32942.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77hY E77hY). Qed.
