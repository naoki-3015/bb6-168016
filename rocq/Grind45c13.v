(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c13.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77nX : 37374026350768 = 1048576 * 35642649 + 32944.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77nX : 32944 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77nX : (37374026350768) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77nX E77nX). Qed.

Lemma M77nX : (37374026350768) mod 1048576 = 32944.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77nX E77nX). Qed.

Lemma E77nY : S 37374026350767 = 1048576 * 35642649 + 32944.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77nY : 32944 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77nY : (S 37374026350767) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77nY E77nY). Qed.

Lemma M77nY : (S 37374026350767) mod 1048576 = 32944.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77nY E77nY). Qed.
