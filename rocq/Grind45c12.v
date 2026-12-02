(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c12.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77mX : 37374026350770 = 1048576 * 35642649 + 32946.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77mX : 32946 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77mX : (37374026350770) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77mX E77mX). Qed.

Lemma M77mX : (37374026350770) mod 1048576 = 32946.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77mX E77mX). Qed.

Lemma E77mY : S (37374026350767 + 2) = 1048576 * 35642649 + 32946.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77mY : 32946 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77mY : (S (37374026350767 + 2)) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77mY E77mY). Qed.

Lemma M77mY : (S (37374026350767 + 2)) mod 1048576 = 32946.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77mY E77mY). Qed.
