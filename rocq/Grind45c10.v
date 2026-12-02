(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c10.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77jX : 37374026350767 = 1048576 * 35642649 + 32943.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77jX : 32943 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77jX : (37374026350767) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77jX E77jX). Qed.

Lemma M77jX : (37374026350767) mod 1048576 = 32943.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77jX E77jX). Qed.

Lemma E77jY : S (S 37374026350765) = 1048576 * 35642649 + 32943.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77jY : 32943 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77jY : (S (S 37374026350765)) / 1048576 = 35642649.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77jY E77jY). Qed.

Lemma M77jY : (S (S 37374026350765)) mod 1048576 = 32943.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77jY E77jY). Qed.
