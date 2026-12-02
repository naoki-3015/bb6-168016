(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c8.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77gX : 26452327195852 = 1048576 * 25226905 + 58572.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77gX : 58572 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77gX : (26452327195852) / 1048576 = 25226905.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77gX E77gX). Qed.

Lemma M77gX : (26452327195852) mod 1048576 = 58572.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77gX E77gX). Qed.

Lemma E77gY : S 26452327195851 = 1048576 * 25226905 + 58572.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77gY : 58572 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77gY : (S 26452327195851) / 1048576 = 25226905.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77gY E77gY). Qed.

Lemma M77gY : (S 26452327195851) mod 1048576 = 58572.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77gY E77gY). Qed.
