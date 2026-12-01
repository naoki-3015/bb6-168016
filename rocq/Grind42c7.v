(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c7.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74fpX : 4258174892344 = 1048576 * 4060912 + 31032.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74fpX : 31032 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74fpX : (4258174892344) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74fpX E74fpX). Qed.

Lemma M74fpX : (4258174892344) mod 1048576 = 31032.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74fpX E74fpX). Qed.

Lemma E74fpY : S (S 4258174892342) = 1048576 * 4060912 + 31032.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74fpY : 31032 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74fpY : (S (S 4258174892342)) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74fpY E74fpY). Qed.

Lemma M74fpY : (S (S 4258174892342)) mod 1048576 = 31032.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74fpY E74fpY). Qed.
