(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c6.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74eX : 4258174892343 = 1048576 * 4060912 + 31031.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74eX : 31031 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74eX : (4258174892343) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74eX E74eX). Qed.

Lemma M74eX : (4258174892343) mod 1048576 = 31031.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74eX E74eX). Qed.

Lemma E74eY : S 4258174892342 = 1048576 * 4060912 + 31031.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74eY : 31031 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74eY : (S 4258174892342) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74eY E74eY). Qed.

Lemma M74eY : (S 4258174892342) mod 1048576 = 31031.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74eY E74eY). Qed.
