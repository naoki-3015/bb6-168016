(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c1.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75f1X : 4258174892345 = 1048576 * 4060912 + 31033.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75f1X : 31033 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75f1X : (4258174892345) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75f1X E75f1X). Qed.

Lemma M75f1X : (4258174892345) mod 1048576 = 31033.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75f1X E75f1X). Qed.

Lemma E75f1Y : (4258174892346 - 1) = 1048576 * 4060912 + 31033.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75f1Y : 31033 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75f1Y : ((4258174892346 - 1)) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75f1Y E75f1Y). Qed.

Lemma M75f1Y : ((4258174892346 - 1)) mod 1048576 = 31033.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75f1Y E75f1Y). Qed.
