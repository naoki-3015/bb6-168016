(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c14.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75m2X : 4258174892346 = 1048576 * 4060912 + 31034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75m2X : 31034 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75m2X : (4258174892346) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75m2X E75m2X). Qed.

Lemma M75m2X : (4258174892346) mod 1048576 = 31034.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75m2X E75m2X). Qed.

Lemma E75m2Y : S 4258174892345 = 1048576 * 4060912 + 31034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75m2Y : 31034 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75m2Y : (S 4258174892345) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75m2Y E75m2Y). Qed.

Lemma M75m2Y : (S 4258174892345) mod 1048576 = 31034.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75m2Y E75m2Y). Qed.
