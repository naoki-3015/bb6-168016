(* ================================================================= *)
(* Phase 70 (companion): div/mod values, file Grind38c12.  At ~2.24 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E70mX : 224257712450 = 1048576 * 213868 + 860482.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70mX : 860482 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70mX : (224257712450) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70mX E70mX). Qed.

Lemma M70mX : (224257712450) mod 1048576 = 860482.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70mX E70mX). Qed.

Lemma E70mY : S (224257712447 + 2) = 1048576 * 213868 + 860482.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70mY : 860482 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70mY : (S (224257712447 + 2)) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70mY E70mY). Qed.

Lemma M70mY : (S (224257712447 + 2)) mod 1048576 = 860482.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70mY E70mY). Qed.
