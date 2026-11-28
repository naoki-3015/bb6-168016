(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c12.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65mX : 4879104354 = 1048576 * 4653 + 80226.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65mX : 80226 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65mX : (4879104354) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65mX E65mX). Qed.

Lemma M65mX : (4879104354) mod 1048576 = 80226.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65mX E65mX). Qed.

Lemma E65mY : S (4879104351 + 2) = 1048576 * 4653 + 80226.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65mY : 80226 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65mY : (S (4879104351 + 2)) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65mY E65mY). Qed.

Lemma M65mY : (S (4879104351 + 2)) mod 1048576 = 80226.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65mY E65mY). Qed.
