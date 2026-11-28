(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c9.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65iX : 4879104350 = 1048576 * 4653 + 80222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65iX : 80222 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65iX : (4879104350) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65iX E65iX). Qed.

Lemma M65iX : (4879104350) mod 1048576 = 80222.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65iX E65iX). Qed.

Lemma E65iY : S (4879104351 - 1 - 1) = 1048576 * 4653 + 80222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65iY : 80222 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65iY : (S (4879104351 - 1 - 1)) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65iY E65iY). Qed.

Lemma M65iY : (S (4879104351 - 1 - 1)) mod 1048576 = 80222.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65iY E65iY). Qed.
