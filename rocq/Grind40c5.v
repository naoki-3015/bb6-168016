(* ================================================================= *)
(* Phase 72 (companion): div/mod values, file Grind40c5.  At ~9.04 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E72bX : 658375001412 = 1048576 * 627875 + 345412.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72bX : 345412 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72bX : (658375001412) / 1048576 = 627875.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72bX E72bX). Qed.

Lemma M72bX : (658375001412) mod 1048576 = 345412.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72bX E72bX). Qed.

Lemma E72bY : S 658375001411 = 1048576 * 627875 + 345412.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72bY : 345412 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72bY : (S 658375001411) / 1048576 = 627875.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72bY E72bY). Qed.

Lemma M72bY : (S 658375001411) mod 1048576 = 345412.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72bY E72bY). Qed.
