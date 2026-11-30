(* ================================================================= *)
(* Phase 71 (companion): div/mod values, file Grind39c4.  At ~4.49 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E71hX : 448515424898 = 1048576 * 427737 + 672386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71hX : 672386 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71hX : (448515424898) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71hX E71hX). Qed.

Lemma M71hX : (448515424898) mod 1048576 = 672386.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71hX E71hX). Qed.

Lemma E71hY : (448515424899 - 1) = 1048576 * 427737 + 672386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71hY : 672386 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71hY : ((448515424899 - 1)) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71hY E71hY). Qed.

Lemma M71hY : ((448515424899 - 1)) mod 1048576 = 672386.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71hY E71hY). Qed.
