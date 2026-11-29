(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c11.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66kX : 11761035286 = 1048576 * 11216 + 206870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66kX : 206870 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66kX : (11761035286) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66kX E66kX). Qed.

Lemma M66kX : (11761035286) mod 1048576 = 206870.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66kX E66kX). Qed.

Lemma E66kY : (11761035287 + 2) - 3 = 1048576 * 11216 + 206870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66kY : 206870 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66kY : ((11761035287 + 2) - 3) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66kY E66kY). Qed.

Lemma M66kY : ((11761035287 + 2) - 3) mod 1048576 = 206870.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66kY E66kY). Qed.
