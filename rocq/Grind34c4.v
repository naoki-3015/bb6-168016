(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c4.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66hX : 11761035286 = 1048576 * 11216 + 206870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66hX : 206870 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66hX : (11761035286) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66hX E66hX). Qed.

Lemma M66hX : (11761035286) mod 1048576 = 206870.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66hX E66hX). Qed.

Lemma E66hY : (11761035287 - 1) = 1048576 * 11216 + 206870.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66hY : 206870 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66hY : ((11761035287 - 1)) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66hY E66hY). Qed.

Lemma M66hY : ((11761035287 - 1)) mod 1048576 = 206870.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66hY E66hY). Qed.
