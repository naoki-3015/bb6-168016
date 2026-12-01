(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c8.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74gX : 2511496264363 = 1048576 * 2395149 + 506539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74gX : 506539 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74gX : (2511496264363) / 1048576 = 2395149.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74gX E74gX). Qed.

Lemma M74gX : (2511496264363) mod 1048576 = 506539.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74gX E74gX). Qed.

Lemma E74gY : S 2511496264362 = 1048576 * 2395149 + 506539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74gY : 506539 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74gY : (S 2511496264362) / 1048576 = 2395149.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74gY E74gY). Qed.

Lemma M74gY : (S 2511496264362) mod 1048576 = 506539.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74gY E74gY). Qed.
