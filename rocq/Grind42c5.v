(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c5.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74bX : 2511496264362 = 1048576 * 2395149 + 506538.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74bX : 506538 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74bX : (2511496264362) / 1048576 = 2395149.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74bX E74bX). Qed.

Lemma M74bX : (2511496264362) mod 1048576 = 506538.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74bX E74bX). Qed.

Lemma E74bY : S 2511496264361 = 1048576 * 2395149 + 506538.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74bY : 506538 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74bY : (S 2511496264361) / 1048576 = 2395149.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74bY E74bY). Qed.

Lemma M74bY : (S 2511496264361) mod 1048576 = 506538.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74bY E74bY). Qed.
