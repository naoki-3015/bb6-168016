(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c12.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74mX : 4258174892346 = 1048576 * 4060912 + 31034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74mX : 31034 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74mX : (4258174892346) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74mX E74mX). Qed.

Lemma M74mX : (4258174892346) mod 1048576 = 31034.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74mX E74mX). Qed.

Lemma E74mY : S (4258174892343 + 2) = 1048576 * 4060912 + 31034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74mY : 31034 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74mY : (S (4258174892343 + 2)) / 1048576 = 4060912.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74mY E74mY). Qed.

Lemma M74mY : (S (4258174892343 + 2)) mod 1048576 = 31034.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74mY E74mY). Qed.
