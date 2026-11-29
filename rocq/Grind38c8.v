(* ================================================================= *)
(* Phase 70 (companion): div/mod values, file Grind38c8.  At ~2.24 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E70gX : 149972557539 = 1048576 * 143024 + 1023715.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70gX : 1023715 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70gX : (149972557539) / 1048576 = 143024.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70gX E70gX). Qed.

Lemma M70gX : (149972557539) mod 1048576 = 1023715.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70gX E70gX). Qed.

Lemma E70gY : S 149972557538 = 1048576 * 143024 + 1023715.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70gY : 1023715 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70gY : (S 149972557538) / 1048576 = 143024.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70gY E70gY). Qed.

Lemma M70gY : (S 149972557538) mod 1048576 = 1023715.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70gY E70gY). Qed.
