(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c5.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76bX : 11684714049078 = 1048576 * 11143411 + 716342.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76bX : 716342 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76bX : (11684714049078) / 1048576 = 11143411.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76bX E76bX). Qed.

Lemma M76bX : (11684714049078) mod 1048576 = 716342.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76bX E76bX). Qed.

Lemma E76bY : S 11684714049077 = 1048576 * 11143411 + 716342.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76bY : 716342 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76bY : (S 11684714049077) / 1048576 = 11143411.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76bY E76bY). Qed.

Lemma M76bY : (S 11684714049077) mod 1048576 = 716342.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76bY E76bY). Qed.
