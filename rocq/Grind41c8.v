(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c8.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73gX : 1270499756130 = 1048576 * 1211642 + 1034338.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73gX : 1034338 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73gX : (1270499756130) / 1048576 = 1211642.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73gX E73gX). Qed.

Lemma M73gX : (1270499756130) mod 1048576 = 1034338.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73gX E73gX). Qed.

Lemma E73gY : S 1270499756129 = 1048576 * 1211642 + 1034338.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73gY : 1034338 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73gY : (S 1270499756129) / 1048576 = 1211642.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73gY E73gY). Qed.

Lemma M73gY : (S 1270499756129) mod 1048576 = 1034338.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73gY E73gY). Qed.
