(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c5.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73bX : 1270499756129 = 1048576 * 1211642 + 1034337.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73bX : 1034337 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73bX : (1270499756129) / 1048576 = 1211642.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73bX E73bX). Qed.

Lemma M73bX : (1270499756129) mod 1048576 = 1034337.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73bX E73bX). Qed.

Lemma E73bY : S 1270499756128 = 1048576 * 1211642 + 1034337.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73bY : 1034337 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73bY : (S 1270499756128) / 1048576 = 1211642.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73bY E73bY). Qed.

Lemma M73bY : (S 1270499756128) mod 1048576 = 1034337.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73bY E73bY). Qed.
