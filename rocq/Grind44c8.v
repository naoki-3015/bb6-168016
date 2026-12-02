(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c8.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76gX : 11684714049079 = 1048576 * 11143411 + 716343.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76gX : 716343 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76gX : (11684714049079) / 1048576 = 11143411.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76gX E76gX). Qed.

Lemma M76gX : (11684714049079) mod 1048576 = 716343.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76gX E76gX). Qed.

Lemma E76gY : S 11684714049078 = 1048576 * 11143411 + 716343.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76gY : 716343 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76gY : (S 11684714049078) / 1048576 = 11143411.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76gY E76gY). Qed.

Lemma M76gY : (S 11684714049078) mod 1048576 = 716343.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76gY E76gY). Qed.
