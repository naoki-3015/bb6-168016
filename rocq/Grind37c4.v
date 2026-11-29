(* ================================================================= *)
(* Phase 69 (companion): div/mod values, file Grind37c4.  At ~1.05 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E69hX : 105259407754 = 1048576 * 100383 + 203146.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69hX : 203146 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69hX : (105259407754) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69hX E69hX). Qed.

Lemma M69hX : (105259407754) mod 1048576 = 203146.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69hX E69hX). Qed.

Lemma E69hY : (105259407755 - 1) = 1048576 * 100383 + 203146.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69hY : 203146 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69hY : ((105259407755 - 1)) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69hY E69hY). Qed.

Lemma M69hY : ((105259407755 - 1)) mod 1048576 = 203146.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69hY E69hY). Qed.
