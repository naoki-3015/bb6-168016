(* ================================================================= *)
(* Phase 71 (companion): div/mod values, file Grind39c10.  At ~4.49 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E71jX : 448515424899 = 1048576 * 427737 + 672387.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71jX : 672387 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71jX : (448515424899) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71jX E71jX). Qed.

Lemma M71jX : (448515424899) mod 1048576 = 672387.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71jX E71jX). Qed.

Lemma E71jY : S (S 448515424897) = 1048576 * 427737 + 672387.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71jY : 672387 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71jY : (S (S 448515424897)) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71jY E71jY). Qed.

Lemma M71jY : (S (S 448515424897)) mod 1048576 = 672387.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71jY E71jY). Qed.
