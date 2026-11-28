(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c7.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65fpX : 4879104352 = 1048576 * 4653 + 80224.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65fpX : 80224 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65fpX : (4879104352) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65fpX E65fpX). Qed.

Lemma M65fpX : (4879104352) mod 1048576 = 80224.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65fpX E65fpX). Qed.

Lemma E65fpY : S (S (4879104351 - 1)) = 1048576 * 4653 + 80224.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65fpY : 80224 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65fpY : (S (S (4879104351 - 1))) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65fpY E65fpY). Qed.

Lemma M65fpY : (S (S (4879104351 - 1))) mod 1048576 = 80224.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65fpY E65fpY). Qed.
