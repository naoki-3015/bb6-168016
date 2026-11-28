(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c10.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65jX : 4879104351 = 1048576 * 4653 + 80223.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65jX : 80223 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65jX : (4879104351) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65jX E65jX). Qed.

Lemma M65jX : (4879104351) mod 1048576 = 80223.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65jX E65jX). Qed.

Lemma E65jY : S (S (4879104351 - 1 - 1)) = 1048576 * 4653 + 80223.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65jY : 80223 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65jY : (S (S (4879104351 - 1 - 1))) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65jY E65jY). Qed.

Lemma M65jY : (S (S (4879104351 - 1 - 1))) mod 1048576 = 80223.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65jY E65jY). Qed.
