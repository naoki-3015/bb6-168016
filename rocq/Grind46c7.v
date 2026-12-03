(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c7.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78fpX : 77683979725724 = 1048576 * 74085216 + 273308.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78fpX : 273308 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78fpX : (77683979725724) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78fpX E78fpX). Qed.

Lemma M78fpX : (77683979725724) mod 1048576 = 273308.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78fpX E78fpX). Qed.

Lemma E78fpY : S (S 77683979725722) = 1048576 * 74085216 + 273308.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78fpY : 273308 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78fpY : (S (S 77683979725722)) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78fpY E78fpY). Qed.

Lemma M78fpY : (S (S 77683979725722)) mod 1048576 = 273308.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78fpY E78fpY). Qed.
