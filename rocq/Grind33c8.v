(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c8.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65gX : 3482565562 = 1048576 * 3321 + 244666.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65gX : 244666 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65gX : (3482565562) / 1048576 = 3321.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65gX E65gX). Qed.

Lemma M65gX : (3482565562) mod 1048576 = 244666.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65gX E65gX). Qed.

Lemma E65gY : S 3482565561 = 1048576 * 3321 + 244666.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65gY : 244666 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65gY : (S 3482565561) / 1048576 = 3321.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65gY E65gY). Qed.

Lemma M65gY : (S 3482565561) mod 1048576 = 244666.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65gY E65gY). Qed.
