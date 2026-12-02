(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c7.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76fpX : 18687013175382 = 1048576 * 17821324 + 540758.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76fpX : 540758 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76fpX : (18687013175382) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76fpX E76fpX). Qed.

Lemma M76fpX : (18687013175382) mod 1048576 = 540758.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76fpX E76fpX). Qed.

Lemma E76fpY : S (S 18687013175380) = 1048576 * 17821324 + 540758.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76fpY : 540758 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76fpY : (S (S 18687013175380)) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76fpY E76fpY). Qed.

Lemma M76fpY : (S (S 18687013175380)) mod 1048576 = 540758.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76fpY E76fpY). Qed.
