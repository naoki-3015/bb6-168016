(* ================================================================= *)
(* Phase 72 (companion): div/mod values, file Grind40c7.  At ~9.04 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E72fpX : 904006860902 = 1048576 * 862128 + 131174.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72fpX : 131174 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72fpX : (904006860902) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72fpX E72fpX). Qed.

Lemma M72fpX : (904006860902) mod 1048576 = 131174.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72fpX E72fpX). Qed.

Lemma E72fpY : S (S 904006860900) = 1048576 * 862128 + 131174.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72fpY : 131174 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72fpY : (S (S 904006860900)) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72fpY E72fpY). Qed.

Lemma M72fpY : (S (S 904006860900)) mod 1048576 = 131174.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72fpY E72fpY). Qed.
