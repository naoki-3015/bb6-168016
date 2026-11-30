(* ================================================================= *)
(* Phase 72 (companion): div/mod values, file Grind40c4.  At ~9.04 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E72hX : 904006860900 = 1048576 * 862128 + 131172.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72hX : 131172 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72hX : (904006860900) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72hX E72hX). Qed.

Lemma M72hX : (904006860900) mod 1048576 = 131172.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72hX E72hX). Qed.

Lemma E72hY : (904006860901 - 1) = 1048576 * 862128 + 131172.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72hY : 131172 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72hY : ((904006860901 - 1)) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72hY E72hY). Qed.

Lemma M72hY : ((904006860901 - 1)) mod 1048576 = 131172.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72hY E72hY). Qed.
