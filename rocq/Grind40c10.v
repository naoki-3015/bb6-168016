(* ================================================================= *)
(* Phase 72 (companion): div/mod values, file Grind40c10.  At ~9.04 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E72jX : 904006860901 = 1048576 * 862128 + 131173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72jX : 131173 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72jX : (904006860901) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72jX E72jX). Qed.

Lemma M72jX : (904006860901) mod 1048576 = 131173.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72jX E72jX). Qed.

Lemma E72jY : S (S 904006860899) = 1048576 * 862128 + 131173.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72jY : 131173 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72jY : (S (S 904006860899)) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72jY E72jY). Qed.

Lemma M72jY : (S (S 904006860899)) mod 1048576 = 131173.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72jY E72jY). Qed.
