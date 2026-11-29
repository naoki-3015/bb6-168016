(* ================================================================= *)
(* Phase 70 (companion): div/mod values, file Grind38c7.  At ~2.24 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E70fpX : 224257712448 = 1048576 * 213868 + 860480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70fpX : 860480 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70fpX : (224257712448) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70fpX E70fpX). Qed.

Lemma M70fpX : (224257712448) mod 1048576 = 860480.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70fpX E70fpX). Qed.

Lemma E70fpY : S (S 224257712446) = 1048576 * 213868 + 860480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70fpY : 860480 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70fpY : (S (S 224257712446)) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70fpY E70fpY). Qed.

Lemma M70fpY : (S (S 224257712446)) mod 1048576 = 860480.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70fpY E70fpY). Qed.
