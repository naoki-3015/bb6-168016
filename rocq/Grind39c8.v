(* ================================================================= *)
(* Phase 71 (companion): div/mod values, file Grind39c8.  At ~4.49 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E71gX : 321765375862 = 1048576 * 306859 + 393078.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71gX : 393078 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71gX : (321765375862) / 1048576 = 306859.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71gX E71gX). Qed.

Lemma M71gX : (321765375862) mod 1048576 = 393078.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71gX E71gX). Qed.

Lemma E71gY : S 321765375861 = 1048576 * 306859 + 393078.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71gY : 393078 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71gY : (S 321765375861) / 1048576 = 306859.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71gY E71gY). Qed.

Lemma M71gY : (S 321765375861) mod 1048576 = 393078.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71gY E71gY). Qed.
