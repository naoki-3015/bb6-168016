(* ================================================================= *)
(* Phase 70 (companion): div/mod values, file Grind38c13.  At ~2.24 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E70nX : 224257712448 = 1048576 * 213868 + 860480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70nX : 860480 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70nX : (224257712448) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70nX E70nX). Qed.

Lemma M70nX : (224257712448) mod 1048576 = 860480.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70nX E70nX). Qed.

Lemma E70nY : S 224257712447 = 1048576 * 213868 + 860480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70nY : 860480 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70nY : (S 224257712447) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70nY E70nY). Qed.

Lemma M70nY : (S 224257712447) mod 1048576 = 860480.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70nY E70nY). Qed.
