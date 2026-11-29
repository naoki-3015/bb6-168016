(* ================================================================= *)
(* Phase 69 (companion): div/mod values, file Grind37c12.  At ~1.05 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E69mX : 105259407758 = 1048576 * 100383 + 203150.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69mX : 203150 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69mX : (105259407758) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69mX E69mX). Qed.

Lemma M69mX : (105259407758) mod 1048576 = 203150.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69mX E69mX). Qed.

Lemma E69mY : S (105259407755 + 2) = 1048576 * 100383 + 203150.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69mY : 203150 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69mY : (S (105259407755 + 2)) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69mY E69mY). Qed.

Lemma M69mY : (S (105259407755 + 2)) mod 1048576 = 203150.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69mY E69mY). Qed.
