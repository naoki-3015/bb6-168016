(* ================================================================= *)
(* Phase 69 (companion): div/mod values, file Grind37c8.  At ~1.05 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E69gX : 54204527086 = 1048576 * 51693 + 487918.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69gX : 487918 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69gX : (54204527086) / 1048576 = 51693.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69gX E69gX). Qed.

Lemma M69gX : (54204527086) mod 1048576 = 487918.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69gX E69gX). Qed.

Lemma E69gY : S 54204527085 = 1048576 * 51693 + 487918.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69gY : 487918 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69gY : (S 54204527085) / 1048576 = 51693.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69gY E69gY). Qed.

Lemma M69gY : (S 54204527085) mod 1048576 = 487918.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69gY E69gY). Qed.
