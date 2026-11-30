(* ================================================================= *)
(* Phase 72 (companion): div/mod values, file Grind40c12.  At ~9.04 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E72mX : 904006860904 = 1048576 * 862128 + 131176.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72mX : 131176 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72mX : (904006860904) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72mX E72mX). Qed.

Lemma M72mX : (904006860904) mod 1048576 = 131176.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72mX E72mX). Qed.

Lemma E72mY : S (904006860901 + 2) = 1048576 * 862128 + 131176.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72mY : 131176 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72mY : (S (904006860901 + 2)) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72mY E72mY). Qed.

Lemma M72mY : (S (904006860901 + 2)) mod 1048576 = 131176.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72mY E72mY). Qed.
