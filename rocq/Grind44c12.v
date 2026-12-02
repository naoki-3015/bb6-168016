(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c12.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76mX : 18687013175384 = 1048576 * 17821324 + 540760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76mX : 540760 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76mX : (18687013175384) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76mX E76mX). Qed.

Lemma M76mX : (18687013175384) mod 1048576 = 540760.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76mX E76mX). Qed.

Lemma E76mY : S (18687013175381 + 2) = 1048576 * 17821324 + 540760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76mY : 540760 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76mY : (S (18687013175381 + 2)) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76mY E76mY). Qed.

Lemma M76mY : (S (18687013175381 + 2)) mod 1048576 = 540760.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76mY E76mY). Qed.
