(* ================================================================= *)
(* Phase 79 (companion): div/mod values, file Grind47c12.  At ~1.55 x 10^14     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E79mX : 155367959451454 = 1048576 * 148170432 + 546622.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79mX : 546622 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79mX : (155367959451454) / 1048576 = 148170432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79mX E79mX). Qed.

Lemma M79mX : (155367959451454) mod 1048576 = 546622.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79mX E79mX). Qed.

Lemma E79mY : S (155367959451451 + 2) = 1048576 * 148170432 + 546622.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79mY : 546622 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79mY : (S (155367959451451 + 2)) / 1048576 = 148170432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79mY E79mY). Qed.

Lemma M79mY : (S (155367959451451 + 2)) mod 1048576 = 546622.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79mY E79mY). Qed.
