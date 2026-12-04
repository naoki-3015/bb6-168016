(* ================================================================= *)
(* Phase 79 (companion): div/mod values, file Grind47c10.  At ~1.55 x 10^14     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E79jX : 155367959451451 = 1048576 * 148170432 + 546619.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79jX : 546619 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79jX : (155367959451451) / 1048576 = 148170432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79jX E79jX). Qed.

Lemma M79jX : (155367959451451) mod 1048576 = 546619.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79jX E79jX). Qed.

Lemma E79jY : S (S 155367959451449) = 1048576 * 148170432 + 546619.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79jY : 546619 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79jY : (S (S 155367959451449)) / 1048576 = 148170432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79jY E79jY). Qed.

Lemma M79jY : (S (S 155367959451449)) mod 1048576 = 546619.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79jY E79jY). Qed.
