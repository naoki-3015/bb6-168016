(* ================================================================= *)
(* Phase 67 (companion): div/mod values, file Grind35c12.  At ~2.4 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E67mX : 23522070582 = 1048576 * 22432 + 413750.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67mX : 413750 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67mX : (23522070582) / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67mX E67mX). Qed.

Lemma M67mX : (23522070582) mod 1048576 = 413750.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67mX E67mX). Qed.

Lemma E67mY : S (23522070579 + 2) = 1048576 * 22432 + 413750.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67mY : 413750 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67mY : (S (23522070579 + 2)) / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67mY E67mY). Qed.

Lemma M67mY : (S (23522070579 + 2)) mod 1048576 = 413750.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67mY E67mY). Qed.
