(* ================================================================= *)
(* Phase 63 (companion): div/mod values, file Grind32c5.  At ~2.4 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E64bX : 1714721272 = 1048576 * 1635 + 299512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64bX : 299512 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64bX : (1714721272) / 1048576 = 1635.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64bX E64bX). Qed.

Lemma M64bX : (1714721272) mod 1048576 = 299512.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64bX E64bX). Qed.

Lemma E64bY : S (1714721272 - 1) = 1048576 * 1635 + 299512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64bY : 299512 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64bY : (S (1714721272 - 1)) / 1048576 = 1635.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64bY E64bY). Qed.

Lemma M64bY : (S (1714721272 - 1)) mod 1048576 = 299512.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64bY E64bY). Qed.
