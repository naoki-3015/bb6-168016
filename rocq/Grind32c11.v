(* ================================================================= *)
(* Phase 63 (companion): div/mod values, file Grind32c11.  At ~2.4 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E64kX : 2439552172 = 1048576 * 2326 + 564396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64kX : 564396 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64kX : (2439552172) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64kX E64kX). Qed.

Lemma M64kX : (2439552172) mod 1048576 = 564396.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64kX E64kX). Qed.

Lemma E64kY : (2439552173 + 2) - 3 = 1048576 * 2326 + 564396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64kY : 564396 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64kY : ((2439552173 + 2) - 3) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64kY E64kY). Qed.

Lemma M64kY : ((2439552173 + 2) - 3) mod 1048576 = 564396.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64kY E64kY). Qed.
