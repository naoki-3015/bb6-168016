(* ================================================================= *)
(* Phase 63 (companion): div/mod values, file Grind32c8.  At ~2.4 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E64gX : 1714721273 = 1048576 * 1635 + 299513.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64gX : 299513 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64gX : (1714721273) / 1048576 = 1635.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64gX E64gX). Qed.

Lemma M64gX : (1714721273) mod 1048576 = 299513.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64gX E64gX). Qed.

Lemma E64gY : S 1714721272 = 1048576 * 1635 + 299513.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64gY : 299513 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64gY : (S 1714721272) / 1048576 = 1635.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64gY E64gY). Qed.

Lemma M64gY : (S 1714721272) mod 1048576 = 299513.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64gY E64gY). Qed.
