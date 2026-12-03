(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c11.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78kX : 77683979725722 = 1048576 * 74085216 + 273306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78kX : 273306 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78kX : (77683979725722) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78kX E78kX). Qed.

Lemma M78kX : (77683979725722) mod 1048576 = 273306.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78kX E78kX). Qed.

Lemma E78kY : (77683979725723 + 2) - 3 = 1048576 * 74085216 + 273306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78kY : 273306 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78kY : ((77683979725723 + 2) - 3) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78kY E78kY). Qed.

Lemma M78kY : ((77683979725723 + 2) - 3) mod 1048576 = 273306.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78kY E78kY). Qed.
