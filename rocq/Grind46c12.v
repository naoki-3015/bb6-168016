(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c12.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78mX : 77683979725726 = 1048576 * 74085216 + 273310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78mX : 273310 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78mX : (77683979725726) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78mX E78mX). Qed.

Lemma M78mX : (77683979725726) mod 1048576 = 273310.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78mX E78mX). Qed.

Lemma E78mY : S (77683979725723 + 2) = 1048576 * 74085216 + 273310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78mY : 273310 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78mY : (S (77683979725723 + 2)) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78mY E78mY). Qed.

Lemma M78mY : (S (77683979725723 + 2)) mod 1048576 = 273310.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78mY E78mY). Qed.
