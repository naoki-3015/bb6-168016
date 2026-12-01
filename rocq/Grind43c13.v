(* ================================================================= *)
(* Phase 75 (companion): div/mod values, file Grind43c13.  At ~8.52 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E75nX : 8516349784692 = 1048576 * 8121824 + 62068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75nX : 62068 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75nX : (8516349784692) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75nX E75nX). Qed.

Lemma M75nX : (8516349784692) mod 1048576 = 62068.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75nX E75nX). Qed.

Lemma E75nY : S 8516349784691 = 1048576 * 8121824 + 62068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT75nY : 62068 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D75nY : (S 8516349784691) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT75nY E75nY). Qed.

Lemma M75nY : (S 8516349784691) mod 1048576 = 62068.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT75nY E75nY). Qed.
