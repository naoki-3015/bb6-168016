(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c9.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73iX : 1808013721806 = 1048576 * 1724256 + 262350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73iX : 262350 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73iX : (1808013721806) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73iX E73iX). Qed.

Lemma M73iX : (1808013721806) mod 1048576 = 262350.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73iX E73iX). Qed.

Lemma E73iY : S 1808013721805 = 1048576 * 1724256 + 262350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73iY : 262350 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73iY : (S 1808013721805) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73iY E73iY). Qed.

Lemma M73iY : (S 1808013721805) mod 1048576 = 262350.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73iY E73iY). Qed.
