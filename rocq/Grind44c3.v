(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c3.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76f3X : 8516349784694 = 1048576 * 8121824 + 62070.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76f3X : 62070 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76f3X : (8516349784694) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76f3X E76f3X). Qed.

Lemma M76f3X : (8516349784694) mod 1048576 = 62070.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76f3X E76f3X). Qed.

Lemma E76f3Y : S (S (S (S 8516349784690))) = 1048576 * 8121824 + 62070.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76f3Y : 62070 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76f3Y : (S (S (S (S 8516349784690)))) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76f3Y E76f3Y). Qed.

Lemma M76f3Y : (S (S (S (S 8516349784690)))) mod 1048576 = 62070.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76f3Y E76f3Y). Qed.
