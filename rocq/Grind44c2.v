(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c2.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76f2X : 8516349784693 = 1048576 * 8121824 + 62069.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76f2X : 62069 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76f2X : (8516349784693) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76f2X E76f2X). Qed.

Lemma M76f2X : (8516349784693) mod 1048576 = 62069.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76f2X E76f2X). Qed.

Lemma E76f2Y : S (S (S 8516349784690)) = 1048576 * 8121824 + 62069.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76f2Y : 62069 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76f2Y : (S (S (S 8516349784690))) / 1048576 = 8121824.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76f2Y E76f2Y). Qed.

Lemma M76f2Y : (S (S (S 8516349784690))) mod 1048576 = 62069.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76f2Y E76f2Y). Qed.
