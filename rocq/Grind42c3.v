(* ================================================================= *)
(* Phase 74 (companion): div/mod values, file Grind42c3.  At ~3.62 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E74f3X : 1808013721810 = 1048576 * 1724256 + 262354.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74f3X : 262354 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74f3X : (1808013721810) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74f3X E74f3X). Qed.

Lemma M74f3X : (1808013721810) mod 1048576 = 262354.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74f3X E74f3X). Qed.

Lemma E74f3Y : S (S (S (S 1808013721806))) = 1048576 * 1724256 + 262354.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT74f3Y : 262354 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D74f3Y : (S (S (S (S 1808013721806)))) / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74f3Y E74f3Y). Qed.

Lemma M74f3Y : (S (S (S (S 1808013721806)))) mod 1048576 = 262354.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74f3Y E74f3Y). Qed.
