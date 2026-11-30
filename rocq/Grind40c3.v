(* ================================================================= *)
(* Phase 72 (companion): div/mod values, file Grind40c3.  At ~9.04 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E72f3X : 448515424902 = 1048576 * 427737 + 672390.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72f3X : 672390 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72f3X : (448515424902) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72f3X E72f3X). Qed.

Lemma M72f3X : (448515424902) mod 1048576 = 672390.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72f3X E72f3X). Qed.

Lemma E72f3Y : S (S (S (S 448515424898))) = 1048576 * 427737 + 672390.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT72f3Y : 672390 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D72f3Y : (S (S (S (S 448515424898)))) / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72f3Y E72f3Y). Qed.

Lemma M72f3Y : (S (S (S (S 448515424898)))) mod 1048576 = 672390.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72f3Y E72f3Y). Qed.
