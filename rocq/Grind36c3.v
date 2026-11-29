(* ================================================================= *)
(* Phase 68 (companion): div/mod values, file Grind36c3.  At ~5.26 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E68f3X : 23522070582 = 1048576 * 22432 + 413750.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68f3X : 413750 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68f3X : (23522070582) / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68f3X E68f3X). Qed.

Lemma M68f3X : (23522070582) mod 1048576 = 413750.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68f3X E68f3X). Qed.

Lemma E68f3Y : S (S (S (S 23522070578))) = 1048576 * 22432 + 413750.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68f3Y : 413750 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68f3Y : (S (S (S (S 23522070578)))) / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68f3Y E68f3Y). Qed.

Lemma M68f3Y : (S (S (S (S 23522070578)))) mod 1048576 = 413750.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68f3Y E68f3Y). Qed.
