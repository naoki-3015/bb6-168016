(* ================================================================= *)
(* Phase 63 (companion): div/mod values, file Grind32c3.  At ~2.4 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E64f3X : 1191297122 = 1048576 * 1136 + 114786.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64f3X : 114786 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64f3X : (1191297122) / 1048576 = 1136.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64f3X E64f3X). Qed.

Lemma M64f3X : (1191297122) mod 1048576 = 114786.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64f3X E64f3X). Qed.

Lemma E64f3Y : S (S (S (S 1191297118))) = 1048576 * 1136 + 114786.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64f3Y : 114786 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64f3Y : (S (S (S (S 1191297118)))) / 1048576 = 1136.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64f3Y E64f3Y). Qed.

Lemma M64f3Y : (S (S (S (S 1191297118)))) mod 1048576 = 114786.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64f3Y E64f3Y). Qed.
