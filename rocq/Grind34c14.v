(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c14.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66m2X : 4879104354 = 1048576 * 4653 + 80226.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66m2X : 80226 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66m2X : (4879104354) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66m2X E66m2X). Qed.

Lemma M66m2X : (4879104354) mod 1048576 = 80226.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66m2X E66m2X). Qed.

Lemma E66m2Y : S 4879104353 = 1048576 * 4653 + 80226.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66m2Y : 80226 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66m2Y : (S 4879104353) / 1048576 = 4653.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66m2Y E66m2Y). Qed.

Lemma M66m2Y : (S 4879104353) mod 1048576 = 80226.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66m2Y E66m2Y). Qed.
