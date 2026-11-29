(* ================================================================= *)
(* Phase 68 (companion): div/mod values, file Grind36c2.  At ~5.26 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E68f2X : 23522070581 = 1048576 * 22432 + 413749.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68f2X : 413749 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68f2X : (23522070581) / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68f2X E68f2X). Qed.

Lemma M68f2X : (23522070581) mod 1048576 = 413749.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68f2X E68f2X). Qed.

Lemma E68f2Y : S (S (S 23522070578)) = 1048576 * 22432 + 413749.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68f2Y : 413749 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68f2Y : (S (S (S 23522070578))) / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68f2Y E68f2Y). Qed.

Lemma M68f2Y : (S (S (S 23522070578))) mod 1048576 = 413749.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68f2Y E68f2Y). Qed.
