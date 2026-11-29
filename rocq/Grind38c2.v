(* ================================================================= *)
(* Phase 70 (companion): div/mod values, file Grind38c2.  At ~2.24 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E70f2X : 105259407757 = 1048576 * 100383 + 203149.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70f2X : 203149 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70f2X : (105259407757) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70f2X E70f2X). Qed.

Lemma M70f2X : (105259407757) mod 1048576 = 203149.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70f2X E70f2X). Qed.

Lemma E70f2Y : S (S (S 105259407754)) = 1048576 * 100383 + 203149.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT70f2Y : 203149 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D70f2Y : (S (S (S 105259407754))) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT70f2Y E70f2Y). Qed.

Lemma M70f2Y : (S (S (S 105259407754))) mod 1048576 = 203149.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT70f2Y E70f2Y). Qed.
