(* ================================================================= *)
(* Phase 71 (companion): div/mod values, file Grind39c3.  At ~4.49 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E71f3X : 224257712450 = 1048576 * 213868 + 860482.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71f3X : 860482 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71f3X : (224257712450) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71f3X E71f3X). Qed.

Lemma M71f3X : (224257712450) mod 1048576 = 860482.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71f3X E71f3X). Qed.

Lemma E71f3Y : S (S (S (S 224257712446))) = 1048576 * 213868 + 860482.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT71f3Y : 860482 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D71f3Y : (S (S (S (S 224257712446)))) / 1048576 = 213868.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT71f3Y E71f3Y). Qed.

Lemma M71f3Y : (S (S (S (S 224257712446)))) mod 1048576 = 860482.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT71f3Y E71f3Y). Qed.
