(* ================================================================= *)
(* Phase 69 (companion): div/mod values, file Grind37c3.  At ~1.05 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E69f3X : 52629703878 = 1048576 * 50191 + 625862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69f3X : 625862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69f3X : (52629703878) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69f3X E69f3X). Qed.

Lemma M69f3X : (52629703878) mod 1048576 = 625862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69f3X E69f3X). Qed.

Lemma E69f3Y : S (S (S (S 52629703874))) = 1048576 * 50191 + 625862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69f3Y : 625862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69f3Y : (S (S (S (S 52629703874)))) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69f3Y E69f3Y). Qed.

Lemma M69f3Y : (S (S (S (S 52629703874)))) mod 1048576 = 625862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69f3Y E69f3Y). Qed.
