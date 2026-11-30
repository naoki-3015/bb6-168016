(* ================================================================= *)
(* Phase 73 (companion): div/mod values, file Grind41c14.  At ~1.81 x 10^12     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E73m2X : 904006860904 = 1048576 * 862128 + 131176.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73m2X : 131176 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73m2X : (904006860904) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73m2X E73m2X). Qed.

Lemma M73m2X : (904006860904) mod 1048576 = 131176.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73m2X E73m2X). Qed.

Lemma E73m2Y : S 904006860903 = 1048576 * 862128 + 131176.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT73m2Y : 131176 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D73m2Y : (S 904006860903) / 1048576 = 862128.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT73m2Y E73m2Y). Qed.

Lemma M73m2Y : (S 904006860903) mod 1048576 = 131176.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT73m2Y E73m2Y). Qed.
