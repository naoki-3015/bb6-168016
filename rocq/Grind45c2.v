(* ================================================================= *)
(* Phase 77 (companion): div/mod values, file Grind45c2.  At ~3.74 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E77f2X : 18687013175383 = 1048576 * 17821324 + 540759.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77f2X : 540759 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77f2X : (18687013175383) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77f2X E77f2X). Qed.

Lemma M77f2X : (18687013175383) mod 1048576 = 540759.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77f2X E77f2X). Qed.

Lemma E77f2Y : S (S (S 18687013175380)) = 1048576 * 17821324 + 540759.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT77f2Y : 540759 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D77f2Y : (S (S (S 18687013175380))) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT77f2Y E77f2Y). Qed.

Lemma M77f2Y : (S (S (S 18687013175380))) mod 1048576 = 540759.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT77f2Y E77f2Y). Qed.
