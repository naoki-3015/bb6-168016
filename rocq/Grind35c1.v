(* ================================================================= *)
(* Phase 67 (companion): div/mod values, file Grind35c1.  At ~2.4 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E67f1X : 11761035289 = 1048576 * 11216 + 206873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67f1X : 206873 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67f1X : (11761035289) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67f1X E67f1X). Qed.

Lemma M67f1X : (11761035289) mod 1048576 = 206873.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67f1X E67f1X). Qed.

Lemma E67f1Y : (11761035290 - 1) = 1048576 * 11216 + 206873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67f1Y : 206873 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67f1Y : ((11761035290 - 1)) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67f1Y E67f1Y). Qed.

Lemma M67f1Y : ((11761035290 - 1)) mod 1048576 = 206873.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67f1Y E67f1Y). Qed.
