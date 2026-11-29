(* ================================================================= *)
(* Phase 67 (companion): div/mod values, file Grind35c3.  At ~2.4 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E67f3X : 11761035290 = 1048576 * 11216 + 206874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67f3X : 206874 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67f3X : (11761035290) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67f3X E67f3X). Qed.

Lemma M67f3X : (11761035290) mod 1048576 = 206874.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67f3X E67f3X). Qed.

Lemma E67f3Y : S (S (S (S 11761035286))) = 1048576 * 11216 + 206874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67f3Y : 206874 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67f3Y : (S (S (S (S 11761035286)))) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67f3Y E67f3Y). Qed.

Lemma M67f3Y : (S (S (S (S 11761035286)))) mod 1048576 = 206874.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67f3Y E67f3Y). Qed.
