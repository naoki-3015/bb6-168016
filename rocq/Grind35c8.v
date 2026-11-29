(* ================================================================= *)
(* Phase 67 (companion): div/mod values, file Grind35c8.  At ~2.4 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E67gX : 13187741966 = 1048576 * 12576 + 850190.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67gX : 850190 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67gX : (13187741966) / 1048576 = 12576.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67gX E67gX). Qed.

Lemma M67gX : (13187741966) mod 1048576 = 850190.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67gX E67gX). Qed.

Lemma E67gY : S 13187741965 = 1048576 * 12576 + 850190.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67gY : 850190 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67gY : (S 13187741965) / 1048576 = 12576.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67gY E67gY). Qed.

Lemma M67gY : (S 13187741965) mod 1048576 = 850190.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67gY E67gY). Qed.
