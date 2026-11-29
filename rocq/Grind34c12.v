(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c12.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66mX : 11761035290 = 1048576 * 11216 + 206874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66mX : 206874 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66mX : (11761035290) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66mX E66mX). Qed.

Lemma M66mX : (11761035290) mod 1048576 = 206874.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66mX E66mX). Qed.

Lemma E66mY : S (11761035287 + 2) = 1048576 * 11216 + 206874.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66mY : 206874 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66mY : (S (11761035287 + 2)) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66mY E66mY). Qed.

Lemma M66mY : (S (11761035287 + 2)) mod 1048576 = 206874.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66mY E66mY). Qed.
