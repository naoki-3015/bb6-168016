(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c10.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66jX : 11761035287 = 1048576 * 11216 + 206871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66jX : 206871 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66jX : (11761035287) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66jX E66jX). Qed.

Lemma M66jX : (11761035287) mod 1048576 = 206871.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66jX E66jX). Qed.

Lemma E66jY : S (S 11761035285) = 1048576 * 11216 + 206871.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66jY : 206871 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66jY : (S (S 11761035285)) / 1048576 = 11216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66jY E66jY). Qed.

Lemma M66jY : (S (S 11761035285)) mod 1048576 = 206871.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66jY E66jY). Qed.
