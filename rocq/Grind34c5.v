(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c5.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66bX : 6562513644 = 1048576 * 6258 + 525036.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66bX : 525036 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66bX : (6562513644) / 1048576 = 6258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66bX E66bX). Qed.

Lemma M66bX : (6562513644) mod 1048576 = 525036.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66bX E66bX). Qed.

Lemma E66bY : S 6562513643 = 1048576 * 6258 + 525036.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66bY : 525036 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66bY : (S 6562513643) / 1048576 = 6258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66bY E66bY). Qed.

Lemma M66bY : (S 6562513643) mod 1048576 = 525036.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66bY E66bY). Qed.
