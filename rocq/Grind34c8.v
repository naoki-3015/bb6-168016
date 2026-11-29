(* ================================================================= *)
(* Phase 66 (companion): div/mod values, file Grind34c8.  At ~1.2 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E66gX : 6562513645 = 1048576 * 6258 + 525037.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66gX : 525037 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66gX : (6562513645) / 1048576 = 6258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66gX E66gX). Qed.

Lemma M66gX : (6562513645) mod 1048576 = 525037.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66gX E66gX). Qed.

Lemma E66gY : S 6562513644 = 1048576 * 6258 + 525037.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT66gY : 525037 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D66gY : (S 6562513644) / 1048576 = 6258.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT66gY E66gY). Qed.

Lemma M66gY : (S 6562513644) mod 1048576 = 525037.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT66gY E66gY). Qed.
