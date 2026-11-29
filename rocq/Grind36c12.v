(* ================================================================= *)
(* Phase 68 (companion): div/mod values, file Grind36c12.  At ~5.26 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E68mX : 52629703878 = 1048576 * 50191 + 625862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68mX : 625862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68mX : (52629703878) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68mX E68mX). Qed.

Lemma M68mX : (52629703878) mod 1048576 = 625862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68mX E68mX). Qed.

Lemma E68mY : S (52629703875 + 2) = 1048576 * 50191 + 625862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68mY : 625862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68mY : (S (52629703875 + 2)) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68mY E68mY). Qed.

Lemma M68mY : (S (52629703875 + 2)) mod 1048576 = 625862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68mY E68mY). Qed.
