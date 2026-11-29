(* ================================================================= *)
(* Phase 68 (companion): div/mod values, file Grind36c10.  At ~5.26 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E68jX : 52629703875 = 1048576 * 50191 + 625859.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68jX : 625859 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68jX : (52629703875) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68jX E68jX). Qed.

Lemma M68jX : (52629703875) mod 1048576 = 625859.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68jX E68jX). Qed.

Lemma E68jY : S (S 52629703873) = 1048576 * 50191 + 625859.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68jY : 625859 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68jY : (S (S 52629703873)) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68jY E68jY). Qed.

Lemma M68jY : (S (S 52629703873)) mod 1048576 = 625859.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68jY E68jY). Qed.
