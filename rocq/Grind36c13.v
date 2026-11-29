(* ================================================================= *)
(* Phase 68 (companion): div/mod values, file Grind36c13.  At ~5.26 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E68nX : 52629703876 = 1048576 * 50191 + 625860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68nX : 625860 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68nX : (52629703876) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68nX E68nX). Qed.

Lemma M68nX : (52629703876) mod 1048576 = 625860.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68nX E68nX). Qed.

Lemma E68nY : S 52629703875 = 1048576 * 50191 + 625860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT68nY : 625860 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D68nY : (S 52629703875) / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT68nY E68nY). Qed.

Lemma M68nY : (S 52629703875) mod 1048576 = 625860.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT68nY E68nY). Qed.
