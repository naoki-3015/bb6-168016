(* ================================================================= *)
(* Phase 76 (companion): div/mod values, file Grind44c13.  At ~1.87 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E76nX : 18687013175382 = 1048576 * 17821324 + 540758.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76nX : 540758 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76nX : (18687013175382) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76nX E76nX). Qed.

Lemma M76nX : (18687013175382) mod 1048576 = 540758.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76nX E76nX). Qed.

Lemma E76nY : S 18687013175381 = 1048576 * 17821324 + 540758.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT76nY : 540758 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D76nY : (S 18687013175381) / 1048576 = 17821324.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT76nY E76nY). Qed.

Lemma M76nY : (S 18687013175381) mod 1048576 = 540758.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT76nY E76nY). Qed.
