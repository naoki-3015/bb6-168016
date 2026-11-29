(* ================================================================= *)
(* Phase 69 (companion): div/mod values, file Grind37c7.  At ~1.05 x 10^11     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E69fpX : 105259407756 = 1048576 * 100383 + 203148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69fpX : 203148 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69fpX : (105259407756) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69fpX E69fpX). Qed.

Lemma M69fpX : (105259407756) mod 1048576 = 203148.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69fpX E69fpX). Qed.

Lemma E69fpY : S (S 105259407754) = 1048576 * 100383 + 203148.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT69fpY : 203148 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D69fpY : (S (S 105259407754)) / 1048576 = 100383.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69fpY E69fpY). Qed.

Lemma M69fpY : (S (S 105259407754)) mod 1048576 = 203148.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69fpY E69fpY). Qed.
