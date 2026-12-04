(* ================================================================= *)
(* Phase 79 (companion): div/mod values, file Grind47c7.  At ~1.55 x 10^14     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E79fpX : 155367959451452 = 1048576 * 148170432 + 546620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79fpX : 546620 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79fpX : (155367959451452) / 1048576 = 148170432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79fpX E79fpX). Qed.

Lemma M79fpX : (155367959451452) mod 1048576 = 546620.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79fpX E79fpX). Qed.

Lemma E79fpY : S (S 155367959451450) = 1048576 * 148170432 + 546620.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79fpY : 546620 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79fpY : (S (S 155367959451450)) / 1048576 = 148170432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79fpY E79fpY). Qed.

Lemma M79fpY : (S (S 155367959451450)) mod 1048576 = 546620.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79fpY E79fpY). Qed.
