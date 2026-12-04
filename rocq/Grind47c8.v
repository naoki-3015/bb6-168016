(* ================================================================= *)
(* Phase 79 (companion): div/mod values, file Grind47c8.  At ~1.55 x 10^14     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E79gX : 110523173716184 = 1048576 * 105403112 + 147672.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79gX : 147672 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79gX : (110523173716184) / 1048576 = 105403112.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79gX E79gX). Qed.

Lemma M79gX : (110523173716184) mod 1048576 = 147672.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79gX E79gX). Qed.

Lemma E79gY : S 110523173716183 = 1048576 * 105403112 + 147672.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79gY : 147672 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79gY : (S 110523173716183) / 1048576 = 105403112.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79gY E79gY). Qed.

Lemma M79gY : (S 110523173716183) mod 1048576 = 147672.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79gY E79gY). Qed.
