(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c9.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78iX : 77683979725722 = 1048576 * 74085216 + 273306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78iX : 273306 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78iX : (77683979725722) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78iX E78iX). Qed.

Lemma M78iX : (77683979725722) mod 1048576 = 273306.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78iX E78iX). Qed.

Lemma E78iY : S 77683979725721 = 1048576 * 74085216 + 273306.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78iY : 273306 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78iY : (S 77683979725721) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78iY E78iY). Qed.

Lemma M78iY : (S 77683979725721) mod 1048576 = 273306.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78iY E78iY). Qed.
