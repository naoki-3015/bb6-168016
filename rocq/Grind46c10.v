(* ================================================================= *)
(* Phase 78 (companion): div/mod values, file Grind46c10.  At ~7.77 x 10^13     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E78jX : 77683979725723 = 1048576 * 74085216 + 273307.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78jX : 273307 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78jX : (77683979725723) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78jX E78jX). Qed.

Lemma M78jX : (77683979725723) mod 1048576 = 273307.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78jX E78jX). Qed.

Lemma E78jY : S (S 77683979725721) = 1048576 * 74085216 + 273307.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT78jY : 273307 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D78jY : (S (S 77683979725721)) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT78jY E78jY). Qed.

Lemma M78jY : (S (S 77683979725721)) mod 1048576 = 273307.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT78jY E78jY). Qed.
