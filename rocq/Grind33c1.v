(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c1.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65f1X : 2439552175 = 1048576 * 2326 + 564399.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65f1X : 564399 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65f1X : (2439552175) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65f1X E65f1X). Qed.

Lemma M65f1X : (2439552175) mod 1048576 = 564399.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65f1X E65f1X). Qed.

Lemma E65f1Y : (2439552176 - 1) = 1048576 * 2326 + 564399.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65f1Y : 564399 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65f1Y : ((2439552176 - 1)) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65f1Y E65f1Y). Qed.

Lemma M65f1Y : ((2439552176 - 1)) mod 1048576 = 564399.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65f1Y E65f1Y). Qed.
