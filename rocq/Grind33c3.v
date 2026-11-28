(* ================================================================= *)
(* Phase 65 (companion): div/mod values, file Grind33c3.  At ~4.9 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E65f3X : 2439552176 = 1048576 * 2326 + 564400.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65f3X : 564400 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65f3X : (2439552176) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65f3X E65f3X). Qed.

Lemma M65f3X : (2439552176) mod 1048576 = 564400.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65f3X E65f3X). Qed.

Lemma E65f3Y : S (S (S (S 2439552172))) = 1048576 * 2326 + 564400.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT65f3Y : 564400 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D65f3Y : (S (S (S (S 2439552172)))) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT65f3Y E65f3Y). Qed.

Lemma M65f3Y : (S (S (S (S 2439552172)))) mod 1048576 = 564400.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT65f3Y E65f3Y). Qed.
