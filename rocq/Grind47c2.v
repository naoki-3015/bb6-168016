(* ================================================================= *)
(* Phase 79 (companion): div/mod values, file Grind47c2.  At ~1.55 x 10^14     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E79f2X : 77683979725725 = 1048576 * 74085216 + 273309.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79f2X : 273309 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79f2X : (77683979725725) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79f2X E79f2X). Qed.

Lemma M79f2X : (77683979725725) mod 1048576 = 273309.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79f2X E79f2X). Qed.

Lemma E79f2Y : S (S (S 77683979725722)) = 1048576 * 74085216 + 273309.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT79f2Y : 273309 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D79f2Y : (S (S (S 77683979725722))) / 1048576 = 74085216.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT79f2Y E79f2Y). Qed.

Lemma M79f2Y : (S (S (S 77683979725722))) mod 1048576 = 273309.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT79f2Y E79f2Y). Qed.
