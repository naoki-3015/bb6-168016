(* ================================================================= *)
(* Phase 63 (companion): div/mod values, file Grind32c7.  At ~2.4 x 10^9      *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as ~4 GB unary chains and    *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E64fpX : 2439552174 = 1048576 * 2326 + 564398.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64fpX : 564398 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64fpX : (2439552174) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64fpX E64fpX). Qed.

Lemma M64fpX : (2439552174) mod 1048576 = 564398.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64fpX E64fpX). Qed.

Lemma E64fpY : S (S (2439552173 - 1)) = 1048576 * 2326 + 564398.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT64fpY : 564398 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D64fpY : (S (S (2439552173 - 1))) / 1048576 = 2326.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT64fpY E64fpY). Qed.

Lemma M64fpY : (S (S (2439552173 - 1))) mod 1048576 = 564398.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT64fpY E64fpY). Qed.
