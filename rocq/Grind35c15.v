(* ================================================================= *)
(* Phase 67 (companion): div/mod values, file Grind35c15.  At ~2.4 x 10^10     *)
(* scale no evaluated comparison survives (the abstract          *)
(* of_num_uint literals materialise as huge unary chains and     *)
(* div/mod recurse on the value), so each value is certified     *)
(* by an unevaluated Horner/nia equation E : expr = k * q + r    *)
(* plus r < k, and the div/mod values follow by the uniqueness   *)
(* lemmas.  X = Y then follows from the components through       *)
(* Nat.div_mod_eq (the Phase 60 pattern, evaluation-free).       *)
(* ================================================================= *)

Require Import Arith Lia.

Lemma E67aX : 23522070578 = 1048576 * 22432 + 413746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma HLT67aX : 413746 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.

Lemma D67aX : 23522070578 / 1048576 = 22432.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT67aX E67aX). Qed.

Lemma M67aX : 23522070578 mod 1048576 = 413746.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT67aX E67aX). Qed.
