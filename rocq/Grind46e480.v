Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 447). *)
Lemma NUM78X4176 : 1184348452 = 2 * 592174224 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
