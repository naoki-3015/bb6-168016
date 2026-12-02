Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 96). *)
Lemma NUM76X1152 : 11624950290 = 2 * 5812475144 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
