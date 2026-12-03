Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 673). *)
Lemma NUM78X3703 : 291481888 = 2 * 145740940 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
