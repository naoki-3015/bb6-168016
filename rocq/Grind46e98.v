Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1086). *)
Lemma NUM78X2387 : 40885536 = 2 * 20442766 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
