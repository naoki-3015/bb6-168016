Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 453). *)
Lemma NUM78X1780 : 1158387564 = 1158387566 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
