Require Import Arith Lia.

(* NUM73X factored numeral identities (chunk 3). *)
Lemma NUM73X4 : 658375001406 = 2 * 145941053089 + 366492895228.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
