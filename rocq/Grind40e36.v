Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 130). *)
Lemma NUM72X1287 : 686837863 = 686837865 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
