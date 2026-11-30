Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 154). *)
Lemma NUM72X710 : 319398613 = 319398615 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
