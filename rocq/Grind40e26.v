Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 121). *)
Lemma NUM72X1162 : 1055653977 = 2 * 184408054 + 686837869.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
