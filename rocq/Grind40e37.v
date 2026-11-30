Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 131). *)
Lemma NUM72X1288 : 686837863 = 2 * 343418930 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
