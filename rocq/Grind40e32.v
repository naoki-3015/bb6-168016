Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 127). *)
Lemma NUM72X1289 : 686837868 = 2 * 343418930 + 8.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
