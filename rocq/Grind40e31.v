Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 126). *)
Lemma NUM72X1291 : 686837871 = 686837870 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
