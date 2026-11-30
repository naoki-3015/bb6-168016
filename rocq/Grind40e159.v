Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 241). *)
Lemma NUM72X1000 : 59395066 = 59395068 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
