Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 225). *)
Lemma NUM72X364 : 71342129 = 71342131 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
