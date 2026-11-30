Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 142). *)
Lemma NUM72X682 : 476269109 = 476269111 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
