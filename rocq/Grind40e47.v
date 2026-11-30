Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 140). *)
Lemma NUM72X676 : 476269113 = 476269115 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
