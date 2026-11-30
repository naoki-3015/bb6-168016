Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 227). *)
Lemma NUM72X370 : 71342125 = 71342127 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
