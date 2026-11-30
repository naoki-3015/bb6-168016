Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 226). *)
Lemma NUM72X369 : 71342127 = 71342129 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
