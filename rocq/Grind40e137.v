Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 221). *)
Lemma NUM72X773 : 77533388 = 77533390 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
