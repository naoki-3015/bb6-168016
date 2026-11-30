Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 32). *)
Lemma NUM71X156 : 690615538 = 690615540 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
