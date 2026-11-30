Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 144). *)
Lemma NUM72X148 : 442496458 = 442496459 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
