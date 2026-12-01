Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 464). *)
Lemma NUM75X1570 : 69700464 = 2 * 34850229 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
