Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 145). *)
Lemma NUM72X150 : 442496458 = 2 * 221248227 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
