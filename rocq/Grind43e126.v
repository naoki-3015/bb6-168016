Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 211). *)
Lemma NUM75X385 : 713880180 = 2 * 356940088 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
