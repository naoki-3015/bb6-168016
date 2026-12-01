Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 225). *)
Lemma NUM75X1576 : 659943098 = 2 * 329971547 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
