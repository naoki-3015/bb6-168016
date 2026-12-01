Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 504). *)
Lemma NUM75X1392 : 54275523 = 2 * 27137760 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
