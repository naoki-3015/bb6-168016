Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 232). *)
Lemma NUM75X1097 : 620152250 = 2 * 310076122 + 6.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
