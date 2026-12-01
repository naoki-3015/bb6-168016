Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 517). *)
Lemma NUM75X1048 : 49600674 = 2 * 24800335 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
