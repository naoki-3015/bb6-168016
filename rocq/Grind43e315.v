Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 382). *)
Lemma NUM75X866 : 132643081 = 132643083 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
