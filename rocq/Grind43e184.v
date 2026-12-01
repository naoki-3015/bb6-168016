Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 264). *)
Lemma NUM75X1061 : 333383108 = S 333383107.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
