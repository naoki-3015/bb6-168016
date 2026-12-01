Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 265). *)
Lemma NUM75X1063 : 333383108 = S 333383107.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
