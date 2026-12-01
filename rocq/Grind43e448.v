Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 501). *)
Lemma NUM75X1385 : 54275527 = 54275529 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
