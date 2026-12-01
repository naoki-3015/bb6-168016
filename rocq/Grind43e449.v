Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 502). *)
Lemma NUM75X1390 : 54275525 = 54275527 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
