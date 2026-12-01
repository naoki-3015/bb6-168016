Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 370). *)
Lemma NUM75X1323 : 137848006 = 137848007 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
