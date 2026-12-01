Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 411). *)
Lemma NUM75X1824 : 96445691 = 96445693 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
