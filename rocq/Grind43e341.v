Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 405). *)
Lemma NUM75X994 : 99029567 = 99029569 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
