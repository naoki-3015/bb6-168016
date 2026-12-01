Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 351). *)
Lemma NUM75X743 : 141784913 = 141784915 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
