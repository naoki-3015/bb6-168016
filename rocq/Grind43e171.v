Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 252). *)
Lemma NUM75X1612 : 399672009 = 399672011 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
