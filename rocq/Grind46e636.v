Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 588). *)
Lemma NUM78X1083 : 562367692 = 2 * 115201666 + 331964360.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
