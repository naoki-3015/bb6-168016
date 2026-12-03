Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 481). *)
Lemma NUM78X2664 : 914111612 = 914111614 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
