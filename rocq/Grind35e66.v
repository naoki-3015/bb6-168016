Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 69). *)
Lemma NUM67X6 : 63025379 = 63025381 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
