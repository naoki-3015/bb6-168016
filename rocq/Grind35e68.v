Require Import Arith Lia.

(* NUM67X factored numeral identities (chunk 70). *)
Lemma NUM67X7 : 63025377 = 63025379 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
